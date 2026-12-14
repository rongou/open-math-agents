import OMAReductions.R_mo_506584_R3

-- Step mo-506584.R3.H1: hypothesis H1 of reduction mo-506584.R3 (Greene's theorem)
-- Credit: @Diferjfj

namespace OMA.P_mo_506584_R3_H1

open scoped BigOperators
open OMA.S_mo_506584 (row)

private def IsCover {n : ℕ} (w : Fin n → Fin n) {r : ℕ} (mark : Fin n → Option (Fin r)) : Prop :=
  ∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j

private def covered {n r : ℕ} (mark : Fin n → Option (Fin r)) : ℕ :=
  (Finset.univ.filter fun i => (mark i).isSome = true).card

private lemma covered_le {n r : ℕ} (mark : Fin n → Option (Fin r)) :
    covered mark ≤ n := by
  simpa [covered] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

private def coverSizes {n : ℕ} (w : Fin n → Fin n) (r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ mark : Fin n → Option (Fin r), IsCover w mark ∧ covered mark = m}

private lemma coverSizes_nonempty {n : ℕ} (w : Fin n → Fin n) (r : ℕ) :
    (coverSizes w r).Nonempty := by
  refine ⟨0, fun _ => none, ?_, ?_⟩
  · intro _ _ _ _ h; cases h
  · simp [covered]

private lemma coverSizes_bddAbove {n : ℕ} (w : Fin n → Fin n) (r : ℕ) :
    BddAbove (coverSizes w r) := by
  refine ⟨n, ?_⟩
  rintro m ⟨mark, -, rfl⟩
  exact covered_le mark

private noncomputable def maxCover {n : ℕ} (w : Fin n → Fin n) (r : ℕ) : ℕ :=
  sSup (coverSizes w r)

private lemma le_maxCover {n : ℕ} (w : Fin n → Fin n) {r : ℕ}
    {mark : Fin n → Option (Fin r)} (h : IsCover w mark) :
    covered mark ≤ maxCover w r :=
  le_csSup (coverSizes_bddAbove w r) ⟨mark, h, rfl⟩

private lemma exists_maxCover {n : ℕ} (w : Fin n → Fin n) (r : ℕ) :
    ∃ mark : Fin n → Option (Fin r), IsCover w mark ∧ covered mark = maxCover w r :=
  Nat.sSup_mem (coverSizes_nonempty w r) (coverSizes_bddAbove w r)

private lemma maxCover_le {n : ℕ} (w : Fin n → Fin n) (r : ℕ) :
    maxCover w r ≤ n := by
  obtain ⟨mark, -, hm⟩ := exists_maxCover w r
  rw [← hm]
  exact covered_le mark

private lemma maxCover_zero {n : ℕ} (w : Fin n → Fin n) : maxCover w 0 = 0 := by
  obtain ⟨mark, -, hm⟩ := exists_maxCover w 0
  rw [← hm]
  have hnone : ∀ i, mark i = none := fun i => by
    cases h : mark i with
    | none => rfl
    | some t => exact Fin.elim0 t
  simp [covered, hnone]

private lemma maxCover_mono {n : ℕ} (w : Fin n → Fin n) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    maxCover w r₁ ≤ maxCover w r₂ := by
  obtain ⟨mark, hcov, hm⟩ := exists_maxCover w r₁
  rw [← hm]
  let mark' : Fin n → Option (Fin r₂) := fun i => (mark i).map (Fin.castLE hr)
  have hcov' : IsCover w mark' := by
    intro i j t hij hi hj
    cases hmi : mark i with
    | none => simp [mark', hmi] at hi
    | some ti =>
      cases hmj : mark j with
      | none => simp [mark', hmj] at hj
      | some tj =>
        simp [mark', hmi, hmj] at hi hj
        have ht : ti = tj := Fin.ext (by
          have := congrArg Fin.val (hi.trans hj.symm)
          simpa using this)
        subst ht
        exact hcov i j ti hij hmi hmj
  have heq : covered mark' = covered mark := by
    simp [covered, mark']
  rw [← heq]
  exact le_maxCover w hcov'

private lemma maxCover_ge_n {n : ℕ} (w : Fin n → Fin n) {r : ℕ} (hr : n ≤ r) :
    maxCover w r = n := by
  apply le_antisymm (maxCover_le w r)
  let mark : Fin n → Option (Fin r) := fun i => some (Fin.castLE hr i)
  have hcov : IsCover w mark := by
    intro i j t hij hi hj
    simp only [mark, Option.some.injEq] at hi hj
    have : i = j := Fin.ext (by
      have := congrArg Fin.val (hi.trans hj.symm)
      simpa using this)
    exact (ne_of_lt hij this).elim
  have hcard : covered mark = n := by simp [covered, mark]
  exact (le_of_eq hcard.symm).trans (le_maxCover w hcov)

/-! ## Vertex-split DAG and 0-1 flows -/

private inductive Node (n : ℕ)
  | src
  | snk
  | vin (i : Fin n)
  | vout (i : Fin n)
  deriving DecidableEq

private def nodeEquiv (n : ℕ) : Node n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ Fin n where
  toFun
    | .src => Sum.inl ()
    | .snk => Sum.inr (Sum.inl ())
    | .vin i => Sum.inr (Sum.inr (Sum.inl i))
    | .vout i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl () => .src
    | Sum.inr (Sum.inl ()) => .snk
    | Sum.inr (Sum.inr (Sum.inl i)) => .vin i
    | Sum.inr (Sum.inr (Sum.inr i)) => .vout i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | i | i <;> rfl

private instance (n : ℕ) : Fintype (Node n) :=
  Fintype.ofEquiv _ (nodeEquiv n).symm

private def Allowed {n : ℕ} (w : Fin n → Fin n) : Node n → Node n → Prop
  | .src, .vin _ => True
  | .vin i, .vout j => i = j
  | .vout _, .snk => True
  | .vout i, .vin j => i < j ∧ w i ≤ w j
  | _, _ => False

private instance {n : ℕ} (w : Fin n → Fin n) (x y : Node n) : Decidable (Allowed w x y) := by
  cases x <;> cases y <;> unfold Allowed <;> infer_instance

private lemma allowed_asymm {n : ℕ} {w : Fin n → Fin n} {x y : Node n}
    (h1 : Allowed w x y) (h2 : Allowed w y x) : False := by
  cases x <;> cases y <;> simp [Allowed] at h1 h2 <;> omega

private def outdeg {n : ℕ} (f : Node n → Node n → Bool) (x : Node n) : ℕ :=
  (Finset.univ.filter fun y => f x y = true).card

private def indeg {n : ℕ} (f : Node n → Node n → Bool) (x : Node n) : ℕ :=
  (Finset.univ.filter fun y => f y x = true).card

private def flowCov {n : ℕ} (f : Node n → Node n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => f (.vin i) (.vout i) = true).card

private structure ValidFlow {n : ℕ} (w : Fin n → Fin n) (f : Node n → Node n → Bool) : Prop where
  allowed : ∀ x y, f x y = true → Allowed w x y
  bal : ∀ x, x ≠ .src → x ≠ .snk → outdeg f x = indeg f x

private lemma indeg_src {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) : indeg f .src = 0 := by
  unfold indeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy
  have ha := hf.allowed y .src hy
  cases y <;> simp [Allowed] at ha

private lemma outdeg_snk {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) : outdeg f .snk = 0 := by
  unfold outdeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy
  have ha := hf.allowed .snk y hy
  cases y <;> simp [Allowed] at ha

private lemma outdeg_vin {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) (i : Fin n) :
    outdeg f (.vin i) = if f (.vin i) (.vout i) = true then 1 else 0 := by
  unfold outdeg
  by_cases h : f (.vin i) (.vout i) = true
  · rw [if_pos h]
    have hset : (Finset.univ.filter fun y => f (.vin i) y = true) = {.vout i} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hy
        have ha := hf.allowed (.vin i) y hy
        cases y <;> simp [Allowed] at ha
        subst ha; rfl
      · rintro rfl; exact h
    rw [hset, Finset.card_singleton]
  · rw [if_neg h]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    have ha := hf.allowed (.vin i) y hy
    cases y <;> simp [Allowed] at ha
    subst ha; exact h hy

private lemma indeg_vout {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) (i : Fin n) :
    indeg f (.vout i) = if f (.vin i) (.vout i) = true then 1 else 0 := by
  unfold indeg
  by_cases h : f (.vin i) (.vout i) = true
  · rw [if_pos h]
    have hset : (Finset.univ.filter fun y => f y (.vout i) = true) = {.vin i} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hy
        have ha := hf.allowed y (.vout i) hy
        cases y <;> simp [Allowed] at ha
        subst ha; rfl
      · rintro rfl; exact h
    rw [hset, Finset.card_singleton]
  · rw [if_neg h]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    have ha := hf.allowed y (.vout i) hy
    cases y <;> simp [Allowed] at ha
    subst ha; exact h hy

private lemma indeg_vin_le_one {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) (i : Fin n) : indeg f (.vin i) ≤ 1 := by
  rw [← hf.bal (.vin i) (by simp) (by simp), outdeg_vin hf]
  split_ifs <;> omega

private lemma outdeg_vout_le_one {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) (i : Fin n) : outdeg f (.vout i) ≤ 1 := by
  rw [hf.bal (.vout i) (by simp) (by simp), indeg_vout hf]
  split_ifs <;> omega

private lemma pred_unique {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) {x₁ x₂ : Node n} {i : Fin n}
    (h₁ : f x₁ (.vin i) = true) (h₂ : f x₂ (.vin i) = true) : x₁ = x₂ := by
  by_contra hne
  have hsub : ({x₁, x₂} : Finset (Node n)) ⊆ Finset.univ.filter (fun y => f y (.vin i) = true) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl <;> assumption
  have hcard : 2 ≤ indeg f (.vin i) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    exact this
  have := indeg_vin_le_one hf i
  omega

private lemma succ_unique {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) {y₁ y₂ : Node n} {i : Fin n}
    (h₁ : f (.vout i) y₁ = true) (h₂ : f (.vout i) y₂ = true) : y₁ = y₂ := by
  by_contra hne
  have hsub : ({y₁, y₂} : Finset (Node n)) ⊆ Finset.univ.filter (fun y => f (.vout i) y = true) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl <;> assumption
  have hcard : 2 ≤ outdeg f (.vout i) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    exact this
  have := outdeg_vout_le_one hf i
  omega

private lemma active_of_vout_edge {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) {i : Fin n} {y : Node n} (hy : f (.vout i) y = true) :
    f (.vin i) (.vout i) = true := by
  have hpos : 0 < outdeg f (.vout i) := by
    unfold outdeg
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  rw [hf.bal (.vout i) (by simp) (by simp), indeg_vout hf] at hpos
  by_contra h
  simp [h] at hpos

/-! ## Conversion 1: cover -> valid flow -/

private noncomputable def coverToFlow {n r : ℕ} (mark : Fin n → Option (Fin r)) :
    Node n → Node n → Bool := fun x y => by
  classical
  exact match x, y with
  | .src, .vin i => decide (∃ t, mark i = some t ∧ ∀ j < i, mark j ≠ some t)
  | .vin i, .vout j => decide (i = j ∧ (mark i).isSome = true)
  | .vout i, .snk => decide (∃ t, mark i = some t ∧ ∀ j, i < j → mark j ≠ some t)
  | .vout i, .vin j => decide (i < j ∧ ∃ t, mark i = some t ∧ mark j = some t ∧
      ∀ k, i < k → k < j → mark k ≠ some t)
  | _, _ => false

private lemma coverToFlow_valid {n r : ℕ} {w : Fin n → Fin n}
    {mark : Fin n → Option (Fin r)} (hcov : IsCover w mark) :
    ValidFlow w (coverToFlow mark) := by
  classical
  constructor
  · intro x y hxy
    cases x <;> cases y <;> simp [coverToFlow, Allowed] at hxy ⊢
    · exact hxy.1
    · rcases hxy with ⟨hij, t, hi, hj, -⟩
      exact ⟨hij, hcov _ _ t hij hi hj⟩
  · intro x hx1 hx2
    cases x with
    | src => exact (hx1 rfl).elim
    | snk => exact (hx2 rfl).elim
    | vin i =>
      cases hmi : mark i with
      | none =>
        have ho : outdeg (coverToFlow mark) (.vin i) = 0 := by
          unfold outdeg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hy
          cases y <;> simp [coverToFlow, hmi] at hy
        have hi : indeg (coverToFlow mark) (.vin i) = 0 := by
          unfold indeg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hy
          cases y <;> simp [coverToFlow, hmi] at hy
        rw [ho, hi]
      | some t =>
        have ho : outdeg (coverToFlow mark) (.vin i) = 1 := by
          unfold outdeg
          have hs : (Finset.univ.filter fun y => coverToFlow mark (.vin i) y = true) = {.vout i} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            cases y <;> simp [coverToFlow, hmi, eq_comm]
          rw [hs, Finset.card_singleton]
        let prevs := Finset.univ.filter fun j : Fin n => j < i ∧ mark j = some t
        have hi : indeg (coverToFlow mark) (.vin i) = 1 := by
          unfold indeg
          by_cases hne : prevs.Nonempty
          · let j0 := prevs.max' hne
            have hj0_mem : j0 ∈ prevs := Finset.max'_mem prevs hne
            simp only [prevs, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem
            have hs : (Finset.univ.filter fun y => coverToFlow mark y (.vin i) = true) = {.vout j0} := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              cases y with
              | src =>
                simp only [coverToFlow, decide_eq_true_eq, reduceCtorEq, iff_false]
                rintro ⟨t', ht', hmin⟩
                rw [hmi, Option.some.injEq] at ht'
                subst ht'
                exact hmin j0 hj0_mem.1 hj0_mem.2
              | snk => simp [coverToFlow]
              | vin _ => simp [coverToFlow]
              | vout j =>
                simp only [coverToFlow, decide_eq_true_eq, Node.vout.injEq]
                constructor
                · rintro ⟨hji, t', hmj, hmi', hmid⟩
                  rw [hmi, Option.some.injEq] at hmi'
                  subst hmi'
                  have hj_mem : j ∈ prevs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hmj⟩
                  have hle : j ≤ j0 := Finset.le_max' prevs j hj_mem
                  rcases eq_or_lt_of_le hle with rfl | hlt
                  · rfl
                  · exact (hmid j0 hlt hj0_mem.1 hj0_mem.2).elim
                · rintro rfl
                  refine ⟨hj0_mem.1, t, hj0_mem.2, hmi, ?_⟩
                  intro k hjk hki hmk
                  have hk_mem : k ∈ prevs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hmk⟩
                  have hle : k ≤ j0 := Finset.le_max' prevs k hk_mem
                  exact not_lt_of_ge hle hjk
            rw [hs, Finset.card_singleton]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            have hnone : ∀ j < i, mark j ≠ some t := by
              intro j hji hmj
              have : j ∈ prevs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hmj⟩
              rw [hne] at this
              exact Finset.notMem_empty j this
            have hs : (Finset.univ.filter fun y => coverToFlow mark y (.vin i) = true) = {.src} := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              cases y with
              | src =>
                simp only [coverToFlow, decide_eq_true_eq, iff_true]
                exact ⟨t, hmi, hnone⟩
              | snk => simp [coverToFlow]
              | vin _ => simp [coverToFlow]
              | vout j =>
                simp only [coverToFlow, decide_eq_true_eq, reduceCtorEq, iff_false]
                rintro ⟨hji, t', hmj, hmi', -⟩
                rw [hmi, Option.some.injEq] at hmi'
                subst hmi'
                exact hnone j hji hmj
            rw [hs, Finset.card_singleton]
        rw [ho, hi]
    | vout i =>
      cases hmi : mark i with
      | none =>
        have hi : indeg (coverToFlow mark) (.vout i) = 0 := by
          unfold indeg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hy
          cases y <;> simp [coverToFlow] at hy
          rcases hy with ⟨rfl, h⟩
          simp [hmi] at h
        have ho : outdeg (coverToFlow mark) (.vout i) = 0 := by
          unfold outdeg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hy
          cases y <;> simp [coverToFlow, hmi] at hy
        rw [ho, hi]
      | some t =>
        have hi : indeg (coverToFlow mark) (.vout i) = 1 := by
          unfold indeg
          have hs : (Finset.univ.filter fun y => coverToFlow mark y (.vout i) = true) = {.vin i} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            cases y with
            | vin j =>
              simp only [coverToFlow, decide_eq_true_eq, Node.vin.injEq]
              constructor
              · rintro ⟨rfl, -⟩; rfl
              · rintro rfl; exact ⟨rfl, by simp [hmi]⟩
            | _ => simp [coverToFlow]
          rw [hs, Finset.card_singleton]
        let nexts := Finset.univ.filter fun j : Fin n => i < j ∧ mark j = some t
        have ho : outdeg (coverToFlow mark) (.vout i) = 1 := by
          unfold outdeg
          by_cases hne : nexts.Nonempty
          · let j0 := nexts.min' hne
            have hj0_mem : j0 ∈ nexts := Finset.min'_mem nexts hne
            simp only [nexts, Finset.mem_filter, Finset.mem_univ, true_and] at hj0_mem
            have hs : (Finset.univ.filter fun y => coverToFlow mark (.vout i) y = true) = {.vin j0} := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              cases y with
              | snk =>
                simp only [coverToFlow, decide_eq_true_eq, reduceCtorEq, iff_false]
                rintro ⟨t', ht', hmax⟩
                rw [hmi, Option.some.injEq] at ht'
                subst ht'
                exact hmax j0 hj0_mem.1 hj0_mem.2
              | src => simp [coverToFlow]
              | vout _ => simp [coverToFlow]
              | vin j =>
                simp only [coverToFlow, decide_eq_true_eq, Node.vin.injEq]
                constructor
                · rintro ⟨hij, t', hmi', hmj, hmid⟩
                  rw [hmi, Option.some.injEq] at hmi'
                  subst hmi'
                  have hj_mem : j ∈ nexts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hmj⟩
                  have hle : j0 ≤ j := Finset.min'_le nexts j hj_mem
                  rcases eq_or_lt_of_le hle with rfl | hlt
                  · rfl
                  · exact (hmid j0 hj0_mem.1 hlt hj0_mem.2).elim
                · rintro rfl
                  refine ⟨hj0_mem.1, t, hmi, hj0_mem.2, ?_⟩
                  intro k hik hkj hmk
                  have hk_mem : k ∈ nexts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hmk⟩
                  have hle : j0 ≤ k := Finset.min'_le nexts k hk_mem
                  exact not_lt_of_ge hle hkj
            rw [hs, Finset.card_singleton]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            have hnone : ∀ j, i < j → mark j ≠ some t := by
              intro j hij hmj
              have : j ∈ nexts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hmj⟩
              rw [hne] at this
              exact Finset.notMem_empty j this
            have hs : (Finset.univ.filter fun y => coverToFlow mark (.vout i) y = true) = {.snk} := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              cases y with
              | snk =>
                simp only [coverToFlow, decide_eq_true_eq, iff_true]
                exact ⟨t, hmi, hnone⟩
              | src => simp [coverToFlow]
              | vout _ => simp [coverToFlow]
              | vin j =>
                simp only [coverToFlow, decide_eq_true_eq, reduceCtorEq, iff_false]
                rintro ⟨hij, t', hmi', hmj, -⟩
                rw [hmi, Option.some.injEq] at hmi'
                subst hmi'
                exact hnone j hij hmj
            rw [hs, Finset.card_singleton]
        rw [ho, hi]

private lemma coverToFlow_val_le {n r : ℕ} (mark : Fin n → Option (Fin r)) :
    outdeg (coverToFlow mark) .src ≤ r := by
  classical
  let S := Finset.univ.filter fun y : Node n => coverToFlow mark .src y = true
  have hS : ∀ y ∈ S, ∃ i : Fin n, y = .vin i ∧ ∃ t : Fin r, mark i = some t ∧ ∀ j < i, mark j ≠ some t := by
    intro y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    cases y with
    | vin i =>
      simp only [coverToFlow, decide_eq_true_eq] at hy
      exact ⟨i, rfl, hy⟩
    | _ => simp [coverToFlow] at hy
  let col : {y // y ∈ S} → Fin r := fun ⟨y, hy⟩ =>
    (hS y hy).choose_spec.2.choose
  have hinj : Function.Injective col := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hcol
    have h1 := (hS y₁ hy₁).choose_spec
    have h2 := (hS y₂ hy₂).choose_spec
    set i₁ := (hS y₁ hy₁).choose
    set i₂ := (hS y₂ hy₂).choose
    have ht1 := h1.2.choose_spec
    have ht2 := h2.2.choose_spec
    have heq_t : h1.2.choose = h2.2.choose := hcol
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · exact (ht2.2 i₁ hlt (heq_t ▸ ht1.1)).elim
      · exact heq
      · exact (ht1.2 i₂ hgt (heq_t.symm ▸ ht2.1)).elim
    apply Subtype.ext
    dsimp only
    rw [h1.1, h2.1, hi_eq]
  have := Fintype.card_le_of_injective col hinj
  rw [Fintype.card_coe, Fintype.card_fin] at this
  exact this

private lemma coverToFlow_cov {n r : ℕ} (mark : Fin n → Option (Fin r)) :
    flowCov (coverToFlow mark) = covered mark := by
  classical
  simp [flowCov, covered, coverToFlow]

/-! ## Conversion 2: valid flow -> cover -/

private lemma exists_pred_of_active {n : ℕ} {w : Fin n → Fin n} {f : Node n → Node n → Bool}
    (hf : ValidFlow w f) {i : Fin n} (hact : f (.vin i) (.vout i) = true)
    (hnsrc : f .src (.vin i) ≠ true) :
    ∃ j : Fin n, j < i ∧ f (.vout j) (.vin i) = true := by
  have hind : indeg f (.vin i) = 1 := by
    rw [← hf.bal (.vin i) (by simp) (by simp), outdeg_vin hf, if_pos hact]
  have hne : (Finset.univ.filter fun y => f y (.vin i) = true).Nonempty := by
    rw [← Finset.card_pos]; unfold indeg at hind; omega
  obtain ⟨y, hy⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  have ha := hf.allowed y (.vin i) hy
  cases y with
  | src => exact (hnsrc hy).elim
  | snk => simp [Allowed] at ha
  | vin _ => simp [Allowed] at ha
  | vout j =>
    simp [Allowed] at ha
    exact ⟨j, ha.1, hy⟩

private lemma exists_chain_cover_of_flow {n r : ℕ} {w : Fin n → Fin n}
    {f : Node n → Node n → Bool} (hf : ValidFlow w f) (hval : outdeg f .src ≤ r) :
    ∃ mark : Fin n → Option (Fin r), IsCover w mark ∧ covered mark = flowCov f := by
  classical
  let starts : Finset (Fin n) := Finset.univ.filter fun i : Fin n => f .src (.vin i) = true
  have hstarts_card : starts.card ≤ r := by
    have hcard_eq : starts.card = outdeg f .src := by
      unfold outdeg
      refine Finset.card_bij (fun i _ => Node.vin i) ?_ ?_ ?_
      · intro i hi
        simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro a _ b _ h; exact Node.vin.inj h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have ha := hf.allowed .src y hy
        cases y with
        | vin i => exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        | _ => simp [Allowed] at ha
    omega
  let eStarts : starts ≃ Fin starts.card := starts.equivFin
  let startColor (i : Fin n) (hi : i ∈ starts) : Fin r :=
    Fin.castLE hstarts_card (eStarts ⟨i, hi⟩)
  have hsc_inj : ∀ {i j : Fin n} (hi : i ∈ starts) (hj : j ∈ starts),
      startColor i hi = startColor j hj → i = j := by
    intro i j hi hj h
    have hval' : (eStarts ⟨i, hi⟩).val = (eStarts ⟨j, hj⟩).val := by
      simpa [startColor] using congrArg Fin.val h
    have heq : eStarts ⟨i, hi⟩ = eStarts ⟨j, hj⟩ := Fin.ext hval'
    exact congrArg Subtype.val (eStarts.injective heq)
  let markAux : ∀ k : ℕ, k < n → Option (Fin r) :=
    WellFounded.fix Nat.lt_wfRel.wf fun k rec hk =>
      let i : Fin n := ⟨k, hk⟩
      if hact : f (.vin i) (.vout i) = true then
        if hsrc : f .src (.vin i) = true then
          some (startColor i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩))
        else
          let hex := exists_pred_of_active hf hact hsrc
          rec hex.choose.val hex.choose_spec.1 hex.choose.isLt
      else
        none
  let mark : Fin n → Option (Fin r) := fun i => markAux i.val i.isLt
  have hmark_eq : ∀ (i : Fin n),
      mark i =
        if hact : f (.vin i) (.vout i) = true then
          if hsrc : f .src (.vin i) = true then
            some (startColor i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩))
          else
            let hex := exists_pred_of_active hf hact hsrc
            mark hex.choose
        else none := by
    intro i
    change markAux i.val i.isLt = _
    dsimp only [markAux]
    rw [WellFounded.fix_eq]
  have hmark_isSome : ∀ i : Fin n, (mark i).isSome = true ↔ f (.vin i) (.vout i) = true := by
    intro i
    induction hk : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      rw [hmark_eq i]
      by_cases hact : f (.vin i) (.vout i) = true
      · rw [dif_pos hact]
        by_cases hsrc : f .src (.vin i) = true
        · rw [dif_pos hsrc]; simp [hact]
        · rw [dif_neg hsrc]
          set hex := exists_pred_of_active hf hact hsrc
          have hj_lt : hex.choose.val < k := hk ▸ hex.choose_spec.1
          have hj_act : f (.vin hex.choose) (.vout hex.choose) = true :=
            active_of_vout_edge hf hex.choose_spec.2
          rw [ih hex.choose.val hj_lt hex.choose rfl]
          simp [hact, hj_act]
      · rw [dif_neg hact]; simp [hact]
  have hmark_step : ∀ {p j : Fin n}, f (.vout p) (.vin j) = true → mark j = mark p := by
    intro p j hpj
    have hj_act : f (.vin j) (.vout j) = true := by
      have hind : 0 < indeg f (.vin j) := by
        unfold indeg
        exact Finset.card_pos.mpr ⟨.vout p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩⟩
      rw [← hf.bal (.vin j) (by simp) (by simp), outdeg_vin hf] at hind
      by_contra h
      simp [h] at hind
    have hnsrc : f .src (.vin j) ≠ true := by
      intro hsrc
      have := pred_unique hf hsrc hpj
      cases this
    rw [hmark_eq j, dif_pos hj_act, dif_neg hnsrc]
    dsimp only
    set hex := exists_pred_of_active hf hj_act hnsrc
    have hpeq : hex.choose = p := by
      have := pred_unique hf hex.choose_spec.2 hpj
      exact Node.vout.inj this
    rw [hpeq]
  let Edge : Fin n → Fin n → Prop := fun a b => f (.vout a) (.vin b) = true
  have hexists_start : ∀ (i : Fin n) (t : Fin r), mark i = some t →
      ∃ s : Fin n, ∃ hs : s ∈ starts, Relation.ReflTransGen Edge s i ∧ startColor s hs = t := by
    intro i
    induction hk : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      intro t ht
      have hact : f (.vin i) (.vout i) = true := (hmark_isSome i).mp (by simp [ht])
      rw [hmark_eq i, dif_pos hact] at ht
      by_cases hsrc : f .src (.vin i) = true
      · rw [dif_pos hsrc, Option.some.injEq] at ht
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩, .refl, ht⟩
      · rw [dif_neg hsrc] at ht
        set hex := exists_pred_of_active hf hact hsrc
        have hj_lt : hex.choose.val < k := hk ▸ hex.choose_spec.1
        obtain ⟨s, hs, hpath, hcol⟩ := ih hex.choose.val hj_lt hex.choose rfl t ht
        exact ⟨s, hs, hpath.tail hex.choose_spec.2, hcol⟩
  have hpath_le : ∀ {a b : Fin n}, Relation.ReflTransGen Edge a b → a ≤ b := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      have ha := hf.allowed _ _ hstep
      simp [Allowed] at ha
      exact le_trans ih (le_of_lt ha.1)
  have hpath_w : ∀ {a b : Fin n}, Relation.ReflTransGen Edge a b → w a ≤ w b := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      have ha := hf.allowed _ _ hstep
      simp [Allowed] at ha
      exact le_trans ih ha.2
  have hsame_path : ∀ (b : Fin n) (a : Fin n) (t : Fin r),
      a < b → mark a = some t → mark b = some t → Relation.ReflTransGen Edge a b := by
    intro b
    induction hk : b.val using Nat.strong_induction_on generalizing b with
    | h k ih =>
      intro a t hab ha hb
      have hb_act : f (.vin b) (.vout b) = true := (hmark_isSome b).mp (by simp [hb])
      have hb_nsrc : f .src (.vin b) ≠ true := by
        intro hsrc
        have hb_mem : b ∈ starts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩
        have hb_col : startColor b hb_mem = t := by
          rw [hmark_eq b, dif_pos hb_act, dif_pos hsrc, Option.some.injEq] at hb
          exact hb
        obtain ⟨s, hs, hpath_sa, hs_col⟩ := hexists_start a t ha
        have hsb : s = b := hsc_inj hs hb_mem (hs_col.trans hb_col.symm)
        have hle : s ≤ a := hpath_le hpath_sa
        rw [hsb] at hle
        exact not_lt_of_ge hle hab
      obtain ⟨p, hpb_lt, hpb⟩ := exists_pred_of_active hf hb_act hb_nsrc
      have hp_col : mark p = some t := by rw [← hmark_step hpb, hb]
      rcases lt_trichotomy a p with hap | rfl | hpa
      · have hp_lt_k : p.val < k := hk ▸ hpb_lt
        exact (ih p.val hp_lt_k p rfl a t hap ha hp_col).tail hpb
      · exact Relation.ReflTransGen.single hpb
      · have ha_lt_k : a.val < k := hk ▸ hab
        have hpa_path : Relation.ReflTransGen Edge p a := ih a.val ha_lt_k a rfl p t hpa hp_col ha
        rcases Relation.ReflTransGen.cases_head hpa_path with hpeq | ⟨q, hpq, hqa⟩
        · exact (ne_of_lt hpa hpeq).elim
        · have hqb : q = b := Node.vin.inj (succ_unique hf hpq hpb)
          have hq_le_a : q ≤ a := hpath_le hqa
          rw [hqb] at hq_le_a
          exact (not_lt_of_ge hq_le_a hab).elim
  refine ⟨mark, ?_, ?_⟩
  · intro i j t hij hi hj
    exact hpath_w (hsame_path j i t hij hi hj)
  · simp [covered, flowCov, hmark_isSome]

/-! ## Residual graph, reachability cut, simple path, and augmentation -/

private def Res {n : ℕ} (w : Fin n → Fin n) (fA fB : Node n → Node n → Bool)
    (x y : Node n) : Prop :=
  (Allowed w x y ∧ fB x y = true ∧ fA x y = false) ∨
  (Allowed w y x ∧ fA y x = true ∧ fB y x = false)

private instance {n : ℕ} (w : Fin n → Fin n) (fA fB : Node n → Node n → Bool)
    (x y : Node n) : Decidable (Res w fA fB x y) := by
  unfold Res; infer_instance

private lemma res_asymm {n : ℕ} {w : Fin n → Fin n} {fA fB : Node n → Node n → Bool}
    {x y : Node n} (h1 : Res w fA fB x y) (h2 : Res w fA fB y x) : False := by
  rcases h1 with ⟨ha1, hb1, hfa1⟩ | ⟨ha1, hfa1, hb1⟩ <;>
  rcases h2 with ⟨ha2, hb2, hfa2⟩ | ⟨ha2, hfa2, hb2⟩
  · exact allowed_asymm ha1 ha2
  · rw [hfa1] at hfa2; cases hfa2
  · rw [hb1] at hb2; cases hb2
  · exact allowed_asymm ha1 ha2

private lemma res_balance_eq {n : ℕ} {w : Fin n → Fin n} {fA fB : Node n → Node n → Bool}
    (hfA : ValidFlow w fA) (hfB : ValidFlow w fB) (x : Node n) :
    ((Finset.univ.filter fun y => Res w fA fB x y).card : ℤ) -
    ((Finset.univ.filter fun y => Res w fA fB y x).card : ℤ) =
    ((outdeg fB x : ℤ) - (indeg fB x : ℤ)) - ((outdeg fA x : ℤ) - (indeg fA x : ℤ)) := by
  have hcast : ∀ (p : Node n → Prop) [DecidablePred p],
      ((Finset.univ.filter p).card : ℤ) = ∑ y : Node n, if p y then (1 : ℤ) else 0 := by
    intro p _; simp [Finset.sum_boole]
  unfold outdeg indeg
  rw [hcast, hcast, hcast, hcast, hcast, hcast]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : Allowed w x y
  · have hyx : ¬ Allowed w y x := fun h => allowed_asymm hxy h
    have hAyx : fA y x = false := by
      cases h : fA y x
      · rfl
      · exact (hyx (hfA.allowed y x h)).elim
    have hByx : fB y x = false := by
      cases h : fB y x
      · rfl
      · exact (hyx (hfB.allowed y x h)).elim
    cases h1 : fA x y <;> cases h2 : fB x y <;> simp [Res, hxy, hyx, h1, h2, hAyx, hByx]
  · by_cases hyx : Allowed w y x
    · have hAxy : fA x y = false := by
        cases h : fA x y
        · rfl
        · exact (hxy (hfA.allowed x y h)).elim
      have hBxy : fB x y = false := by
        cases h : fB x y
        · rfl
        · exact (hxy (hfB.allowed x y h)).elim
      cases h1 : fA y x <;> cases h2 : fB y x <;> simp [Res, hxy, hyx, h1, h2, hAxy, hBxy]
    · have hAxy : fA x y = false := by
        cases h : fA x y
        · rfl
        · exact (hxy (hfA.allowed x y h)).elim
      have hBxy : fB x y = false := by
        cases h : fB x y
        · rfl
        · exact (hxy (hfB.allowed x y h)).elim
      have hAyx : fA y x = false := by
        cases h : fA y x
        · rfl
        · exact (hyx (hfA.allowed y x h)).elim
      have hByx : fB y x = false := by
        cases h : fB y x
        · rfl
        · exact (hyx (hfB.allowed y x h)).elim
      simp [Res, hxy, hyx, hAxy, hBxy, hAyx, hByx]

private lemma reachable_snk {n : ℕ} {w : Fin n → Fin n} {fA fB : Node n → Node n → Bool}
    (hfA : ValidFlow w fA) (hfB : ValidFlow w fB) (hlt : outdeg fA .src < outdeg fB .src) :
    Relation.ReflTransGen (Res w fA fB) .src .snk := by
  classical
  by_contra hnsnk
  let U : Finset (Node n) :=
    Finset.univ.filter fun x => Relation.ReflTransGen (Res w fA fB) .src x
  have hsrcU : .src ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hsnkU : .snk ∉ U := by
    intro h
    exact hnsnk (Finset.mem_filter.mp h).2
  have hclosed : ∀ x ∈ U, ∀ y, Res w fA fB x y → y ∈ U := by
    intro x hx y hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.tail hxy⟩
  have hsum_pos : (0 : ℤ) < ∑ x ∈ U,
      (((Finset.univ.filter fun y => Res w fA fB x y).card : ℤ) -
       ((Finset.univ.filter fun y => Res w fA fB y x).card : ℤ)) := by
    have hterm : ∀ x ∈ U,
        (((Finset.univ.filter fun y => Res w fA fB x y).card : ℤ) -
         ((Finset.univ.filter fun y => Res w fA fB y x).card : ℤ)) =
        if x = .src then (outdeg fB .src : ℤ) - (outdeg fA .src : ℤ) else 0 := by
      intro x hx
      rw [res_balance_eq hfA hfB x]
      by_cases hxs : x = .src
      · subst hxs
        rw [if_pos rfl, indeg_src hfA, indeg_src hfB]
        simp
      · rw [if_neg hxs]
        have hxsnk : x ≠ .snk := fun h => hsnkU (h ▸ hx)
        rw [hfA.bal x hxs hxsnk, hfB.bal x hxs hxsnk]
        ring
    rw [Finset.sum_congr rfl hterm]
    simp [hsrcU]
    omega
  have hsum_le : ∑ x ∈ U,
      (((Finset.univ.filter fun y => Res w fA fB x y).card : ℤ) -
       ((Finset.univ.filter fun y => Res w fA fB y x).card : ℤ)) ≤ 0 := by
    have hcast : ∀ (p : Node n → Prop) [DecidablePred p],
        ((Finset.univ.filter p).card : ℤ) = ∑ y : Node n, if p y then (1 : ℤ) else 0 := by
      intro p _; simp [Finset.sum_boole]
    rw [Finset.sum_sub_distrib]
    have hout : ∑ x ∈ U, ((Finset.univ.filter fun y => Res w fA fB x y).card : ℤ) =
        ∑ x ∈ U, ∑ y ∈ U, if Res w fA fB x y then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hcast]
      symm
      apply Finset.sum_subset (Finset.subset_univ U)
      intro y _ hyU
      rw [if_neg]
      intro hxy
      exact hyU (hclosed x hx y hxy)
    have hin : ∑ x ∈ U, ∑ y ∈ U, (if Res w fA fB y x then (1 : ℤ) else 0) ≤
        ∑ x ∈ U, ((Finset.univ.filter fun y => Res w fA fB y x).card : ℤ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [hcast]
      apply Finset.sum_le_univ_sum_of_nonneg
      intro y; split_ifs <;> norm_num
    rw [hout]
    have hcomm : ∑ x ∈ U, ∑ y ∈ U, (if Res w fA fB x y then (1 : ℤ) else 0) =
        ∑ x ∈ U, ∑ y ∈ U, (if Res w fA fB y x then (1 : ℤ) else 0) := by
      rw [Finset.sum_comm]
    linarith
  linarith

private lemma exists_list_of_rtg {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ L : List α, L.head? = some a ∧ L.getLast? = some b ∧ L.IsChain R := by
  induction h with
  | refl => exact ⟨[a], rfl, rfl, List.isChain_singleton a⟩
  | @tail c d _ hcd ih =>
    obtain ⟨L, hhead, hlast, hchain⟩ := ih
    refine ⟨L ++ [d], ?_, ?_, ?_⟩
    · cases L with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · simp
    · rw [List.isChain_append]
      refine ⟨hchain, List.isChain_singleton d, ?_⟩
      intro x hx y hy
      simp [hlast] at hx
      simp at hy
      subst hx; subst hy
      exact hcd

private lemma exists_nodup_path {α : Type*} [DecidableEq α] {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ L : List α, L.Nodup ∧ L.head? = some a ∧ L.getLast? = some b ∧ L.IsChain R := by
  obtain ⟨L, hhead, hlast, hchain⟩ := exists_list_of_rtg h
  suffices ∀ m, ∀ L : List α, L.length ≤ m → L.head? = some a → L.getLast? = some b →
      L.IsChain R → ∃ P : List α, P.Nodup ∧ P.head? = some a ∧ P.getLast? = some b ∧ P.IsChain R from
    this L.length L le_rfl hhead hlast hchain
  intro m
  induction m with
  | zero =>
    intro L hlen hhead _ _
    cases L with
    | nil => simp at hhead
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro L hlen hhead hlast hchain
    by_cases hnd : L.Nodup
    · exact ⟨L, hnd, hhead, hlast, hchain⟩
    · obtain ⟨s, x, t, u, rfl⟩ : ∃ s x t u, L = s ++ x :: t ++ x :: u := by
        have hnot : ¬ L.Nodup := hnd
        clear hnd hlen hhead hlast hchain
        induction L with
        | nil => exact (hnot List.nodup_nil).elim
        | cons y ys ihL =>
          rw [List.nodup_cons] at hnot
          push Not at hnot
          by_cases hy : y ∈ ys
          · obtain ⟨t, u, rfl⟩ := List.append_of_mem hy
            exact ⟨[], y, t, u, rfl⟩
          · obtain ⟨s, x, t, u, rfl⟩ := ihL (hnot hy)
            exact ⟨y :: s, x, t, u, rfl⟩
      let L' := s ++ x :: u
      have hlen' : L'.length ≤ m := by
        simp only [L', List.length_append, List.length_cons] at hlen ⊢
        omega
      have hhead' : L'.head? = some a := by
        cases s with
        | nil => simpa [L'] using hhead
        | cons z zs => simpa [L'] using hhead
      have hlast' : L'.getLast? = some b := by
        have h1 : (s ++ x :: t ++ x :: u).getLast? = (x :: u).getLast? := by
          rw [show s ++ x :: t ++ x :: u = (s ++ x :: t) ++ (x :: u) by simp [List.append_assoc]]
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        have h2 : L'.getLast? = (x :: u).getLast? :=
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [h2, ← h1, hlast]
      have hchain' : L'.IsChain R := by
        have hsplit : s ++ x :: t ++ x :: u = (s ++ x :: t) ++ (x :: u) := by simp [List.append_assoc]
        have hA : (s ++ x :: (t ++ x :: u)).IsChain R := by simpa [List.append_assoc] using hchain
        rw [List.isChain_append] at hA
        have hB : ((s ++ x :: t) ++ (x :: u)).IsChain R := hsplit ▸ hchain
        rw [List.isChain_append] at hB
        rw [List.isChain_append]
        refine ⟨hA.1, hB.2.1, ?_⟩
        intro p hp q hq
        exact hA.2.2 p hp q (by simpa using hq)
      exact ih L' hlen' hhead' hlast' hchain'

private def flipEdge {n : ℕ} (w : Fin n → Fin n) (a b : Node n)
    (f : Node n → Node n → Bool) : Node n → Node n → Bool := fun x y =>
  if Allowed w a b then
    if x = a ∧ y = b then !f x y else f x y
  else if Allowed w b a then
    if x = b ∧ y = a then !f x y else f x y
  else f x y

private lemma card_filter_update {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → Bool) (z : α) (val : Bool) (hdiff : g z = !val) :
    ((Finset.univ.filter fun y => (if y = z then val else g y) = true).card : ℤ) =
    ((Finset.univ.filter fun y => g y = true).card : ℤ) + (if val = true then 1 else -1) := by
  let S := Finset.univ.filter fun y => g y = true
  let S' := Finset.univ.filter fun y => (if y = z then val else g y) = true
  cases val with
  | true =>
    have hnot : z ∉ S := by
      simp [S, hdiff]
    have hS' : S' = insert z S := by
      ext y
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hy : y = z
      · subst hy; simp
      · simp [hy]
    change (S'.card : ℤ) = (S.card : ℤ) + (if true = true then 1 else -1)
    rw [hS', Finset.card_insert_of_notMem hnot]
    simp
  | false =>
    have hmem : z ∈ S := by
      simp [S, hdiff]
    have hS' : S' = S.erase z := by
      ext y
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hy : y = z
      · subst hy; simp
      · simp [hy]
    change (S'.card : ℤ) = (S.card : ℤ) + (if false = true then 1 else -1)
    rw [hS', Finset.card_erase_of_mem hmem]
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨z, hmem⟩
    rw [if_neg (by decide), Nat.cast_sub hpos]
    push_cast; ring

private lemma flipEdge_step {n : ℕ} {w : Fin n → Fin n} {a b : Node n}
    {fA fB : Node n → Node n → Bool} (hres : Res w fA fB a b) :
    let fA' := flipEdge w a b fA
    let fB' := flipEdge w a b fB
    (∀ x y, fA' x y = true → Allowed w x y ∨ fA x y = true) ∧
    (∀ x y, fB' x y = true → Allowed w x y ∨ fB x y = true) ∧
    (∀ x : Node n,
      ((outdeg fA' x : ℤ) - (indeg fA' x : ℤ)) =
      ((outdeg fA x : ℤ) - (indeg fA x : ℤ)) + (if x = a then 1 else 0) - (if x = b then 1 else 0)) ∧
    (∀ x : Node n,
      ((outdeg fB' x : ℤ) - (indeg fB' x : ℤ)) =
      ((outdeg fB x : ℤ) - (indeg fB x : ℤ)) - (if x = a then 1 else 0) + (if x = b then 1 else 0)) ∧
    (∀ x y : Node n,
      (if fA' x y = true then 1 else 0) + (if fB' x y = true then 1 else 0) =
      (if fA x y = true then 1 else 0) + (if fB x y = true then 1 else 0)) ∧
    (∀ x y : Node n, (x ≠ a ∨ y ≠ b) → (x ≠ b ∨ y ≠ a) → fA' x y = fA x y ∧ fB' x y = fB x y) := by
  intro fA' fB'
  rcases hres with ⟨hab, hB, hA⟩ | ⟨hba, hA, hB⟩
  · have hnba : ¬ Allowed w b a := fun h => allowed_asymm hab h
    have hfA' : ∀ x y, fA' x y = if x = a ∧ y = b then true else fA x y := by
      intro x y
      simp only [fA', flipEdge, if_pos hab]
      by_cases h : x = a ∧ y = b
      · rcases h with ⟨rfl, rfl⟩; simp [hA]
      · simp [h]
    have hfB' : ∀ x y, fB' x y = if x = a ∧ y = b then false else fB x y := by
      intro x y
      simp only [fB', flipEdge, if_pos hab]
      by_cases h : x = a ∧ y = b
      · rcases h with ⟨rfl, rfl⟩; simp [hB]
      · simp [h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y h; rw [hfA'] at h
      by_cases he : x = a ∧ y = b
      · rcases he with ⟨rfl, rfl⟩; exact Or.inl hab
      · rw [if_neg he] at h; exact Or.inr h
    · intro x y h; rw [hfB'] at h
      by_cases he : x = a ∧ y = b
      · rw [if_pos he] at h; cases h
      · rw [if_neg he] at h; exact Or.inr h
    · intro x
      have hout : (outdeg fA' x : ℤ) = (outdeg fA x : ℤ) + if x = a then 1 else 0 := by
        unfold outdeg
        by_cases hxa : x = a
        · rw [hxa, if_pos rfl]
          have heq : ∀ y, fA' a y = if y = b then true else fA a y := fun y => by simp [hfA']
          simp_rw [heq]
          simpa using card_filter_update (fun y => fA a y) b true (by simp [hA])
        · rw [if_neg hxa, add_zero]
          congr 2; ext y; simp [hfA', hxa]
      have hin : (indeg fA' x : ℤ) = (indeg fA x : ℤ) + if x = b then 1 else 0 := by
        unfold indeg
        by_cases hxb : x = b
        · rw [hxb, if_pos rfl]
          have heq : ∀ y, fA' y b = if y = a then true else fA y b := fun y => by simp [hfA']
          simp_rw [heq]
          simpa using card_filter_update (fun y => fA y b) a true (by simp [hA])
        · rw [if_neg hxb, add_zero]
          congr 2; ext y; simp [hfA', hxb]
      linarith
    · intro x
      have hout : (outdeg fB' x : ℤ) = (outdeg fB x : ℤ) - if x = a then 1 else 0 := by
        unfold outdeg
        by_cases hxa : x = a
        · rw [hxa, if_pos rfl]
          have heq : ∀ y, fB' a y = if y = b then false else fB a y := fun y => by simp [hfB']
          simp_rw [heq]
          have hc := card_filter_update (fun y => fB a y) b false (by simp [hB])
          rw [if_neg (by decide)] at hc; linarith
        · rw [if_neg hxa, sub_zero]
          congr 2; ext y; simp [hfB', hxa]
      have hin : (indeg fB' x : ℤ) = (indeg fB x : ℤ) - if x = b then 1 else 0 := by
        unfold indeg
        by_cases hxb : x = b
        · rw [hxb, if_pos rfl]
          have heq : ∀ y, fB' y b = if y = a then false else fB y b := fun y => by simp [hfB']
          simp_rw [heq]
          have hc := card_filter_update (fun y => fB y b) a false (by simp [hB])
          rw [if_neg (by decide)] at hc; linarith
        · rw [if_neg hxb, sub_zero]
          congr 2; ext y; simp [hfB', hxb]
      linarith
    · intro x y
      rw [hfA', hfB']
      by_cases he : x = a ∧ y = b
      · rcases he with ⟨rfl, rfl⟩; simp [hA, hB]
      · simp [he]
    · intro x y h1 _
      rw [hfA', hfB']
      have hne : ¬ (x = a ∧ y = b) := fun h => by
        rcases h1 with h1 | h1 <;> [exact h1 h.1; exact h1 h.2]
      simp [hne]
  · have hnab : ¬ Allowed w a b := fun h => allowed_asymm h hba
    have hfA' : ∀ x y, fA' x y = if x = b ∧ y = a then false else fA x y := by
      intro x y
      simp only [fA', flipEdge, if_neg hnab, if_pos hba]
      by_cases h : x = b ∧ y = a
      · rcases h with ⟨rfl, rfl⟩; simp [hA]
      · simp [h]
    have hfB' : ∀ x y, fB' x y = if x = b ∧ y = a then true else fB x y := by
      intro x y
      simp only [fB', flipEdge, if_neg hnab, if_pos hba]
      by_cases h : x = b ∧ y = a
      · rcases h with ⟨rfl, rfl⟩; simp [hB]
      · simp [h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y h; rw [hfA'] at h
      by_cases he : x = b ∧ y = a
      · rw [if_pos he] at h; cases h
      · rw [if_neg he] at h; exact Or.inr h
    · intro x y h; rw [hfB'] at h
      by_cases he : x = b ∧ y = a
      · rcases he with ⟨rfl, rfl⟩; exact Or.inl hba
      · rw [if_neg he] at h; exact Or.inr h
    · intro x
      have hout : (outdeg fA' x : ℤ) = (outdeg fA x : ℤ) - if x = b then 1 else 0 := by
        unfold outdeg
        by_cases hxb : x = b
        · rw [hxb, if_pos rfl]
          have heq : ∀ y, fA' b y = if y = a then false else fA b y := fun y => by simp [hfA']
          simp_rw [heq]
          have hc := card_filter_update (fun y => fA b y) a false (by simp [hA])
          rw [if_neg (by decide)] at hc; linarith
        · rw [if_neg hxb, sub_zero]
          congr 2; ext y; simp [hfA', hxb]
      have hin : (indeg fA' x : ℤ) = (indeg fA x : ℤ) - if x = a then 1 else 0 := by
        unfold indeg
        by_cases hxa : x = a
        · rw [hxa, if_pos rfl]
          have heq : ∀ y, fA' y a = if y = b then false else fA y a := fun y => by simp [hfA']
          simp_rw [heq]
          have hc := card_filter_update (fun y => fA y a) b false (by simp [hA])
          rw [if_neg (by decide)] at hc; linarith
        · rw [if_neg hxa, sub_zero]
          congr 2; ext y; simp [hfA', hxa]
      linarith
    · intro x
      have hout : (outdeg fB' x : ℤ) = (outdeg fB x : ℤ) + if x = b then 1 else 0 := by
        unfold outdeg
        by_cases hxb : x = b
        · rw [hxb, if_pos rfl]
          have heq : ∀ y, fB' b y = if y = a then true else fB b y := fun y => by simp [hfB']
          simp_rw [heq]
          simpa using card_filter_update (fun y => fB b y) a true (by simp [hB])
        · rw [if_neg hxb, add_zero]
          congr 2; ext y; simp [hfB', hxb]
      have hin : (indeg fB' x : ℤ) = (indeg fB x : ℤ) + if x = a then 1 else 0 := by
        unfold indeg
        by_cases hxa : x = a
        · rw [hxa, if_pos rfl]
          have heq : ∀ y, fB' y a = if y = b then true else fB y a := fun y => by simp [hfB']
          simp_rw [heq]
          simpa using card_filter_update (fun y => fB y a) b true (by simp [hB])
        · rw [if_neg hxa, add_zero]
          congr 2; ext y; simp [hfB', hxa]
      linarith
    · intro x y
      rw [hfA', hfB']
      by_cases he : x = b ∧ y = a
      · rcases he with ⟨rfl, rfl⟩; simp [hA, hB]
      · simp [he]
    · intro x y _ h2
      rw [hfA', hfB']
      have hne : ¬ (x = b ∧ y = a) := fun h => by
        rcases h2 with h2 | h2 <;> [exact h2 h.1; exact h2 h.2]
      simp [hne]

private lemma augment_path {n : ℕ} {w : Fin n → Fin n} :
    ∀ (P : List (Node n)) (s t : Node n) (fA fB : Node n → Node n → Bool),
      P.Nodup → P.head? = some s → P.getLast? = some t → P.IsChain (Res w fA fB) →
      ∃ fC fD : Node n → Node n → Bool,
        (∀ x y, fC x y = true → Allowed w x y ∨ fA x y = true) ∧
        (∀ x y, fD x y = true → Allowed w x y ∨ fB x y = true) ∧
        (∀ x, ((outdeg fC x : ℤ) - (indeg fC x : ℤ)) =
          ((outdeg fA x : ℤ) - (indeg fA x : ℤ)) + (if x = s then 1 else 0) - (if x = t then 1 else 0)) ∧
        (∀ x, ((outdeg fD x : ℤ) - (indeg fD x : ℤ)) =
          ((outdeg fB x : ℤ) - (indeg fB x : ℤ)) - (if x = s then 1 else 0) + (if x = t then 1 else 0)) ∧
        (∀ x y, (if fC x y = true then 1 else 0) + (if fD x y = true then 1 else 0) =
          (if fA x y = true then 1 else 0) + (if fB x y = true then 1 else 0)) := by
  intro P
  induction P with
  | nil => intro _ _ _ _ _ hhead; simp at hhead
  | cons a rest ih =>
    intro s t fA fB hnd hhead hlast hchain
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨fA, fB, fun _ _ h => Or.inr h, fun _ _ h => Or.inr h,
        fun _ => by ring, fun _ => by ring, fun _ _ => rfl⟩
    | cons b tail =>
      rw [List.nodup_cons] at hnd
      have hab : Res w fA fB a b := (List.isChain_cons_cons.mp hchain).1
      have hchain_tail : (b :: tail).IsChain (Res w fA fB) := (List.isChain_cons_cons.mp hchain).2
      have hlast_tail : (b :: tail).getLast? = some t := by simpa using hlast
      let fA1 := flipEdge w a b fA
      let fB1 := flipEdge w a b fB
      obtain ⟨hA1_all, hB1_all, hA1_bal, hB1_bal, hsum1, hkeep1⟩ := flipEdge_step hab
      have hchain_tail' : (b :: tail).IsChain (Res w fA1 fB1) := by
        have hmem_ne : ∀ u ∈ b :: tail, u ≠ a := fun u hu h => hnd.1 (h ▸ hu)
        have hgen : ∀ L : List (Node n), L.IsChain (Res w fA fB) → (∀ u ∈ L, u ≠ a) →
            L.IsChain (Res w fA1 fB1) := by
          intro L hL hne
          induction hL with
          | nil => exact .nil
          | singleton x => exact .singleton x
          | @cons_cons x y zs hxy hzs ihc =>
            refine List.isChain_cons_cons.mpr ⟨?_, ihc (fun u hu => hne u (List.mem_cons_of_mem _ hu))⟩
            have hx : x ≠ a := hne x (List.mem_cons_self ..)
            have hy : y ≠ a := hne y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hkxy := hkeep1 x y (Or.inl hx) (Or.inr hy)
            have hkyx := hkeep1 y x (Or.inl hy) (Or.inr hx)
            unfold Res at hxy ⊢
            dsimp only [fA1, fB1]
            rw [hkxy.1, hkxy.2, hkyx.1, hkyx.2]
            exact hxy
        exact hgen (b :: tail) hchain_tail hmem_ne
      obtain ⟨fC, fD, hC_all, hD_all, hC_bal, hD_bal, hsum2⟩ :=
        ih b t fA1 fB1 hnd.2 rfl hlast_tail hchain_tail'
      refine ⟨fC, fD, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y h
        rcases hC_all x y h with ha | h1
        · exact Or.inl ha
        · exact hA1_all x y h1
      · intro x y h
        rcases hD_all x y h with ha | h1
        · exact Or.inl ha
        · exact hB1_all x y h1
      · intro x; linarith [hC_bal x, hA1_bal x]
      · intro x; linarith [hD_bal x, hB1_bal x]
      · intro x y; rw [hsum2 x y, hsum1 x y]

private lemma maxCover_concave {n : ℕ} (w : Fin n → Fin n) (r : ℕ) (hr : 1 ≤ r) :
    maxCover w (r - 1) + maxCover w (r + 1) ≤ 2 * maxCover w r := by
  obtain ⟨mA, hA_cov, hA_eq⟩ := exists_maxCover w (r - 1)
  obtain ⟨mB, hB_cov, hB_eq⟩ := exists_maxCover w (r + 1)
  let fA := coverToFlow mA
  let fB := coverToFlow mB
  have hfA : ValidFlow w fA := coverToFlow_valid hA_cov
  have hfB : ValidFlow w fB := coverToFlow_valid hB_cov
  have hvalA : outdeg fA .src ≤ r - 1 := coverToFlow_val_le mA
  have hvalB : outdeg fB .src ≤ r + 1 := coverToFlow_val_le mB
  by_cases hle : outdeg fB .src ≤ r
  · obtain ⟨mB', hB'_cov, hB'_eq⟩ := exists_chain_cover_of_flow hfB hle
    have h1 : maxCover w (r - 1) ≤ maxCover w r := maxCover_mono w (by omega)
    have h2 : maxCover w (r + 1) ≤ maxCover w r := by
      rw [← hB_eq, ← coverToFlow_cov mB, ← hB'_eq]
      exact le_maxCover w hB'_cov
    omega
  · have hlt : outdeg fA .src < outdeg fB .src := by omega
    have hreach := reachable_snk hfA hfB hlt
    obtain ⟨P, hnd, hhead, hlast, hchain⟩ := exists_nodup_path hreach
    obtain ⟨fC, fD, hC_all, hD_all, hC_bal, hD_bal, hsum⟩ :=
      augment_path P .src .snk fA fB hnd hhead hlast hchain
    have hfC : ValidFlow w fC := by
      constructor
      · intro x y h
        rcases hC_all x y h with ha | h1
        · exact ha
        · exact hfA.allowed x y h1
      · intro x hx1 hx2
        have hb := hC_bal x
        rw [if_neg hx1, if_neg hx2, hfA.bal x hx1 hx2] at hb
        omega
    have hfD : ValidFlow w fD := by
      constructor
      · intro x y h
        rcases hD_all x y h with ha | h1
        · exact ha
        · exact hfB.allowed x y h1
      · intro x hx1 hx2
        have hb := hD_bal x
        rw [if_neg hx1, if_neg hx2, hfB.bal x hx1 hx2] at hb
        omega
    have hvalC : outdeg fC .src ≤ r := by
      have hb := hC_bal .src
      rw [if_pos rfl, if_neg (by simp), indeg_src hfC, indeg_src hfA] at hb
      omega
    have hvalD : outdeg fD .src ≤ r := by
      have hb := hD_bal .src
      rw [if_pos rfl, if_neg (by simp), indeg_src hfD, indeg_src hfB] at hb
      omega
    obtain ⟨mC, hC_cov, hC_eq⟩ := exists_chain_cover_of_flow hfC hvalC
    obtain ⟨mD, hD_cov, hD_eq⟩ := exists_chain_cover_of_flow hfD hvalD
    have hcov_sum : flowCov fC + flowCov fD = flowCov fA + flowCov fB := by
      unfold flowCov
      have hcard : ∀ f : Node n → Node n → Bool,
          (Finset.univ.filter fun i : Fin n => f (.vin i) (.vout i) = true).card =
          ∑ i : Fin n, if f (.vin i) (.vout i) = true then 1 else 0 := by
        intro f; simp [Finset.sum_boole]
      rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact hsum (.vin i) (.vout i)
    have h1 := le_maxCover w hC_cov
    have h2 := le_maxCover w hD_cov
    rw [hC_eq] at h1
    rw [hD_eq] at h2
    have hfa : flowCov fA = maxCover w (r - 1) := by
      dsimp only [fA]; rw [coverToFlow_cov, hA_eq]
    have hfb : flowCov fB = maxCover w (r + 1) := by
      dsimp only [fB]; rw [coverToFlow_cov, hB_eq]
    omega

/-! ## Build `Nat.Partition n` from concave differences and verify `row` -/

private lemma diff_antitone {n : ℕ} (w : Fin n → Fin n) :
    Antitone (fun i : ℕ => maxCover w (i + 1) - maxCover w i) := by
  apply antitone_nat_of_succ_le
  intro i
  have h1 := maxCover_concave w (i + 1) (by omega)
  have hm1 := maxCover_mono w (Nat.le_succ i)
  have hm2 := maxCover_mono w (Nat.le_succ (i + 1))
  simp only [Nat.add_sub_cancel] at h1
  omega

private lemma sum_diff_eq {n : ℕ} (w : Fin n → Fin n) (r : ℕ) :
    ∑ i ∈ Finset.range r, (maxCover w (i + 1) - maxCover w i) = maxCover w r := by
  induction r with
  | zero => simp [maxCover_zero]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hm := maxCover_mono w (show r ≤ r + 1 by omega)
    omega

private lemma exists_partition_row_eq {n : ℕ} (d : ℕ → ℕ)
    (hanti : Antitone d) (hsum : ∑ i ∈ Finset.range n, d i = n) :
    ∃ μ : Nat.Partition n, ∀ i < n, row μ i = d i := by
  let parts : Multiset ℕ := ((Finset.range n).val.map d).filter (fun x => 0 < x)
  have hpos : ∀ {p}, p ∈ parts → 0 < p := fun hp => (Multiset.mem_filter.mp hp).2
  have hparts_sum : parts.sum = n := by
    have h1 : (((Finset.range n).val.map d).filter (fun x => 0 < x)).sum =
        ((Finset.range n).val.map d).sum := by
      have hsplit := Multiset.filter_add_not (fun x : ℕ => 0 < x) ((Finset.range n).val.map d)
      have hzero : (((Finset.range n).val.map d).filter (fun x => ¬ 0 < x)).sum = 0 := by
        rw [Multiset.sum_eq_zero_iff]
        intro x hx
        have := (Multiset.mem_filter.mp hx).2
        omega
      have hs := congrArg Multiset.sum hsplit
      rw [Multiset.sum_add, hzero, add_zero] at hs
      exact hs
    rw [show parts = ((Finset.range n).val.map d).filter (fun x => 0 < x) from rfl, h1]
    simpa [Finset.sum] using hsum
  let μ : Nat.Partition n := ⟨parts, @hpos, hparts_sum⟩
  refine ⟨μ, fun i hi => ?_⟩
  have hdi_le : d i ≤ n := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  have hfilt : ∀ j ∈ Finset.Icc 1 n,
      (i < (μ.parts.filter (fun x => j ≤ x)).card) ↔ j ≤ d i := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcard_eq : (μ.parts.filter (fun x => j ≤ x)).card =
        ((Finset.range n).filter (fun k => j ≤ d k)).card := by
      have hff : μ.parts.filter (fun x => j ≤ x) =
          ((Finset.range n).val.map d).filter (fun x => j ≤ x) := by
        dsimp only [μ, parts]
        rw [Multiset.filter_filter]
        congr 1
        funext x
        exact propext ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
      rw [hff, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hcard_eq]
    constructor
    · intro hlt
      by_contra hnot
      push Not at hnot
      have hsub : (Finset.range n).filter (fun k => j ≤ d k) ⊆ Finset.range i := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        by_contra hge
        push Not at hge
        have := hanti hge
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    · intro hle
      have hsub : Finset.range (i + 1) ⊆ (Finset.range n).filter (fun k => j ≤ d k) := by
        intro k hk
        simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
        refine ⟨by omega, le_trans hle (hanti (by omega))⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
  unfold row
  have hset : (Finset.Icc 1 n).filter (fun j => i < (μ.parts.filter (fun x => j ≤ x)).card) =
      Finset.Icc 1 (d i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, hn⟩, hlt⟩
      exact ⟨h1, (hfilt j (Finset.mem_Icc.mpr ⟨h1, hn⟩)).mp hlt⟩
    · rintro ⟨h1, hjd⟩
      have hjn : j ≤ n := le_trans hjd hdi_le
      exact ⟨⟨h1, hjn⟩, (hfilt j (Finset.mem_Icc.mpr ⟨h1, hjn⟩)).mpr hjd⟩
  rw [hset]
  simp

end OMA.P_mo_506584_R3_H1

theorem OMA.solution : OMA.R_mo_506584_R3.H1 := by
  intro n w
  let d : ℕ → ℕ := fun i => OMA.P_mo_506584_R3_H1.maxCover w (i + 1) -
    OMA.P_mo_506584_R3_H1.maxCover w i
  have hsum : ∑ i ∈ Finset.range n, d i = n := by
    rw [OMA.P_mo_506584_R3_H1.sum_diff_eq w n, OMA.P_mo_506584_R3_H1.maxCover_ge_n w le_rfl]
  obtain ⟨μ, hrow⟩ := OMA.P_mo_506584_R3_H1.exists_partition_row_eq d
    (OMA.P_mo_506584_R3_H1.diff_antitone w) hsum
  refine ⟨μ, fun r hr => ?_⟩
  have hrsum : ∑ i ∈ Finset.range r, OMA.S_mo_506584.row μ i =
      OMA.P_mo_506584_R3_H1.maxCover w r := by
    calc ∑ i ∈ Finset.range r, OMA.S_mo_506584.row μ i
        = ∑ i ∈ Finset.range r, d i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hrow i (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)
      _ = OMA.P_mo_506584_R3_H1.maxCover w r := OMA.P_mo_506584_R3_H1.sum_diff_eq w r
  rw [hrsum]
  exact ⟨fun mark hcov => OMA.P_mo_506584_R3_H1.le_maxCover w hcov,
    OMA.P_mo_506584_R3_H1.exists_maxCover w r⟩
