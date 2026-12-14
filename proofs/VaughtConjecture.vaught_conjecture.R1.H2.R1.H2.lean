import OMAReductions.R_VaughtConjecture_vaught_conjecture_R1_H2_R1

-- Step VaughtConjecture.vaught_conjecture.R1.H2.R1.H2: hypothesis H2 of reduction VaughtConjecture.vaught_conjecture.R1.H2.R1
-- Credit: @MatEE404
-- H2 := ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols → ∀ (T : L.Theory) (n : ℕ), (¬ Countable (T.CompleteType (Fin n)) → continuum.{0} ≤ #(T.CompleteType (Fin n))) ∧ (Countable (T.CompleteType (Fin n)) ↔ ScatteredTypes T n)

open FirstOrder FirstOrder.Language Cardinal
open scoped Cardinal

namespace VaughtPerfectTypes

variable {L : FirstOrder.Language.{0,0}} {T : L.Theory} {n : ℕ}

lemma mem_inf_iff (p : T.CompleteType (Fin n)) (φ ψ : L[[Fin n]].Sentence) :
    φ ⊓ ψ ∈ p ↔ φ ∈ p ∧ ψ ∈ p := by
  show p ∈ T.typesWith (φ ⊓ ψ) ↔ p ∈ T.typesWith φ ∧ p ∈ T.typesWith ψ
  rw [Theory.CompleteType.typesWith_inf]
  rfl

lemma top_mem (p : T.CompleteType (Fin n)) : (⊤ : L[[Fin n]].Sentence) ∈ p := by
  show p ∈ T.typesWith ⊤
  rw [Theory.CompleteType.typesWith_top]
  trivial

lemma eq_of_subset {p q : T.CompleteType (Fin n)} (h : ∀ ψ, ψ ∈ q → ψ ∈ p) : q = p := by
  apply SetLike.ext
  intro ψ
  refine ⟨h ψ, fun hp => ?_⟩
  by_contra hq
  exact (Theory.CompleteType.not_mem_iff p ψ).1 (h _ ((Theory.CompleteType.not_mem_iff q ψ).2 hq)) hp

/-- Two distinct types in a set without isolated points split every formula they share. -/
lemma split (S : Set (T.CompleteType (Fin n)))
    (hS : ∀ p ∈ S, ∀ φ ∈ p, ∃ q ∈ S, φ ∈ q ∧ q ≠ p) (φ : L[[Fin n]].Sentence)
    (hφ : ∃ p ∈ S, φ ∈ p) :
    ∃ ψ : L[[Fin n]].Sentence, (∃ p ∈ S, φ ⊓ ψ ∈ p) ∧ (∃ p ∈ S, φ ⊓ ∼ψ ∈ p) := by
  obtain ⟨p, hp, hφp⟩ := hφ
  obtain ⟨q, hq, hφq, hne⟩ := hS p hp φ hφp
  have : ∃ ψ, ψ ∈ q ∧ ψ ∉ p := by
    by_contra h
    push_neg at h
    exact hne (eq_of_subset h)
  obtain ⟨ψ, hψq, hψp⟩ := this
  refine ⟨ψ, ⟨q, hq, (mem_inf_iff q φ ψ).2 ⟨hφq, hψq⟩⟩, ⟨p, hp, (mem_inf_iff p φ _).2 ⟨hφp, ?_⟩⟩⟩
  exact (Theory.CompleteType.not_mem_iff p ψ).2 hψp

/-- One branching step of the binary tree of formulas. -/
def child (sp : L[[Fin n]].Sentence → L[[Fin n]].Sentence) (φ : L[[Fin n]].Sentence) :
    Bool → L[[Fin n]].Sentence
  | true => φ ⊓ sp φ
  | false => φ ⊓ ∼(sp φ)

/-- The branch of the binary tree of formulas along `b`. -/
def chain (sp : L[[Fin n]].Sentence → L[[Fin n]].Sentence) (b : ℕ → Bool) :
    ℕ → L[[Fin n]].Sentence
  | 0 => ⊤
  | k + 1 => child sp (chain sp b k) (b k)

lemma mem_of_child {p : T.CompleteType (Fin n)} {sp : L[[Fin n]].Sentence → L[[Fin n]].Sentence}
    {φ : L[[Fin n]].Sentence} {c : Bool} (h : child sp φ c ∈ p) : φ ∈ p := by
  cases c
  · exact ((mem_inf_iff p _ _).1 h).1
  · exact ((mem_inf_iff p _ _).1 h).1

lemma child_ne {p : T.CompleteType (Fin n)} {sp : L[[Fin n]].Sentence → L[[Fin n]].Sentence}
    {φ : L[[Fin n]].Sentence} {c c' : Bool} (hc : c ≠ c')
    (h : child sp φ c ∈ p) (h' : child sp φ c' ∈ p) : False := by
  have key : sp φ ∈ p → ∼(sp φ) ∈ p → False :=
    fun a b' => (Theory.CompleteType.not_mem_iff p _).1 b' a
  cases c <;> cases c'
  · exact hc rfl
  · exact key ((mem_inf_iff p _ _).1 h').2 ((mem_inf_iff p _ _).1 h).2
  · exact key ((mem_inf_iff p _ _).1 h).2 ((mem_inf_iff p _ _).1 h').2
  · exact hc rfl

/-- A nonempty set of types without relatively isolated points gives continuum many types. -/
theorem continuum_le (S : Set (T.CompleteType (Fin n))) (hne : S.Nonempty)
    (hS : ∀ p ∈ S, ∀ φ ∈ p, ∃ q ∈ S, φ ∈ q ∧ q ≠ p) : 𝔠 ≤ #(T.CompleteType (Fin n)) := by
  classical
  let good : L[[Fin n]].Sentence → Prop := fun φ => ∃ p ∈ S, φ ∈ p
  let sp : L[[Fin n]].Sentence → L[[Fin n]].Sentence := fun φ =>
    if h : good φ then Classical.choose (split S hS φ h) else ⊤
  have hgood : ∀ φ, good φ → ∀ c, good (child sp φ c) := by
    intro φ h c
    have hs := Classical.choose_spec (split S hS φ h)
    have e : sp φ = Classical.choose (split S hS φ h) := dif_pos h
    cases c
    · show good (φ ⊓ ∼(sp φ))
      rw [e]
      exact hs.2
    · show good (φ ⊓ sp φ)
      rw [e]
      exact hs.1
  have hchain : ∀ b k, good (chain sp b k) := by
    intro b k
    induction k with
    | zero =>
      obtain ⟨p, hp⟩ := hne
      exact ⟨p, hp, top_mem p⟩
    | succ k ih => exact hgood _ ih (b k)
  let Th : (ℕ → Bool) → ℕ → L[[Fin n]].Theory := fun b k =>
    {φ | ∀ p : T.CompleteType (Fin n), chain sp b k ∈ p → φ ∈ p}
  have hmono : ∀ b, Monotone (Th b) := by
    intro b
    exact monotone_nat_of_le_succ fun k φ hφ p hp => hφ p (mem_of_child hp)
  have hsat : ∀ b,
      ((L.lhomWithConstants (Fin n)).onTheory T ∪ ⋃ k, Th b k).IsSatisfiable := by
    intro b
    have h1 : Theory.IsSatisfiable (⋃ k, Th b k) := by
      rw [Theory.isSatisfiable_directed_union_iff (hmono b).directed_le]
      intro k
      obtain ⟨p, -, hp⟩ := hchain b k
      exact p.isMaximal.1.mono fun φ hφ => hφ p hp
    refine h1.mono (Set.union_subset ?_ le_rfl)
    intro φ hφ
    exact Set.mem_iUnion.2 ⟨0, fun p _ => p.subset hφ⟩
  have hex : ∀ b, ∃ t : T.CompleteType (Fin n), ∀ k, chain sp b k ∈ t := by
    intro b
    have hn : {p : T.CompleteType (Fin n) | (⋃ k, Th b k) ⊆ ↑p}.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      exact (Theory.CompleteType.setOfPred_subset_eq_empty_iff _).1 h (hsat b)
    obtain ⟨t, ht⟩ := hn
    refine ⟨t, fun k => ht (Set.mem_iUnion.2 ⟨k, ?_⟩)⟩
    show ∀ p : T.CompleteType (Fin n), chain sp b k ∈ p → chain sp b k ∈ p
    exact fun _ hp => hp
  choose t ht using hex
  have tinj : Function.Injective t := by
    intro b b' hbb
    have hd : ∀ k, chain sp b k = chain sp b' k → b k = b' k := by
      intro k hk
      by_contra hne'
      have x := ht b (k + 1)
      have y := ht b' (k + 1)
      rw [hbb] at x
      change child sp (chain sp b k) (b k) ∈ t b' at x
      change child sp (chain sp b' k) (b' k) ∈ t b' at y
      rw [hk] at x
      exact child_ne hne' x y
    have he : ∀ k, chain sp b k = chain sp b' k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change child sp (chain sp b k) (b k) = child sp (chain sp b' k) (b' k)
        rw [hd k ih, ih]
    funext k
    exact hd k (he k)
  have hb : 𝔠 ≤ #(ℕ → Bool) := by
    rw [← Cardinal.mk_set_nat]
    refine Cardinal.mk_le_of_injective (f := fun s : Set ℕ => fun k => decide (k ∈ s)) ?_
    intro s s' h
    ext k
    simpa using congrFun h k
  exact hb.trans (Cardinal.mk_le_of_injective tinj)

/-- If every nonempty set of types has a relatively isolated point, there are countably many types. -/
theorem countable_of_scattered [Countable L.Symbols]
    (hS : ∀ S : Set (T.CompleteType (Fin n)), S.Nonempty →
      ∃ p ∈ S, ∃ φ : L[[Fin n]].Sentence, φ ∈ p ∧ ∀ q ∈ S, φ ∈ q → q = p) :
    Countable (T.CompleteType (Fin n)) := by
  let U : Set (T.CompleteType (Fin n)) :=
    ⋃ φ ∈ {φ : L[[Fin n]].Sentence | (T.typesWith φ).Countable}, T.typesWith φ
  have hU : U.Countable := Set.Countable.biUnion (Set.to_countable _) fun φ h => h
  have hall : Uᶜ = ∅ := by
    by_contra h
    obtain ⟨p, hp, φ, hφ, hiso⟩ := hS Uᶜ (Set.nonempty_iff_ne_empty.2 h)
    have hsub : T.typesWith φ ⊆ U ∪ {p} := by
      intro q hq
      by_cases hqU : q ∈ U
      · exact Or.inl hqU
      · exact Or.inr (hiso q hqU hq)
    have hc : (T.typesWith φ).Countable := (hU.union (Set.countable_singleton p)).mono hsub
    exact hp (Set.mem_biUnion hc hφ)
  have hUu : U = Set.univ := Set.compl_empty_iff.1 hall
  rw [hUu] at hU
  exact Set.countable_univ_iff.1 hU

end VaughtPerfectTypes

open VaughtPerfectTypes in
theorem OMA.solution : OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1.H2 := by
  intro L hL T n
  have := hL
  have scat_count : (∀ S : Set (T.CompleteType (Fin n)), S.Nonempty →
      ∃ p ∈ S, ∃ φ : L[[Fin n]].Sentence, φ ∈ p ∧ ∀ q ∈ S, φ ∈ q → q = p) →
      Countable (T.CompleteType (Fin n)) := countable_of_scattered
  have perfect : ¬ (∀ S : Set (T.CompleteType (Fin n)), S.Nonempty →
      ∃ p ∈ S, ∃ φ : L[[Fin n]].Sentence, φ ∈ p ∧ ∀ q ∈ S, φ ∈ q → q = p) →
      continuum.{0} ≤ #(T.CompleteType (Fin n)) := by
    intro h
    push_neg at h
    obtain ⟨S, hne, hS⟩ := h
    exact continuum_le S hne hS
  refine ⟨fun h => perfect fun hs => h (scat_count hs), fun hc => ?_, scat_count⟩
  by_contra h
  exact Cardinal.aleph0_lt_continuum.not_ge ((perfect h).trans Cardinal.mk_le_aleph0)
