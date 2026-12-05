import OMAStatements.S_mo_156993
import Mathlib

namespace OMA.P156993

open Cardinal OMA.S_mo_156993

/-- A subposet that is an antichain is not forcing equivalent to a poset in which every
condition has two incompatible extensions. -/
lemma not_equiv {κ μ : Cardinal.{0}} (P : Set (Coll κ μ))
    (hanti : ∀ a b : P, Compat (SubLE P) a b → a = b) (hne : P.Nonempty)
    (hsplit : ∀ q : Coll κ μ, ∃ q1 q2 : Coll κ μ,
      CollLE q1 q ∧ CollLE q2 q ∧ ¬ Compat CollLE q1 q2) :
    ¬ ForcingEquiv (SubLE P) (@CollLE κ μ) := by
  rintro ⟨R, rR, hrefl, htrans, e, f, ⟨_, he2, he3⟩, ⟨hf1, hf2, hf3⟩⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨q, hq⟩ := hf3 (e ⟨a, ha⟩)
  obtain ⟨q1, q2, h1, h2, hinc⟩ := hsplit q
  obtain ⟨a1, ha1⟩ := he3 (f q1)
  obtain ⟨a2, ha2⟩ := he3 (f q2)
  have key : ∀ (a' : P) (q' : Coll κ μ), CollLE q' q → rR (e a') (f q') → a' = ⟨a, ha⟩ := by
    intro a' q' hq' h'
    apply hanti
    by_contra hcon
    exact he2 _ _ hcon ⟨e a', hrefl _, htrans h' (htrans (hf1 _ _ hq') hq)⟩
  have e1 := key a1 q1 h1 ha1
  have e2 := key a2 q2 h2 ha2
  rw [e1] at ha1
  rw [e2] at ha2
  exact hf2 _ _ hinc ⟨e ⟨a, ha⟩, ha1, ha2⟩

/-- Every condition of the collapse of an uncountable cardinal to `ℵ₀` splits. -/
lemma split {μ : Cardinal.{0}} [Infinite (ℵ₀ : Cardinal.{0}).out] (α1 α2 : μ.out) (hα : α1 ≠ α2)
    (q : Coll ℵ₀ μ) :
    ∃ q1 q2 : Coll ℵ₀ μ, CollLE q1 q ∧ CollLE q2 q ∧ ¬ Compat CollLE q1 q2 := by
  classical
  have hfin : (supp q.1).Finite := Cardinal.lt_aleph0_iff_set_finite.1 q.2
  obtain ⟨y, hy⟩ := hfin.exists_notMem
  have hy' : q.1 y = none := by
    by_contra hne
    exact hy hne
  have hs : ∀ α : μ.out, #(supp (Function.update q.1 y (some α))) < ℵ₀ := by
    intro α
    apply Set.Finite.lt_aleph0
    apply (hfin.insert y).subset
    intro x hx
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      change Function.update q.1 y (some α) x ≠ none at hx
      change q.1 x ≠ none
      rwa [Function.update_of_ne hxy] at hx
  refine ⟨⟨_, hs α1⟩, ⟨_, hs α2⟩, ?_, ?_, ?_⟩
  · intro x hx
    have hxy : x ≠ y := by
      rintro rfl
      exact hx hy'
    exact Function.update_of_ne hxy _ _
  · intro x hx
    have hxy : x ≠ y := by
      rintro rfl
      exact hx hy'
    exact Function.update_of_ne hxy _ _
  · rintro ⟨c, hc1, hc2⟩
    have e1 := hc1 y (by simp)
    have e2 := hc2 y (by simp)
    simp only [Function.update_self] at e1 e2
    rw [e1] at e2
    exact hα (Option.some.inj e2)

/-- The one-point condition sending `x0` to `α`. -/
noncomputable def pt {μ : Cardinal.{0}} (x0 : (ℵ₀ : Cardinal.{0}).out) (α : μ.out) : Coll ℵ₀ μ := by
  classical
  refine ⟨Function.update (fun _ => none) x0 (some α), ?_⟩
  apply Set.Finite.lt_aleph0
  apply (Set.finite_singleton x0).subset
  intro x hx
  by_contra hne
  exact hx (Function.update_of_ne hne _ _)

lemma pt_apply {μ : Cardinal.{0}} (x0 : (ℵ₀ : Cardinal.{0}).out) (α : μ.out) :
    (pt x0 α).1 x0 = some α := by
  classical
  simp [pt]

lemma pt_inj {μ : Cardinal.{0}} (x0 : (ℵ₀ : Cardinal.{0}).out) :
    Function.Injective (pt (μ := μ) x0) := by
  intro α β h
  have h2 := congrArg (fun p : Coll ℵ₀ μ => p.1 x0) h
  simp only [pt_apply] at h2
  exact Option.some.inj h2

lemma le_eq {μ : Cardinal.{0}} (x0 : (ℵ₀ : Cardinal.{0}).out)
    (a b : (Set.range (pt (μ := μ) x0))) (h : SubLE _ a b) : a = b := by
  obtain ⟨_, α, rfl⟩ := a
  obtain ⟨_, β, rfl⟩ := b
  have h2 := h x0 (by simp [pt_apply])
  simp only [pt_apply] at h2
  have h3 : α = β := Option.some.inj h2
  subst h3
  rfl

end OMA.P156993

open Cardinal OMA.S_mo_156993 OMA.P156993

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156993.main) := by
  intro h
  have hK : Infinite (ℵ₀ : Cardinal.{0}).out :=
    Cardinal.infinite_iff.2 (by rw [Cardinal.mk_out])
  have hM : Infinite (Cardinal.continuum.{0}).out :=
    Cardinal.infinite_iff.2 (by rw [Cardinal.mk_out]; exact Cardinal.aleph0_lt_continuum.le)
  obtain ⟨x0⟩ : Nonempty (ℵ₀ : Cardinal.{0}).out := inferInstance
  obtain ⟨α1, α2, hα⟩ := exists_pair_ne (Cardinal.continuum.{0}).out
  have hne : (Set.range (pt (μ := Cardinal.continuum.{0}) x0)).Nonempty :=
    ⟨_, Set.mem_range_self α1⟩
  have hcl : LtClosed ℵ₀ (SubLE (Set.range (pt (μ := Cardinal.continuum.{0}) x0))) := by
    intro C hC _
    by_cases hCe : C = ∅
    · subst hCe
      obtain ⟨a, ha⟩ := hne
      exact ⟨⟨a, ha⟩, fun c hc => absurd hc (Set.notMem_empty c)⟩
    · obtain ⟨c0, hc0⟩ := Set.nonempty_iff_ne_empty.2 hCe
      refine ⟨c0, fun c hc => ?_⟩
      by_cases hcc : c0 = c
      · subst hcc
        intro x _
        rfl
      · rcases hC hc0 hc hcc with h1 | h1
        · exact h1
        · exact absurd (le_eq x0 _ _ h1).symm hcc
  have hcard : #(Set.range (pt (μ := Cardinal.continuum.{0}) x0)) = Cardinal.continuum.{0} := by
    rw [Cardinal.mk_range_eq _ (pt_inj x0), Cardinal.mk_out]
  refine not_equiv _ ?_ hne (split α1 α2 hα)
    (h ℵ₀ Cardinal.continuum.{0} le_rfl Cardinal.isRegular_aleph0 Cardinal.aleph0_lt_continuum
      _ hcl hcard)
  rintro a b ⟨c, hca, hcb⟩
  rw [← le_eq x0 _ _ hca, ← le_eq x0 _ _ hcb]
