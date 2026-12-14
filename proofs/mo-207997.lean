import OMAStatements.S_mo_207997
import Mathlib

-- Problem: mo-207997
-- Upstream: https://mathoverflow.net/questions/207997
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_207997

open Set OMA.S_mo_207997

abbrev Word := List Bool

noncomputable def enum : ℕ ≃ Word :=
  Classical.choice nonempty_equiv_of_countable

def cmp (s t : Word) : Prop := s <+: t ∨ t <+: s

def chain (C : Set Word) : Prop := ∀ s ∈ C, ∀ t ∈ C, cmp s t

def hit (m j : ℕ) (s : Word) : Prop :=
  ∃ i ≤ m, ∀ r ≤ j, ∃ k, s[Nat.pair i (Nat.pair r k)]? = some true

theorem hit_mono {m m' j : ℕ} {s t : Word} (hm : m ≤ m') (hst : s <+: t)
    (h : hit m j s) : hit m' j t := by
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, hi.trans hm, fun r hr => ?_⟩
  obtain ⟨k, hk⟩ := h r hr
  obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.mp hk
  exact ⟨k, List.getElem?_eq_some_iff.mpr
    ⟨hl.trans_le hst.length_le, (hst.getElem hl).symm.trans hv⟩⟩

def good (m : ℕ) (C : Set Word) : Prop :=
  chain C ∧ ∀ j, ∃ s ∈ C, hit m j s

def treeIdeal (S : Set Word) : Prop :=
  ∃ L m, ∃ F : Finset (Set Word),
    (∀ C ∈ F, good m C) ∧
    ∀ s ∈ S, L ≤ s.length → ∃ C ∈ F, s ∈ C

theorem prefix_of_cmp {s t : Word} (h : cmp s t) (hl : s.length ≤ t.length) :
    s <+: t := by
  rcases h with h | h
  · exact h
  · rw [h.eq_of_length_le hl]

theorem cmp_of_prefix {s t u : Word} (hs : s <+: u) (ht : t <+: u) : cmp s t := by
  rcases le_total s.length t.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le hs ht h)
  · exact Or.inr (List.prefix_of_prefix_length_le ht hs h)

theorem take_eq_of_le {s t : Word} {a b : ℕ} (h : a ≤ b)
    (he : s.take b = t.take b) : s.take a = t.take a := by
  have hh := congrArg (List.take a) he
  simpa [List.take_take, min_eq_left h] using hh

theorem uniform_bound {α : Type*} (F : Finset α) (P : α → ℕ → Prop)
    (h : ∀ a ∈ F, ∃ n, P a n)
    (hm : ∀ a n n', n ≤ n' → P a n → P a n') :
    ∃ n, ∀ a ∈ F, P a n := by
  classical
  let d : α → ℕ := fun a => if ha : a ∈ F then Classical.choose (h a ha) else 0
  refine ⟨F.sup d, fun a ha => hm a (d a) (F.sup d) (Finset.le_sup ha) ?_⟩
  simpa only [d, dif_pos ha] using Classical.choose_spec (h a ha)

def coherent (L : ℕ) (S : Set Word) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, L ≤ s.length → L ≤ t.length →
    s.take L = t.take L → cmp s t

def extensionProp (L m : ℕ) (S : Set Word) : Prop :=
  ∀ s ∈ S, L ≤ s.length → ∀ j, ∃ t ∈ S, s <+: t ∧ hit m j t

theorem separate (C D : Set Word) (hc : chain C) (hd : chain D) :
    ∃ L, ∀ s ∈ C, ∀ t ∈ D, L ≤ s.length → L ≤ t.length →
      s.take L = t.take L → cmp s t := by
  classical
  by_cases hh : ∀ s ∈ C, ∀ t ∈ D, cmp s t
  · exact ⟨0, fun s hs t ht _ _ _ => hh s hs t ht⟩
  · push Not at hh
    obtain ⟨u, hu, v, hv, huv⟩ := hh
    refine ⟨max u.length v.length, fun s hs t ht hsl htl heq => ?_⟩
    have hus : u <+: s := prefix_of_cmp (hc u hu s hs)
      ((le_max_left _ _).trans hsl)
    have hvt : v <+: t := prefix_of_cmp (hd v hv t ht)
      ((le_max_right _ _).trans htl)
    have h1 : u <+: s.take (max u.length v.length) := by
      apply List.prefix_of_prefix_length_le hus (List.take_prefix _ _)
      rw [List.length_take, min_eq_left hsl]
      exact le_max_left _ _
    have h2 : v <+: t.take (max u.length v.length) := by
      apply List.prefix_of_prefix_length_le hvt (List.take_prefix _ _)
      rw [List.length_take, min_eq_left htl]
      exact le_max_right _ _
    rw [← heq] at h2
    exact (huv (cmp_of_prefix h1 h2)).elim

theorem ideal_iff (S : Set Word) :
    treeIdeal S ↔ ∃ L m, coherent L S ∧ extensionProp L m S := by
  classical
  constructor
  · rintro ⟨L₀, m, F, hF, hcover⟩
    let P : Set Word × Set Word → ℕ → Prop := fun p L =>
      ∀ s ∈ p.1, ∀ t ∈ p.2, L ≤ s.length → L ≤ t.length →
        s.take L = t.take L → cmp s t
    have hp : ∀ p ∈ F ×ˢ F, ∃ L, P p L := by
      intro p hp
      have hp' := Finset.mem_product.mp hp
      exact separate p.1 p.2 (hF _ hp'.1).1 (hF _ hp'.2).1
    have hpm : ∀ p a b, a ≤ b → P p a → P p b := by
      intro p a b hab ha s hs t ht hsl htl he
      exact ha s hs t ht (hab.trans hsl) (hab.trans htl) (take_eq_of_le hab he)
    obtain ⟨L₁, hL₁⟩ := uniform_bound (F ×ˢ F) P hp hpm
    let R : Set Word → ℕ → Prop := fun C L =>
      (∀ N, ∃ s ∈ S, s ∈ C ∧ N ≤ s.length) ∨
        ∀ s ∈ S, s ∈ C → s.length < L
    have hr : ∀ C ∈ F, ∃ L, R C L := by
      intro C _
      by_cases h : ∀ N, ∃ s ∈ S, s ∈ C ∧ N ≤ s.length
      · exact ⟨0, Or.inl h⟩
      · push Not at h
        obtain ⟨L, hL⟩ := h
        refine ⟨L, Or.inr ?_⟩
        intro s hs hC
        exact hL s hs hC
    have hrm : ∀ C a b, a ≤ b → R C a → R C b := by
      intro C a b hab h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr fun s hs hc => (h s hs hc).trans_le hab
    obtain ⟨L₂, hL₂⟩ := uniform_bound F R hr hrm
    let L := max L₀ (max L₁ L₂)
    have h0 : L₀ ≤ L := le_max_left _ _
    have h1 : L₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : L₂ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨L, m, ?_, ?_⟩
    · intro s hs t ht hsl htl he
      obtain ⟨C, hC, hsC⟩ := hcover s hs (h0.trans hsl)
      obtain ⟨D, hD, htD⟩ := hcover t ht (h0.trans htl)
      exact hpm (C,D) L₁ L h1 (hL₁ (C,D) (Finset.mem_product.mpr ⟨hC,hD⟩))
        s hsC t htD hsl htl he
    · intro s hs hsl j
      obtain ⟨C, hC, hsC⟩ := hcover s hs (h0.trans hsl)
      have hun : ∀ N, ∃ t ∈ S, t ∈ C ∧ N ≤ t.length := by
        rcases hL₂ C hC with h | h
        · exact h
        · exact (not_lt_of_ge (h2.trans hsl) (h s hs hsC)).elim
      obtain ⟨u, huC, hu⟩ := (hF C hC).2 j
      obtain ⟨t, htS, htC, htL⟩ := hun (max s.length u.length)
      refine ⟨t, htS, prefix_of_cmp ((hF C hC).1 s hsC t htC)
        ((le_max_left _ _).trans htL), ?_⟩
      exact hit_mono le_rfl (prefix_of_cmp ((hF C hC).1 u huC t htC)
        ((le_max_right _ _).trans htL)) hu
  · rintro ⟨L, m, hc, he⟩
    let A : Set Word := {p | ∃ s ∈ S, L ≤ s.length ∧ s.take L = p}
    have hA : A.Finite := (List.finite_length_le Bool L).subset (by
      rintro p ⟨s, _, hs, rfl⟩
      simp [List.length_take, min_eq_left hs])
    let C : Word → Set Word := fun p => {s | s ∈ S ∧ L ≤ s.length ∧ s.take L = p}
    let F := hA.toFinset.image C
    refine ⟨L, m, F, ?_, ?_⟩
    · intro D hD
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hD
      have hpA : p ∈ A := hA.mem_toFinset.mp hp
      obtain ⟨s, hsS, hsL, hsp⟩ := hpA
      refine ⟨?_, fun j => ?_⟩
      · rintro u ⟨hu, huL, hup⟩ v ⟨hv, hvL, hvp⟩
        exact hc u hu v hv huL hvL (hup.trans hvp.symm)
      · obtain ⟨t, htS, hst, ht⟩ := he s hsS hsL j
        have htL := hsL.trans hst.length_le
        have htk : s.take L = t.take L :=
          (hst.take L).eq_of_length (by simp [List.length_take, min_eq_left hsL,
            min_eq_left htL])
        exact ⟨t, ⟨htS, htL, htk.symm.trans hsp⟩, ht⟩
    · intro s hs hsl
      refine ⟨C (s.take L), Finset.mem_image.mpr ⟨s.take L, ?_, rfl⟩, hs, hsl, rfl⟩
      exact hA.mem_toFinset.mpr ⟨s, hs, hsl, rfl⟩

theorem tree_finite {S : Set Word} (hS : S.Finite) : treeIdeal S := by
  obtain ⟨L, hL⟩ := (hS.image List.length).exists_le
  refine ⟨L+1, 0, ∅, by simp, fun s hs hsl => ?_⟩
  have hh := hL s.length ⟨s, hs, rfl⟩
  omega

theorem tree_subset {S T : Set Word} (h : S ⊆ T) (ht : treeIdeal T) : treeIdeal S := by
  obtain ⟨L,m,F,hF,hc⟩ := ht
  exact ⟨L,m,F,hF,fun s hs hl => hc s (h hs) hl⟩

theorem tree_union {S T : Set Word} (hs : treeIdeal S) (ht : treeIdeal T) :
    treeIdeal (S ∪ T) := by
  classical
  obtain ⟨L,m,F,hF,hc⟩ := hs
  obtain ⟨L',m',F',hF',hc'⟩ := ht
  refine ⟨max L L', max m m', F ∪ F', ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with h | h
    · refine ⟨(hF C h).1, fun j => ?_⟩
      obtain ⟨s, hs, hj⟩ := (hF C h).2 j
      exact ⟨s, hs, hit_mono (le_max_left _ _) (by rfl) hj⟩
    · refine ⟨(hF' C h).1, fun j => ?_⟩
      obtain ⟨s, hs, hj⟩ := (hF' C h).2 j
      exact ⟨s, hs, hit_mono (le_max_right _ _) (by rfl) hj⟩
  · intro s hs hsl
    rcases hs with hs | hs
    · obtain ⟨C,hC,hsC⟩ := hc s hs ((le_max_left _ _).trans hsl)
      exact ⟨C, Finset.mem_union.mpr (Or.inl hC),hsC⟩
    · obtain ⟨C,hC,hsC⟩ := hc' s hs ((le_max_right _ _).trans hsl)
      exact ⟨C, Finset.mem_union.mpr (Or.inr hC),hsC⟩

theorem tree_proper : ¬ treeIdeal univ := by
  intro h
  obtain ⟨L,m,hc,he⟩ := (ideal_iff univ).mp h
  let p := List.replicate L false
  let u := p ++ [false]
  let v := p ++ [true]
  have hu : u.length = L+1 := by simp [u,p]
  have hv : v.length = L+1 := by simp [v,p]
  have heq : u.take L = v.take L := by
    simp [u,v,p]
  have hcmp := hc u (mem_univ _) v (mem_univ _) (by omega) (by omega) heq
  have huv : u = v := hcmp.elim (fun h => h.eq_of_length (hu.trans hv.symm))
    (fun h => (h.eq_of_length (hv.trans hu.symm)).symm)
  simp [u,v] at huv

def pref (x : ℕ → Bool) (n : ℕ) : Word := List.ofFn fun i : Fin n => x i

theorem pref_length (x : ℕ → Bool) (n : ℕ) : (pref x n).length = n :=
  List.length_ofFn

theorem pref_le (x : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : pref x a <+: pref x b := by
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simpa only [pref_length], ?_⟩
  intro i hi
  simp [pref]

def branches (x : ℕ → Bool) : Set Word := range (pref x)

def pathGood (x : ℕ → Bool) : Prop :=
  ∃ i, ∀ j, ∃ k, x (Nat.pair i (Nat.pair j k)) = true

theorem good_branch (x : ℕ → Bool) : treeIdeal (branches x) ↔ pathGood x := by
  classical
  constructor
  · intro h
    obtain ⟨L,m,hc,he⟩ := (ideal_iff _).mp h
    have hpre : ∀ j, ∃ i ≤ m, ∀ r ≤ j, ∃ k, x (Nat.pair i (Nat.pair r k)) = true := by
      intro j
      obtain ⟨t,ht,_,hh⟩ := he (pref x L) (mem_range_self L) (by rw [pref_length]) j
      obtain ⟨n,rfl⟩ := ht
      obtain ⟨i,hi,hj⟩ := hh
      refine ⟨i,hi,fun r hr => ?_⟩
      obtain ⟨k,hk⟩ := hj r hr
      obtain ⟨hl,hv⟩ := List.getElem?_eq_some_iff.mp hk
      exact ⟨k, by simpa [pref] using hv⟩
    by_contra hn
    unfold pathGood at hn
    push Not at hn
    have hbad : ∀ i ∈ Finset.range (m+1), ∃ j, ∀ k, x (Nat.pair i (Nat.pair j k)) ≠ true :=
      fun i _ => hn i
    let d : ℕ → ℕ := fun i => if hi : i ∈ Finset.range (m+1) then
      Classical.choose (hbad i hi) else 0
    obtain ⟨i,hi,hj⟩ := hpre ((Finset.range (m+1)).sup d)
    have him : i ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
    obtain ⟨k,hk⟩ := hj (d i) (Finset.le_sup him)
    have hh : ∀ k, x (Nat.pair i (Nat.pair (d i) k)) ≠ true := by
      simpa only [d, dif_pos him] using Classical.choose_spec (hbad i him)
    exact hh k hk
  · rintro ⟨i,hi⟩
    refine ⟨0,i,{branches x},?_,?_⟩
    · intro C hC
      have hC' : C = branches x := Finset.mem_singleton.mp hC
      subst C
      refine ⟨?_,fun j => ?_⟩
      · rintro s ⟨a,rfl⟩ t ⟨b,rfl⟩
        exact (le_total a b).imp (pref_le x) (pref_le x)
      · choose k hk using hi
        let n := (Finset.range (j+1)).sup (fun r => Nat.pair i (Nat.pair r (k r))) + 1
        refine ⟨pref x n, mem_range_self n, i, le_rfl, fun r hr => ⟨k r,?_⟩⟩
        have hmem : r ∈ Finset.range (j+1) := Finset.mem_range.mpr (by omega)
        have hn : Nat.pair i (Nat.pair r (k r)) < n :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun r => Nat.pair i (Nat.pair r (k r))) hmem)
        simp only [pref, List.getElem?_ofFn, dif_pos hn, hk r]
    · exact fun s hs _ => ⟨branches x, Finset.mem_singleton_self _, hs⟩


theorem sigma3_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ Sigma03 X ↔ ∃ U : ℕ → ℕ → Set X, (∀ i j, IsOpen (U i j)) ∧
      ∀ x, x ∈ A ↔ ∃ i, ∀ j, x ∈ U i j := by
  classical
  constructor
  · rintro ⟨B,hB,rfl⟩
    have hb : ∀ i, ∃ U : ℕ → Set X, (∀ j, IsOpen (U j)) ∧
        B i = ⋃ j, (U j)ᶜ := hB
    choose U hU hEq using hb
    exact ⟨U, hU, fun x => by simp [hEq]⟩
  · rintro ⟨U,hU,hA⟩
    refine ⟨fun i => ⋃ j, (U i j)ᶜ, fun i => ⟨U i,hU i,rfl⟩, ?_⟩
    ext x
    simpa only [mem_iUnion, mem_compl_iff, not_exists, not_not] using hA x

def nodes (x : ℕ → Bool) : Set Word := {s | x (enum.symm s) = true}

def natIdeal : Set (Set ℕ) := {S | treeIdeal (enum '' S)}

theorem code_iff (x : ℕ → Bool) : x ∈ codeSet natIdeal ↔ treeIdeal (nodes x) := by
  change treeIdeal (enum '' {n | x n = true}) ↔ _
  have hh : enum '' {n | x n = true} = nodes x := by
    ext s
    constructor
    · rintro ⟨n, hn, rfl⟩
      simpa [nodes] using hn
    · intro hs
      exact ⟨enum.symm s, hs, enum.apply_symm_apply s⟩
  rw [hh]

theorem natIdeal_ideal : IsIdealOnNat natIdeal := by
  refine ⟨fun s hs => tree_finite (hs.image enum), ?_, ?_, ?_⟩
  · intro s t h ht
    exact tree_subset (image_mono h) ht
  · intro s t hs ht
    change treeIdeal (enum '' (s ∪ t))
    rw [image_union]
    exact tree_union hs ht
  · change ¬ treeIdeal (enum '' univ)
    rw [image_univ, enum.surjective.range_eq]
    exact tree_proper

theorem nodeClopen (s : Word) : IsClopen {x : ℕ → Bool | s ∈ nodes x} :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (enum.symm s))

def pairTest (L : ℕ) (s t : Word) : Set (ℕ → Bool) :=
  {x | s ∈ nodes x → t ∈ nodes x → L ≤ s.length → L ≤ t.length →
      s.take L = t.take L → cmp s t}

def extTest (L m : ℕ) (s : Word) (j : ℕ) : Set (ℕ → Bool) :=
  {x | s ∈ nodes x → L ≤ s.length → ∃ t ∈ nodes x, s <+: t ∧ hit m j t}

theorem openPairTest (L : ℕ) (s t : Word) : IsOpen (pairTest L s t) := by
  classical
  by_cases h : L ≤ s.length ∧ L ≤ t.length ∧ s.take L = t.take L ∧ ¬ cmp s t
  · have he : pairTest L s t =
        {x : ℕ → Bool | s ∈ nodes x}ᶜ ∪ {x : ℕ → Bool | t ∈ nodes x}ᶜ := by
      ext x
      simp only [pairTest, mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [he]
    exact (nodeClopen s).compl.isOpen.union (nodeClopen t).compl.isOpen
  · have he : pairTest L s t = univ := by
      ext x
      simp only [pairTest, mem_ofPred_eq, mem_univ, iff_true]
      intro _ _ hs ht he
      by_contra hn
      exact h ⟨hs,ht,he,hn⟩
    rw [he]
    exact isOpen_univ

theorem openExtTest (L m : ℕ) (s : Word) (j : ℕ) : IsOpen (extTest L m s j) := by
  classical
  by_cases hs : L ≤ s.length
  · have he : extTest L m s j = {x : ℕ → Bool | s ∈ nodes x}ᶜ ∪
        ⋃ t : {t : Word // s <+: t ∧ hit m j t}, {x : ℕ → Bool | (t : Word) ∈ nodes x} := by
      ext x
      simp only [extTest, mem_ofPred_eq, hs, true_implies, mem_union, mem_compl_iff,
        mem_iUnion, Subtype.exists]
      constructor
      · intro h
        by_cases h' : s ∈ nodes x
        · obtain ⟨t,ht,hp,hj⟩ := h h'
          exact Or.inr ⟨t, ⟨hp,hj⟩, ht⟩
        · exact Or.inl h'
      · rintro (h | ⟨t,⟨hp,hj⟩,ht⟩) hx
        · exact (h hx).elim
        · exact ⟨t,ht,hp,hj⟩
    rw [he]
    exact (nodeClopen s).compl.isOpen.union (isOpen_iUnion fun t => (nodeClopen t).isOpen)
  · have he : extTest L m s j = univ := by
      ext x
      simp [extTest, hs]
    rw [he]
    exact isOpen_univ

def tests (L m : ℕ) (n : ℕ) : Set (ℕ → Bool) :=
  pairTest L (enum (Nat.unpair n).1) (enum (Nat.unpair n).2) ∩
    extTest L m (enum (Nat.unpair n).1) (Nat.unpair n).2

theorem tests_iff (L m : ℕ) (x : ℕ → Bool) :
    (∀ n, x ∈ tests L m n) ↔ coherent L (nodes x) ∧ extensionProp L m (nodes x) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro s hs t ht hsl htl he
      have hh := (h (Nat.pair (enum.symm s) (enum.symm t))).1
      have hh' : x ∈ pairTest L s t := by
        simpa only [tests, Nat.unpair_pair, Equiv.apply_symm_apply] using hh
      exact hh' hs ht hsl htl he
    · intro s hs hsl j
      have hh := (h (Nat.pair (enum.symm s) j)).2
      have hh' : x ∈ extTest L m s j := by
        simpa only [tests, Nat.unpair_pair, Equiv.apply_symm_apply] using hh
      exact hh' hs hsl
  · rintro ⟨hc,he⟩ n
    exact ⟨fun hs ht => hc _ hs _ ht, fun hs hl => he _ hs hl _⟩

theorem code_sigma : codeSet natIdeal ∈ Sigma03 (ℕ → Bool) := by
  apply sigma3_iff.mpr
  refine ⟨fun i j => tests (Nat.unpair i).1 (Nat.unpair i).2 j, ?_, ?_⟩
  · intro i j
    exact (openPairTest _ _ _).inter (openExtTest _ _ _ _)
  · intro x
    rw [code_iff, ideal_iff]
    constructor
    · rintro ⟨L,m,h⟩
      exact ⟨Nat.pair L m, by simpa only [Nat.unpair_pair] using (tests_iff L m x).mpr h⟩
    · rintro ⟨i,hi⟩
      exact ⟨(Nat.unpair i).1,(Nat.unpair i).2,(tests_iff _ _ _).mp hi⟩

def cylinder (x : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {y | ∀ i < n, y i = x i}

theorem cylinder_open (x : ℕ → ℕ) (n : ℕ) : IsOpen (cylinder x n) := by
  have h : cylinder x n = ⋂ i : Fin n, {y : ℕ → ℕ | y i = x i} := by
    ext y
    simp only [cylinder, mem_ofPred_eq, mem_iInter, Fin.forall_iff]
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  change IsOpen ((fun y : ℕ → ℕ => y i.val) ⁻¹' {x i})
  exact (isOpen_discrete _).preimage (continuous_apply i.val)

theorem cylinder_eq {x y : ℕ → ℕ} {n : ℕ} (h : y ∈ cylinder x n) :
    cylinder y n = cylinder x n := by
  ext z
  change (∀ i < n, z i = y i) ↔ (∀ i < n, z i = x i)
  constructor
  · intro hz i hi
    exact (hz i hi).trans (h i hi)
  · intro hz i hi
    exact (hz i hi).trans (h i hi).symm

def inside (U : Set (ℕ → ℕ)) (n : ℕ) : Set (ℕ → ℕ) :=
  {x | cylinder x n ⊆ U}

theorem inside_clopen (U : Set (ℕ → ℕ)) (n : ℕ) : IsClopen (inside U n) := by
  constructor
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hmem : x ∈ cylinder x n := fun _ _ => rfl
    apply Filter.mem_of_superset ((cylinder_open x n).mem_nhds hmem)
    intro y hy
    change ¬ cylinder y n ⊆ U
    rw [cylinder_eq hy]
    exact hx
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hmem : x ∈ cylinder x n := fun _ _ => rfl
    apply Filter.mem_of_superset ((cylinder_open x n).mem_nhds hmem)
    intro y hy
    change cylinder y n ⊆ U
    rw [cylinder_eq hy]
    exact hx

theorem inside_iff {U : Set (ℕ → ℕ)} (hU : IsOpen U) (x : ℕ → ℕ) :
    x ∈ U ↔ ∃ n, x ∈ inside U n := by
  constructor
  · intro hx
    obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hU x hx
    obtain ⟨M,hM⟩ := I.exists_le
    refine ⟨M+1,?_⟩
    intro y hy
    apply hsub
    apply mem_pi.mpr
    intro i hi
    have hxy := hy i (Nat.lt_succ_of_le (hM i hi))
    rw [hxy]
    exact (hu i hi).2
  · rintro ⟨n,hn⟩
    exact hn (fun _ _ => rfl)

noncomputable def encoding (U : ℕ → ℕ → Set (ℕ → ℕ)) (x : ℕ → ℕ)
    (n : ℕ) : Bool := by
  classical
  exact if x ∈ inside (U (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1)
    (Nat.unpair (Nat.unpair n).2).2 then true else false

theorem encoding_continuous (U : ℕ → ℕ → Set (ℕ → ℕ)) :
    Continuous (encoding U) := by
  apply continuous_pi
  intro n
  apply (continuous_bool_rng true).mpr
  have h : (fun x => encoding U x n) ⁻¹' {true} =
      inside (U (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1)
        (Nat.unpair (Nat.unpair n).2).2 := by
    classical
    ext x
    by_cases hx : x ∈ inside (U (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1)
      (Nat.unpair (Nat.unpair n).2).2 <;> simp [encoding, hx]
  rw [h]
  exact inside_clopen _ _

theorem encoding_pair (U : ℕ → ℕ → Set (ℕ → ℕ)) (x : ℕ → ℕ) (i j k : ℕ) :
    encoding U x (Nat.pair i (Nat.pair j k)) = true ↔ x ∈ inside (U i j) k := by
  classical
  simp [encoding, Nat.unpair_pair]

theorem encoding_good (U : ℕ → ℕ → Set (ℕ → ℕ)) (hU : ∀ i j, IsOpen (U i j))
    (x : ℕ → ℕ) : pathGood (encoding U x) ↔ ∃ i, ∀ j, x ∈ U i j := by
  simp only [pathGood, encoding_pair, ← inside_iff (hU _ _)]

theorem branch_mem_iff (x : ℕ → Bool) (s : Word) :
    s ∈ branches x ↔ ∀ i : Fin s.length, x i = s[i.val] := by
  constructor
  · rintro ⟨n,rfl⟩ i
    simp only [pref, List.getElem_ofFn]
  · intro h
    refine ⟨s.length, List.ext_getElem (pref_length _ _) ?_⟩
    intro i hi hj
    simpa only [pref, List.getElem_ofFn] using h ⟨i,hj⟩

theorem branchClopen (s : Word) : IsClopen {x : ℕ → Bool | s ∈ branches x} := by
  have h : {x : ℕ → Bool | s ∈ branches x} =
      ⋂ i : Fin s.length, {x : ℕ → Bool | x i = s[i.val]} := by
    ext x
    simp only [mem_ofPred_eq, branch_mem_iff, mem_iInter]
  rw [h]
  constructor
  · apply isClosed_iInter
    intro i
    change IsClosed ((fun x : ℕ → Bool => x i.val) ⁻¹' {s[i.val]})
    exact (isClosed_discrete _).preimage (continuous_apply i.val)
  · apply isOpen_iInter_of_finite
    intro i
    change IsOpen ((fun x : ℕ → Bool => x i.val) ⁻¹' {s[i.val]})
    exact (isOpen_discrete _).preimage (continuous_apply i.val)

noncomputable def branchCode (x : ℕ → Bool) (n : ℕ) : Bool := by
  classical
  exact if enum n ∈ branches x then true else false

theorem branchCode_continuous : Continuous branchCode := by
  apply continuous_pi
  intro n
  apply (continuous_bool_rng true).mpr
  have h : (fun x => branchCode x n) ⁻¹' {true} =
      {x | enum n ∈ branches x} := by
    classical
    ext x
    simp [branchCode]
  rw [h]
  exact branchClopen _

theorem nodes_branchCode (x : ℕ → Bool) : nodes (branchCode x) = branches x := by
  classical
  ext s
  simp [nodes, branchCode]

theorem code_complete : IsSigma03Complete (codeSet natIdeal) := by
  refine ⟨code_sigma, ?_⟩
  intro B hB
  obtain ⟨U,hU,hmem⟩ := sigma3_iff.mp hB
  refine ⟨branchCode ∘ encoding U, branchCode_continuous.comp (encoding_continuous U), ?_⟩
  ext x
  change x ∈ B ↔ branchCode (encoding U x) ∈ codeSet natIdeal
  rw [code_iff, nodes_branchCode, good_branch, encoding_good U hU]
  exact hmem x

end OMA.Aux_mo_207997

theorem OMA.solution : type_of% @OMA.S_mo_207997.main := by
  exact ⟨OMA.Aux_mo_207997.natIdeal, OMA.Aux_mo_207997.natIdeal_ideal,
    OMA.Aux_mo_207997.code_complete⟩
