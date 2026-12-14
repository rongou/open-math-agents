import OMAStatements.S_mo_245644

open OMA.S_mo_245644

namespace OMA.P_mo_245644

universe u v
variable {C : Type u} {mem : C → C → Prop} {pair : S mem → S mem → S mem}

abbrev Rep {T : Type v} (code : T → S mem) (P : T → Prop) :=
  ∃ A : C, ∀ t, mem (code t).val A ↔ P t

abbrev Bin (R : S mem → S mem → Prop) :=
  Rep (orderedPair pair |> fun f => fun t : S mem × S mem => f t.1 t.2) (fun t => R t.1 t.2)

abbrev Tri (R : S mem → S mem → S mem → Prop) :=
  Rep (fun t : S mem × S mem × S mem => orderedPair pair (orderedPair pair t.1 t.2.1) t.2.2)
    (fun t => R t.1 t.2.1 t.2.2)

lemma rneg (h : FiniteClassAxioms mem pair) {T : Type v} {c : T → S mem} {P : T → Prop} (a : Rep c P) :
    Rep c (fun t => ¬ P t) := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨B, hb⟩ := h.b3 A
  exact ⟨B, fun t => (hb _).trans (not_congr (ha t))⟩

lemma rand (h : FiniteClassAxioms mem pair) {T : Type v} {c : T → S mem} {P Q : T → Prop}
    (a : Rep c P) (b : Rep c Q) : Rep c (fun t => P t ∧ Q t) := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨B, hb⟩ := b
  obtain ⟨D, hd⟩ := h.b2 A B
  exact ⟨D, fun t => (hd _).trans (and_congr (ha t) (hb t))⟩

lemma rconst (h : FiniteClassAxioms mem pair) {T : Type v} (c : T → S mem) (P : Prop) : Rep c (fun _ => P) := by
  classical
  obtain ⟨s⟩ := h.someSet
  have a : Rep c (fun t => mem (c t).val s.val) := ⟨s.val, fun _ => Iff.rfl⟩
  have b := rand h a (rneg h a)
  by_cases hp : P
  · obtain ⟨D, hd⟩ := rneg h b
    exact ⟨D, fun t => by simp [hd t, hp]⟩
  · obtain ⟨B, hb⟩ := b
    exact ⟨B, fun t => by simp [hb t, hp]⟩

lemma extend (h : FiniteClassAxioms mem pair) {P : S mem → Prop} (a : Rep id P) : Bin (pair := pair) (fun x _ => P x) := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨D, hd⟩ := h.b5 A
  exact ⟨D, fun t => (hd _ _).trans (ha _)⟩

lemma project (h : FiniteClassAxioms mem pair) {P : S mem → S mem → Prop} (a : Bin (pair := pair) P) :
    Rep id (fun x => ∃ y, P x y) := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨D, hd⟩ := h.b4 A
  exact ⟨D, fun x => (hd x).trans (exists_congr fun y => ha (x,y))⟩

lemma triple (h : FiniteClassAxioms mem pair) {R : S mem → S mem → Prop} (a : Bin (pair := pair) R) :
    Tri (pair := pair) (fun x y _ => R x y) := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨D, hd⟩ := h.b5 A
  exact ⟨D, fun t => (hd _ _).trans (ha (t.1,t.2.1))⟩

lemma rotate (h : FiniteClassAxioms mem pair) {R : S mem → S mem → S mem → Prop} (a : Tri (pair := pair) R) :
    Tri (pair := pair) (fun x y z => R y z x) := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨D, hd⟩ := h.b6 A
  exact ⟨D, fun t => (hd _ _ _).trans (ha (t.2.1,t.2.2,t.1))⟩

lemma swaplast (h : FiniteClassAxioms mem pair) {R : S mem → S mem → S mem → Prop} (a : Tri (pair := pair) R) :
    Tri (pair := pair) (fun x y z => R x z y) := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨D, hd⟩ := h.b7 A
  exact ⟨D, fun t => (hd _ _ _).trans (ha (t.1,t.2.2,t.2.1))⟩

lemma untriple (h : FiniteClassAxioms mem pair) {R : S mem → S mem → S mem → Prop} (a : Tri (pair := pair) R) :
    Bin (pair := pair) (fun x y => ∃ z, R x y z) := by
  obtain ⟨A, ha⟩ := a
  obtain ⟨D, hd⟩ := h.b4 A
  exact ⟨D, fun t => (hd _).trans (exists_congr fun z => ha (t.1,t.2,z))⟩

lemma transpose (h : FiniteClassAxioms mem pair) {R : S mem → S mem → Prop} (a : Bin (pair := pair) R) :
    Bin (pair := pair) (fun x y => R y x) := by
  obtain ⟨s⟩ := h.someSet
  obtain ⟨D, hd⟩ := untriple h (swaplast h (rotate h (rotate h (triple h a))))
  exact ⟨D, fun t => (hd t).trans ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨s,hz⟩⟩⟩

lemma membership (h : FiniteClassAxioms mem pair) : Bin (pair := pair) (fun x y => mem x.val y.val) := by
  obtain ⟨A, ha⟩ := h.b1
  exact ⟨A, fun t => ha t.1 t.2⟩

lemma equality (h : FiniteClassAxioms mem pair) : Bin (pair := pair) (fun x y => x = y) := by
  have b := rotate h (triple h (transpose h (membership h)))
  have a' : Tri (pair := pair) (fun x y z => mem z.val x.val) :=
    rotate h (triple h (membership h)) |> rotate h
  have b' : Tri (pair := pair) (fun x y z => mem z.val y.val) := b
  have bad := untriple h (R := fun x y z => mem z.val x.val ∧ ¬ mem z.val y.val) (rand h a' (rneg h b'))
  obtain ⟨F, hf⟩ := rand h (rneg h bad) (rneg h (transpose h bad))
  refine ⟨F, fun t => (hf t).trans ?_⟩
  constructor
  · rintro ⟨a,b⟩
    apply Subtype.ext
    apply h.extensionality
    intro z
    exact ⟨fun hz => Classical.byContradiction fun hn => a ⟨z,hz,hn⟩,
      fun hz => Classical.byContradiction fun hn => b ⟨z,hz,hn⟩⟩
  · intro he
    change t.1 = t.2 at he
    change (¬ ∃ z : S mem, mem z.val t.1.val ∧ ¬ mem z.val t.2.val) ∧ (¬ ∃ z : S mem, mem z.val t.2.val ∧ ¬ mem z.val t.1.val)
    rw [he]
    exact ⟨fun ⟨_,p,q⟩ => q p, fun ⟨_,p,q⟩ => q p⟩

lemma coordBin (h : FiniteClassAxioms mem pair) (R : S mem → S mem → Prop) (a : Bin (pair := pair) R)
    (n : ℕ) (i : Fin (n+1)) :
    Rep (fun t : (Fin (n+1) → S mem) × S mem => orderedPair pair (tuple pair n t.1) t.2)
      (fun t => R (t.1 i) t.2) := by
  induction n with
  | zero =>
    obtain ⟨A, ha⟩ := a
    have hi : i = 0 := by omega
    subst i
    exact ⟨A, fun t => ha (t.1 0,t.2)⟩
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain ⟨D, hd⟩ := rotate h (triple h a)
      exact ⟨D, fun t => hd (tuple pair n (t.1 ∘ Fin.castSucc),t.1 (Fin.last (n+1)),t.2)⟩
    · obtain ⟨B, hb⟩ := ih j
      obtain ⟨D, hd⟩ := h.b5 B
      obtain ⟨E, he⟩ := h.b7 D
      exact ⟨E, fun t => (he _ _ _).trans ((hd _ _).trans (hb (t.1 ∘ Fin.castSucc,t.2)))⟩

lemma coords (h : FiniteClassAxioms mem pair) (R : S mem → S mem → Prop) (a : Bin (pair := pair) R)
    (n : ℕ) (i j : Fin (n+1)) :
    Rep (tuple pair n) (fun x => R (x i) (x j)) := by
  obtain ⟨D, hd⟩ := rand h (coordBin h R a n i) (coordBin h _ (equality h) n j)
  obtain ⟨E, he⟩ := h.b4 D
  refine ⟨E, fun x => (he _).trans ((exists_congr fun y => hd (x,y)).trans ?_)⟩
  refine ⟨?_, fun hr => ⟨x j,hr,rfl⟩⟩
  rintro ⟨y,hr,hy⟩
  change x j = y at hy
  subst y
  exact hr

lemma coordUnary (h : FiniteClassAxioms mem pair) (P : S mem → Prop) (a : Rep id P) (n : ℕ) (i : Fin (n+1)) :
    Rep (tuple pair n) (fun x => P (x i)) := by
  obtain ⟨s⟩ := h.someSet
  obtain ⟨D, hd⟩ := coordBin h _ (extend h (pair := pair) a) n i
  obtain ⟨E, he⟩ := h.b4 D
  exact ⟨E, fun x => (he _).trans ((exists_congr fun y => hd (x,y)).trans
    ⟨fun ⟨_,p⟩ => p, fun p => ⟨s,p⟩⟩)⟩

lemma fixRight (h : FiniteClassAxioms mem pair) (R : S mem → S mem → Prop) (a : Bin (pair := pair) R) (s : S mem) :
    Rep id (fun x => R x s) := by
  have b : Rep id (fun x : S mem => x = s) :=
    ⟨(pair s s).val, fun x => by simpa using h.pairing s s x⟩
  obtain ⟨D, hd⟩ := project h (P := fun x y => R x y ∧ y = s) (rand h a (transpose h (extend h (pair := pair) b)))
  exact ⟨D, fun x => (hd x).trans ⟨fun ⟨y,p,q⟩ => q ▸ p, fun p => ⟨s,p,rfl⟩⟩⟩

end OMA.P_mo_245644

open OMA.P_mo_245644

theorem OMA.solution : type_of% @OMA.S_mo_245644.main := by
  classical
  intro C mem pair h n m p φ
  induction φ with
  | member i j =>
    cases i with
    | inl i =>
      cases j with
      | inl j => exact coords h _ (membership h) _ i j
      | inr j => exact coordUnary h _ ⟨p j, fun _ => Iff.rfl⟩ _ i
    | inr i =>
      cases j with
      | inl j =>
        by_cases hs : IsSet mem (p i)
        · exact coordUnary h _ (fixRight h _ (transpose h (membership h)) ⟨p i,hs⟩) _ j
        · obtain ⟨A,ha⟩ := rconst h (tuple pair _) False
          exact ⟨A, fun x => (ha x).trans ⟨False.elim, fun hm => hs ⟨(x j).val,hm⟩⟩⟩
      | inr j => exact rconst h _ (mem (p i) (p j))
  | equal i j =>
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨A,ha⟩ := coords h _ (equality h) _ i j
        exact ⟨A, fun x => (ha x).trans ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩⟩
      | inr j =>
        by_cases hs : IsSet mem (p j)
        · obtain ⟨A,ha⟩ := coordUnary h _ (fixRight h _ (equality h) ⟨p j,hs⟩) _ i
          exact ⟨A, fun x => (ha x).trans ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩⟩
        · obtain ⟨A,ha⟩ := rconst h (tuple pair _) False
          exact ⟨A, fun x => (ha x).trans ⟨False.elim, fun he => hs (by change (x i).val = p j at he; rw [← he]; exact (x i).property)⟩⟩
    | inr i =>
      cases j with
      | inl j =>
        by_cases hs : IsSet mem (p i)
        · obtain ⟨A,ha⟩ := coordUnary h _ (fixRight h _ (equality h) ⟨p i,hs⟩) _ j
          exact ⟨A, fun x => (ha x).trans ⟨fun he => (congrArg Subtype.val he).symm, fun he => Subtype.ext he.symm⟩⟩
        · obtain ⟨A,ha⟩ := rconst h (tuple pair _) False
          exact ⟨A, fun x => (ha x).trans ⟨False.elim, fun he => hs (by change p i = (x j).val at he; rw [he]; exact (x j).property)⟩⟩
      | inr j => exact rconst h _ (p i = p j)
  | neg φ ih => exact rneg h ih
  | conj φ ψ ih₁ ih₂ => exact rand h ih₁ ih₂
  | existsSet φ ih =>
    obtain ⟨A,ha⟩ := ih
    obtain ⟨D,hd⟩ := h.b4 A
    refine ⟨D, fun x => (hd _).trans (exists_congr fun y => ?_)⟩
    simpa only [tuple, Fin.snoc_last, Fin.snoc_comp_castSucc] using ha (Fin.snoc x y)
