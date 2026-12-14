import OMAStatements.S_mo_445599

namespace OMA.Mo445599Helper

open OMA.S_mo_445599
open OMA.S_mo_445599.Atom

private lemma emb_refl (A : Type) : emb A A :=
  ⟨id, fun _ _ h => h⟩

private lemma emb_trans {A B C : Type} (h1 : emb A B) (h2 : emb B C) : emb A C := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨g ∘ f, fun _ _ h => hf (hg h)⟩

private lemma emb_empty (A : Type) : emb Empty A :=
  ⟨Empty.elim, fun x => x.elim⟩

private lemma emb_sum_congr {A A' B B' : Type} (hA : emb A A') (hB : emb B B') :
    emb (A ⊕ B) (A' ⊕ B') := by
  rcases hA with ⟨f, hf⟩
  rcases hB with ⟨g, hg⟩
  refine ⟨Sum.map f g, ?_⟩
  intro x y hxy
  cases x <;> cases y <;> simp_all
  · exact hf hxy
  · exact hg hxy

private lemma emb_prod_congr {A A' B B' : Type} (hA : emb A A') (hB : emb B B') :
    emb (A × B) (A' × B') := by
  rcases hA with ⟨f, hf⟩
  rcases hB with ⟨g, hg⟩
  refine ⟨Prod.map f g, ?_⟩
  intro ⟨x1, x2⟩ ⟨y1, y2⟩ hxy
  simp only [Prod.map, Prod.mk.injEq] at hxy
  exact Prod.ext (hf hxy.1) (hg hxy.2)

private lemma emb_sum_comm (A B : Type) : emb (A ⊕ B) (B ⊕ A) := by
  refine ⟨Sum.swap, ?_⟩
  intro x y hxy
  cases x <;> cases y <;> simp_all

private lemma emb_sum_assoc_l (A B C : Type) : emb ((A ⊕ B) ⊕ C) (A ⊕ (B ⊕ C)) := by
  refine ⟨fun x => match x with | .inl (.inl a) => .inl a | .inl (.inr b) => .inr (.inl b) | .inr c => .inr (.inr c), ?_⟩
  intro x y hxy
  rcases x with (a | b) | c <;> rcases y with (a' | b') | c' <;> simp_all

private lemma emb_sum_assoc_r (A B C : Type) : emb (A ⊕ (B ⊕ C)) ((A ⊕ B) ⊕ C) := by
  refine ⟨fun x => match x with | .inl a => .inl (.inl a) | .inr (.inl b) => .inl (.inr b) | .inr (.inr c) => .inr c, ?_⟩
  intro x y hxy
  rcases x with a | (b | c) <;> rcases y with a' | (b' | c') <;> simp_all

private lemma emb_sum_empty (A : Type) : emb (A ⊕ Empty) A := by
  refine ⟨fun x => match x with | .inl a => a | .inr e => e.elim, ?_⟩
  intro x y hxy
  rcases x with a | e <;> rcases y with a' | e'
  · simp_all
  · exact e'.elim
  · exact e.elim
  · exact e.elim

private lemma emb_empty_sum (A : Type) : emb (Empty ⊕ A) A :=
  emb_trans (emb_sum_comm Empty A) (emb_sum_empty A)

private lemma emb_sum_inl (A B : Type) : emb A (A ⊕ B) :=
  ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

private lemma emb_sum_inr (A B : Type) : emb B (A ⊕ B) :=
  ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

private lemma emb_prod_sum_distrib (A B C : Type) : emb (A × (B ⊕ C)) ((A × B) ⊕ (A × C)) := by
  refine ⟨fun ⟨a, x⟩ => match x with | .inl b => .inl (a, b) | .inr c => .inr (a, c), ?_⟩
  intro ⟨a1, x1⟩ ⟨a2, x2⟩ hxy
  cases x1 <;> cases x2 <;> simp_all

private lemma emb_sum_prod_distrib (A B C : Type) : emb ((A × B) ⊕ (A × C)) (A × (B ⊕ C)) := by
  refine ⟨fun x => match x with | .inl (a, b) => (a, .inl b) | .inr (a, c) => (a, .inr c), ?_⟩
  intro x y hxy
  rcases x with ⟨a1, b1⟩ | ⟨a1, c1⟩ <;> rcases y with ⟨a2, b2⟩ | ⟨a2, c2⟩ <;> simp_all

private lemma emb_sum_prod_distrib_r (A B C : Type) : emb ((A ⊕ B) × C) ((A × C) ⊕ (B × C)) := by
  refine ⟨fun ⟨x, c⟩ => match x with | .inl a => .inl (a, c) | .inr b => .inr (b, c), ?_⟩
  intro ⟨x1, c1⟩ ⟨x2, c2⟩ hxy
  cases x1 <;> cases x2 <;> simp_all

private lemma emb_prod_sum_distrib_r (A B C : Type) : emb ((A × C) ⊕ (B × C)) ((A ⊕ B) × C) := by
  refine ⟨fun x => match x with | .inl (a, c) => (.inl a, c) | .inr (b, c) => (.inr b, c), ?_⟩
  intro x y hxy
  rcases x with ⟨a1, c1⟩ | ⟨b1, c1⟩ <;> rcases y with ⟨a2, c2⟩ | ⟨b2, c2⟩ <;> simp_all

private lemma emb_prod_empty_r (A : Type) : emb (A × Empty) Empty :=
  ⟨fun ⟨_, e⟩ => e, fun ⟨_, e⟩ => e.elim⟩

private lemma emb_prod_empty_l (A : Type) : emb (Empty × A) Empty :=
  ⟨fun ⟨e, _⟩ => e, fun ⟨e, _⟩ => e.elim⟩

private lemma below_join_left (a b : Atom) : below a (join a b) := by
  cases a <;> cases b <;> rfl

private lemma below_join_right (a b : Atom) : below b (join a b) := by
  cases a <;> cases b <;> rfl

private lemma emb_den_below {A B C : Type} (c : Codes A B C) {a b : Atom} (h : below a b) :
    emb (den A B C a) (den A B C b) := by
  rcases c.rq with ⟨frq, hrq⟩
  cases a <;> cases b <;> simp only [below, join] at h
  all_goals first
    | exact absurd h (by decide)
    | exact emb_refl _
    | exact ⟨fun x => (x, c.r), fun _ _ p => (Prod.mk.inj p).1⟩
    | exact ⟨fun x => (x, frq c.r), fun _ _ p => (Prod.mk.inj p).1⟩
    | exact ⟨frq, hrq⟩
    | exact ⟨fun y => (c.w, y), fun _ _ p => (Prod.mk.inj p).2⟩
    | exact ⟨fun y => (c.w, frq y), fun _ _ p => hrq (Prod.mk.inj p).2⟩
    | exact ⟨fun ⟨x, y⟩ => (x, frq y), fun ⟨x1, y1⟩ ⟨x2, y2⟩ p =>
        Prod.ext (Prod.mk.inj p).1 (hrq (Prod.mk.inj p).2)⟩

private lemma emb_den_dup {A B C : Type} (c : Codes A B C) (a : Atom) :
    emb (den A B C a ⊕ den A B C a) (den A B C a) := by
  cases a
  · exact c.rw
  · exact c.rr
  · exact c.qq
  · exact emb_trans (emb_prod_sum_distrib_r A A B) (emb_prod_congr c.rw (emb_refl B))
  · exact emb_trans (emb_prod_sum_distrib_r A A C) (emb_prod_congr c.rw (emb_refl C))

private lemma emb_den_mul_self {A B C : Type} (c : Codes A B C) (a : Atom) :
    emb (den A B C a × den A B C a) (den A B C a) := by
  cases a
  · exact c.wrPair
  · exact c.rrPair
  · exact c.qqPair
  · refine emb_trans ?_ (emb_prod_congr c.wrPair c.rrPair)
    refine ⟨fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => ((a1, a2), (b1, b2)), ?_⟩
    intro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ ⟨⟨a1', b1'⟩, ⟨a2', b2'⟩⟩ p
    simp only [Prod.mk.injEq] at p
    exact Prod.ext (Prod.ext p.1.1 p.2.1) (Prod.ext p.1.2 p.2.2)
  · refine emb_trans ?_ (emb_prod_congr c.wrPair c.qqPair)
    refine ⟨fun ⟨⟨a1, c1⟩, ⟨a2, c2⟩⟩ => ((a1, a2), (c1, c2)), ?_⟩
    intro ⟨⟨a1, c1⟩, ⟨a2, c2⟩⟩ ⟨⟨a1', c1'⟩, ⟨a2', c2'⟩⟩ p
    simp only [Prod.mk.injEq] at p
    exact Prod.ext (Prod.ext p.1.1 p.2.1) (Prod.ext p.1.2 p.2.2)

private lemma emb_den_mul_join {A B C : Type} (c : Codes A B C) (a b : Atom) :
    emb (den A B C a × den A B C b) (den A B C (join a b)) :=
  emb_trans
    (emb_prod_congr (emb_den_below c (below_join_left a b)) (emb_den_below c (below_join_right a b)))
    (emb_den_mul_self c (join a b))

private lemma emb_join_den_mul {A B C : Type} (c : Codes A B C) (a b : Atom) :
    emb (den A B C (join a b)) (den A B C a × den A B C b) := by
  rcases c.rq with ⟨frq, _⟩
  cases a <;> cases b <;> simp only [den, join]
  all_goals first
    | exact emb_refl _
    | exact ⟨Prod.swap, fun ⟨_, _⟩ ⟨_, _⟩ p => Prod.ext (Prod.mk.inj p).2 (Prod.mk.inj p).1⟩
    | exact ⟨fun x => (x, c.w), fun _ _ p => (Prod.mk.inj p).1⟩
    | exact ⟨fun x => (x, c.r), fun _ _ p => (Prod.mk.inj p).1⟩
    | exact ⟨fun x => (x, frq c.r), fun _ _ p => (Prod.mk.inj p).1⟩
    | exact ⟨fun x => (x, (c.w, c.r)), fun _ _ p => (Prod.mk.inj p).1⟩
    | exact ⟨fun x => (x, (c.w, frq c.r)), fun _ _ p => (Prod.mk.inj p).1⟩
    | exact ⟨fun y => (c.w, y), fun _ _ p => (Prod.mk.inj p).2⟩
    | exact ⟨fun y => (c.r, y), fun _ _ p => (Prod.mk.inj p).2⟩
    | exact ⟨fun y => (frq c.r, y), fun _ _ p => (Prod.mk.inj p).2⟩
    | exact ⟨fun y => ((c.w, c.r), y), fun _ _ p => (Prod.mk.inj p).2⟩
    | exact ⟨fun y => ((c.w, frq c.r), y), fun _ _ p => (Prod.mk.inj p).2⟩
    | exact ⟨fun ⟨x, y⟩ => ((x, c.r), y), fun ⟨_, _⟩ ⟨_, _⟩ p =>
        Prod.ext (Prod.mk.inj (Prod.mk.inj p).1).1 (Prod.mk.inj p).2⟩
    | exact ⟨fun ⟨x, y⟩ => (y, (x, c.r)), fun ⟨_, _⟩ ⟨_, _⟩ p =>
        Prod.ext (Prod.mk.inj (Prod.mk.inj p).2).1 (Prod.mk.inj p).1⟩

private lemma emb_bag_append (A B C : Type) (as bs : List Atom) :
    emb (bag A B C (as ++ bs)) (bag A B C as ⊕ bag A B C bs) := by
  induction as with
  | nil => exact emb_sum_inr Empty (bag A B C bs)
  | cons a as ih =>
    exact emb_trans (emb_sum_congr (emb_refl _) ih) (emb_sum_assoc_r _ _ _)

private lemma emb_append_bag (A B C : Type) (as bs : List Atom) :
    emb (bag A B C as ⊕ bag A B C bs) (bag A B C (as ++ bs)) := by
  induction as with
  | nil => exact emb_empty_sum (bag A B C bs)
  | cons a as ih =>
    exact emb_trans (emb_sum_assoc_l _ _ _) (emb_sum_congr (emb_refl _) ih)

private lemma emb_bag_mem {A B C : Type} {a : Atom} {as : List Atom} (h : a ∈ as) :
    emb (den A B C a) (bag A B C as) := by
  induction as with
  | nil => cases h
  | cons a' as ih =>
    cases h with
    | head _ => exact emb_sum_inl _ _
    | tail _ h' => exact emb_trans (ih h') (emb_sum_inr _ _)

private lemma emb_bag_add_mem {A B C : Type} (c : Codes A B C) {a : Atom} {as : List Atom} (h : a ∈ as) :
    emb (den A B C a ⊕ bag A B C as) (bag A B C as) := by
  induction as with
  | nil => cases h
  | cons a' as ih =>
    cases h with
    | head _ =>
      exact emb_trans (emb_sum_assoc_r _ _ _) (emb_sum_congr (emb_den_dup c a) (emb_refl _))
    | tail _ h' =>
      refine emb_trans (emb_sum_assoc_r _ _ _) ?_
      refine emb_trans (emb_sum_congr (emb_sum_comm _ _) (emb_refl _)) ?_
      refine emb_trans (emb_sum_assoc_l _ _ _) ?_
      exact emb_sum_congr (emb_refl _) (ih h')

private lemma emb_bag_covered {A B C : Type} (c : Codes A B C) {as bs : List Atom} (h : covered as bs) :
    emb (bag A B C as) (bag A B C bs) := by
  induction as with
  | nil => exact emb_empty _
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    rcases ha with ⟨b, hb, hab⟩
    have has : covered as bs := fun x hx => h x (List.mem_cons_of_mem a hx)
    refine emb_trans (emb_sum_congr (emb_den_below c hab) (ih has)) ?_
    exact emb_bag_add_mem c hb

private lemma emb_bag_map_join {A B C : Type} (c : Codes A B C) (a : Atom) (bs : List Atom) :
    emb (den A B C a × bag A B C bs) (bag A B C (bs.map (join a))) := by
  induction bs with
  | nil => exact emb_prod_empty_r _
  | cons b bs ih =>
    refine emb_trans (emb_prod_sum_distrib _ _ _) ?_
    exact emb_sum_congr (emb_den_mul_join c a b) ih

private lemma emb_map_join_bag {A B C : Type} (c : Codes A B C) (a : Atom) (bs : List Atom) :
    emb (bag A B C (bs.map (join a))) (den A B C a × bag A B C bs) := by
  induction bs with
  | nil => exact emb_empty _
  | cons b bs ih =>
    refine emb_trans ?_ (emb_sum_prod_distrib _ _ _)
    exact emb_sum_congr (emb_join_den_mul c a b) ih

private lemma emb_bag_flatMap_join {A B C : Type} (c : Codes A B C) (as bs : List Atom) :
    emb (bag A B C as × bag A B C bs) (bag A B C (as.flatMap fun a => bs.map (join a))) := by
  induction as with
  | nil => exact emb_prod_empty_l _
  | cons a as ih =>
    refine emb_trans (emb_sum_prod_distrib_r _ _ _) ?_
    refine emb_trans (emb_sum_congr (emb_bag_map_join c a bs) ih) ?_
    exact emb_append_bag A B C (bs.map (join a)) (as.flatMap fun a => bs.map (join a))

private lemma emb_flatMap_join_bag {A B C : Type} (c : Codes A B C) (as bs : List Atom) :
    emb (bag A B C (as.flatMap fun a => bs.map (join a))) (bag A B C as × bag A B C bs) := by
  induction as with
  | nil => exact emb_empty _
  | cons a as ih =>
    refine emb_trans (emb_bag_append A B C (bs.map (join a)) (as.flatMap fun a => bs.map (join a))) ?_
    refine emb_trans (emb_sum_congr (emb_map_join_bag c a bs) ih) ?_
    exact emb_prod_sum_distrib_r _ _ _

private lemma emb_value_bag {A B C : Type} (c : Codes A B C) (x : Expr) :
    emb (value A B C x) (bag A B C (expansion x)) := by
  induction x with
  | ordinal => exact emb_sum_inl _ _
  | real => exact emb_sum_inl _ _
  | classes => exact emb_sum_inl _ _
  | zero => exact emb_refl _
  | add x y ihx ihy =>
    exact emb_trans (emb_sum_congr ihx ihy) (emb_append_bag A B C (expansion x) (expansion y))
  | mul x y ihx ihy =>
    exact emb_trans (emb_prod_congr ihx ihy) (emb_bag_flatMap_join c (expansion x) (expansion y))

private lemma emb_bag_value {A B C : Type} (c : Codes A B C) (x : Expr) :
    emb (bag A B C (expansion x)) (value A B C x) := by
  induction x with
  | ordinal => exact emb_sum_empty _
  | real => exact emb_sum_empty _
  | classes => exact emb_sum_empty _
  | zero => exact emb_refl _
  | add x y ihx ihy =>
    exact emb_trans (emb_bag_append A B C (expansion x) (expansion y)) (emb_sum_congr ihx ihy)
  | mul x y ihx ihy =>
    exact emb_trans (emb_flatMap_join_bag c (expansion x) (expansion y)) (emb_prod_congr ihx ihy)

private lemma not_forall_mem_of_lem (lem : ∀ p : Prop, p ∨ ¬p) {α : Type} {l : List α} {P : α → Prop}
    (h : ¬ ∀ x ∈ l, P x) : ∃ x ∈ l, ¬ P x := by
  rcases lem (∃ x ∈ l, ¬ P x) with h1 | h1
  · exact h1
  · exfalso
    apply h
    intro x hx
    rcases lem (P x) with hx1 | hx1
    · exact hx1
    · exact absurd ⟨x, hx, hx1⟩ h1

private lemma not_emb_W_Q {W R Q : Type} (d : Data W R Q) : ¬ emb W Q := by
  rintro ⟨f, hf⟩
  have h1 : onSet f (fun _ => True) := fun _ _ _ _ p => hf p
  rcases d.bounded f (fun _ => True) h1 with ⟨b, hb⟩
  exact d.irr b (hb b trivial)

private lemma not_emb_R_W {W R Q : Type} (d : Data W R Q) : ¬ emb R W := by
  rintro ⟨f, hf⟩
  have h1 : onSet f (fun _ => True) := fun _ _ _ _ p => hf p
  exact d.reals.proper (d.reals.thin f (fun _ => True) h1)

private lemma not_emb_Q_WR {W R Q : Type} (lem : ∀ p : Prop, p ∨ ¬p) (d : Data W R Q) :
    ¬ emb Q (W × R) := by
  rintro ⟨f, hf⟩
  rcases d.collapse (fun x => (f x).2) with ⟨r0, hr0⟩
  have h1 : onSet (fun x => (f x).1) (fun x => (f x).2 = r0) := by
    intro x y hx hy p
    exact hf (Prod.ext p (hx.trans hy.symm))
  have hr0' := d.quotient.thin (fun x => (f x).1) (fun x => (f x).2 = r0) h1
  have hu := d.quotient.union _ _ hr0 hr0'
  apply d.quotient.proper
  refine d.quotient.down _ _ hu ?_
  intro x _
  exact (lem ((f x).2 = r0)).symm

private lemma not_emb_WR_WQ {W R Q : Type} (d : Data W R Q) : ¬ emb (W × R) (W ⊕ Q) := by
  rintro ⟨f, hf⟩
  rcases d.rq with ⟨frq, _⟩
  let q0 : Q := frq d.r
  let g : R → W → Q := fun x u => match f (u, x) with
    | .inl _ => q0
    | .inr q' => q'
  have hbd : ∀ x : R, ∃ b : W, ∀ u : W, (∃ q', f (u, x) = .inr q') → d.lt u b := by
    intro x
    refine d.bounded (g x) (fun u => ∃ q', f (u, x) = .inr q') ?_
    intro u v ⟨q1, hq1⟩ ⟨q2, hq2⟩ huv
    have hg1 : g x u = q1 := by simp [g, hq1]
    have hg2 : g x v = q2 := by simp [g, hq2]
    have hq12 : q1 = q2 := hg1.symm.trans (huv.trans hg2)
    have hfv : f (u, x) = f (v, x) := by rw [hq1, hq2, hq12]
    exact (Prod.mk.inj (hf hfv)).1
  rcases d.reals.cover (fun x b => ∀ u : W, (∃ q', f (u, x) = .inr q') → d.lt u b) hbd with ⟨b0, hb0⟩
  let T : R → Prop := fun x => ∀ u : W, (∃ q', f (u, x) = .inr q') → d.lt u b0
  let h : R → W := fun x => match f (b0, x) with
    | .inl w' => w'
    | .inr _ => d.w
  have hon : onSet h T := by
    intro x y hx hy hxy
    have hnx : ∀ q', f (b0, x) ≠ .inr q' := fun q' hq => d.irr b0 (hx b0 ⟨q', hq⟩)
    have hny : ∀ q', f (b0, y) ≠ .inr q' := fun q' hq => d.irr b0 (hy b0 ⟨q', hq⟩)
    cases hfx : f (b0, x) with
    | inr q' => exact absurd hfx (hnx q')
    | inl wx =>
      cases hfy : f (b0, y) with
      | inr q' => exact absurd hfy (hny q')
      | inl wy =>
        have hhx : h x = wx := by simp [h, hfx]
        have hhy : h y = wy := by simp [h, hfy]
        have hwx : wx = wy := hhx.symm.trans (hxy.trans hhy)
        have hfv : f (b0, x) = f (b0, y) := by rw [hfx, hfy, hwx]
        exact (Prod.mk.inj (hf hfv)).2
  exact hb0 (d.reals.thin h T hon)

private lemma not_emb_WQ_WRQ {W R Q : Type} (lem : ∀ p : Prop, p ∨ ¬p) (d : Data W R Q) :
    ¬ emb (W × Q) ((W × R) ⊕ Q) := by
  rintro ⟨f, hf⟩
  rcases d.rq with ⟨frq, _⟩
  let q0 : Q := frq d.r
  let g : Q → W → Q := fun x u => match f (u, x) with
    | .inl _ => q0
    | .inr q' => q'
  have hbd : ∀ x : Q, ∃ b : W, ∀ u : W, (∃ q', f (u, x) = .inr q') → d.lt u b := by
    intro x
    refine d.bounded (g x) (fun u => ∃ q', f (u, x) = .inr q') ?_
    intro u v ⟨q1, hq1⟩ ⟨q2, hq2⟩ huv
    have hg1 : g x u = q1 := by simp [g, hq1]
    have hg2 : g x v = q2 := by simp [g, hq2]
    have hq12 : q1 = q2 := hg1.symm.trans (huv.trans hg2)
    have hfv : f (u, x) = f (v, x) := by rw [hq1, hq2, hq12]
    exact (Prod.mk.inj (hf hfv)).1
  rcases d.quotient.cover (fun x b => ∀ u : W, (∃ q', f (u, x) = .inr q') → d.lt u b) hbd with ⟨b0, hb0⟩
  let T : Q → Prop := fun x => ∀ u : W, (∃ q', f (u, x) = .inr q') → d.lt u b0
  let h : Q → W × R := fun x => match f (b0, x) with
    | .inl p => p
    | .inr _ => (d.w, d.r)
  have hon : onSet h T := by
    intro x y hx hy hxy
    have hnx : ∀ q', f (b0, x) ≠ .inr q' := fun q' hq => d.irr b0 (hx b0 ⟨q', hq⟩)
    have hny : ∀ q', f (b0, y) ≠ .inr q' := fun q' hq => d.irr b0 (hy b0 ⟨q', hq⟩)
    cases hfx : f (b0, x) with
    | inr q' => exact absurd hfx (hnx q')
    | inl px =>
      cases hfy : f (b0, y) with
      | inr q' => exact absurd hfy (hny q')
      | inl py =>
        have hhx : h x = px := by simp [h, hfx]
        have hhy : h y = py := by simp [h, hfy]
        have hpx : px = py := hhx.symm.trans (hxy.trans hhy)
        have hfv : f (b0, x) = f (b0, y) := by rw [hfx, hfy, hpx]
        exact (Prod.mk.inj (hf hfv)).2
  rcases d.collapse (fun x => (h x).2) with ⟨r0, hr0⟩
  let T2 : Q → Prop := fun x => T x ∧ (h x).2 = r0
  have hon2 : onSet (fun x => (h x).1) T2 := by
    intro x y hx hy hxy
    exact hon x y hx.1 hy.1 (Prod.ext hxy (hx.2.trans hy.2.symm))
  have hT2 := d.quotient.thin (fun x => (h x).1) T2 hon2
  have hu := d.quotient.union _ _ hr0 hT2
  apply hb0
  refine d.quotient.down _ _ hu ?_
  intro x hx
  rcases lem ((h x).2 = r0) with hxr | hxr
  · exact Or.inr ⟨hx, hxr⟩
  · exact Or.inl hxr

private lemma bag_two_to_sum {A B C : Type} (a b : Atom) :
    emb (bag A B C [a, b]) (den A B C a ⊕ den A B C b) :=
  emb_sum_congr (emb_refl _) (emb_sum_empty _)

private lemma bag_one_to_den {A B C : Type} (a : Atom) :
    emb (bag A B C [a]) (den A B C a) :=
  emb_sum_empty _

private lemma emb_implies_covered {W R Q : Type} (lem : ∀ p : Prop, p ∨ ¬p) (d : Data W R Q)
    (x y : Expr) (h : emb (value W R Q x) (value W R Q y)) :
    covered (expansion x) (expansion y) := by
  rcases lem (covered (expansion x) (expansion y)) with hc | hnc
  · exact hc
  · exfalso
    have he1 : ∃ a ∈ expansion x, ¬ ∃ b ∈ expansion y, below a b :=
      not_forall_mem_of_lem lem hnc
    rcases he1 with ⟨a, ha, hnb⟩
    have hnb' : ∀ b ∈ expansion y, ¬ below a b := fun b hb hab => hnb ⟨b, hb, hab⟩
    have hemb : emb (den W R Q a) (bag W R Q (expansion y)) :=
      emb_trans (emb_bag_mem ha)
        (emb_trans (emb_bag_value d.toCodes x)
          (emb_trans h (emb_value_bag d.toCodes y)))
    cases a with
    | w =>
      have hcov : covered (expansion y) [q] := by
        intro b hb
        refine ⟨q, List.mem_cons_self, ?_⟩
        have := hnb' b hb
        cases b <;> simp_all [below, join]
      exact not_emb_W_Q d (emb_trans hemb (emb_trans (emb_bag_covered d.toCodes hcov) (bag_one_to_den q)))
    | r =>
      have hcov : covered (expansion y) [w] := by
        intro b hb
        refine ⟨w, List.mem_cons_self, ?_⟩
        have := hnb' b hb
        cases b <;> simp_all [below, join]
      exact not_emb_R_W d (emb_trans hemb (emb_trans (emb_bag_covered d.toCodes hcov) (bag_one_to_den w)))
    | q =>
      have hcov : covered (expansion y) [wr] := by
        intro b hb
        refine ⟨wr, List.mem_cons_self, ?_⟩
        have := hnb' b hb
        cases b <;> simp_all [below, join]
      exact not_emb_Q_WR lem d (emb_trans hemb (emb_trans (emb_bag_covered d.toCodes hcov) (bag_one_to_den wr)))
    | wr =>
      have hcov : covered (expansion y) [w, q] := by
        intro b hb
        have := hnb' b hb
        cases b
        · exact ⟨w, List.mem_cons_self, rfl⟩
        · exact ⟨q, List.mem_cons_of_mem w List.mem_cons_self, rfl⟩
        · exact ⟨q, List.mem_cons_of_mem w List.mem_cons_self, rfl⟩
        · simp [below, join] at this
        · simp [below, join] at this
      exact not_emb_WR_WQ d (emb_trans hemb (emb_trans (emb_bag_covered d.toCodes hcov) (bag_two_to_sum w q)))
    | wq =>
      have hcov : covered (expansion y) [wr, q] := by
        intro b hb
        have := hnb' b hb
        cases b
        · exact ⟨wr, List.mem_cons_self, rfl⟩
        · exact ⟨wr, List.mem_cons_self, rfl⟩
        · exact ⟨q, List.mem_cons_of_mem wr List.mem_cons_self, rfl⟩
        · exact ⟨wr, List.mem_cons_self, rfl⟩
        · simp [below, join] at this
      exact not_emb_WQ_WRQ lem d (emb_trans hemb (emb_trans (emb_bag_covered d.toCodes hcov) (bag_two_to_sum wr q)))

private lemma covered_implies_all {x y : Expr} (h : covered (expansion x) (expansion y)) :
    ∀ A B C : Type, Codes A B C → emb (value A B C x) (value A B C y) := by
  intro A B C c
  exact emb_trans (emb_value_bag c x) (emb_trans (emb_bag_covered c h) (emb_bag_value c y))

lemma main_proof : type_of% @OMA.S_mo_445599.main := by
  intro lem W R Q d x y
  constructor
  · exact ⟨emb_implies_covered lem d x y, fun hc => covered_implies_all hc W R Q d.toCodes⟩
  · refine ⟨fun h A B C c => covered_implies_all (emb_implies_covered lem d x y h) A B C c, ?_⟩
    intro hall
    exact hall W R Q d.toCodes

end OMA.Mo445599Helper

theorem OMA.solution : type_of% @OMA.S_mo_445599.main := OMA.Mo445599Helper.main_proof
