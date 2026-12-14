import OMAStatements.S_oeis_a256330

/- Crux. For every n > 0 and every matching p on Fin (2*n),
there is exactly one tuple of a positive k ≤ n, a connected matching q
on Fin (2*k), sizes t : Fin (2*k) → Fin (n+1) summing to n-k, and
matchings r i on Fin (2*t i), with strictly increasing embeddings f of q
and g i of r i that cover Fin (2*n), intertwine their partners with p,
and place each g i strictly after f i and before every f j with i < j.
The image of f is the least set containing 0 closed under partners and
crossings. No chord outside it can enclose an endpoint in that set.
In the definitions below, the quantifiers are
  ∀ n : ℕ, 0 < n → ∀ p : M n, ∃! D : Pack n, Fits p D,
  ∀ n : ℕ, ∀ D : Pack n, ∃! p : M n, Fits p D.
Connectedness already forces the core to be nonempty. -/

open OMA.S_oeis_a256330
namespace Chords
noncomputable section

abbrev M (n : ℕ) := {p : Equiv.Perm (Ends n) // IsMatching p}
abbrev C (n : ℕ) := {p : Equiv.Perm (Ends n) // IsMatching p ∧ (crossingGraph p).Connected}
variable {n k : ℕ}

def Closed (p : Equiv.Perm (Ends n)) (S : Ends n → Prop) : Prop :=
  (∀ x, S x → S (p x)) ∧ (∀ x y, S x → Cross p x y → S y)

def Root (p : Equiv.Perm (Ends n)) (a x : Ends n) : Prop :=
  ∀ S, Closed p S → S a → S x

theorem rootClosed (p : Equiv.Perm (Ends n)) (a : Ends n) :
    Closed p (Root p a) :=
  ⟨fun x h S c b => c.1 x (h S c b), fun x y h e S c b => c.2 x y (h S c b) e⟩

theorem rootSelf (p : Equiv.Perm (Ends n)) (a : Ends n) : Root p a a :=
  fun _ _ h => h

-- Removing the interior of an outside chord preserves closure of the root.
theorem noInside {p : Equiv.Perm (Ends n)} (hp : IsMatching p)
    {z a : Ends n} (hz : ∀ x, z ≤ x) (ha : ¬Root p z a) :
    ∀ x, Root p z x → ¬(a < x ∧ x < p a) := by
  have R := rootClosed p z
  have step : ∀ x, Root p z x → ¬(a < x ∧ x < p a) → ¬(a < p x ∧ p x < p a) := by
    intro x hx ho hi
    have ne : x ≠ a := fun e => ha (e ▸ hx)
    have ne' : x ≠ p a := fun e => ha (by simpa only [e, (hp.1 a).1] using R.1 x hx)
    rcases lt_or_gt_of_ne ne with h|h
    · exact ha (R.2 x a hx (.inl ⟨h,hi.1,hi.2⟩))
    · have h' : p a < x := lt_of_le_of_ne (le_of_not_gt (fun t => ho ⟨h,t⟩)) ne'.symm
      exact ha (R.2 (p x) a (R.1 x hx) (.inr ⟨hi.1,hi.2,by rwa [(hp.1 x).1]⟩))
  intro x hx
  refine (hx (fun y => Root p z y ∧ ¬(a < y ∧ y < p a)) ?_
      ⟨rootSelf p z, fun h => (hz a).not_gt h.1⟩).2
  constructor
  · exact fun y h => ⟨R.1 y h.1, step y h.1 h.2⟩
  · rintro y w ⟨hy,ho⟩ h
    have hw := R.2 y w hy h
    refine ⟨hw, fun hi => ?_⟩
    have hw' : a < p w ∧ p w < p a := by
      by_contra hn
      have hh := step (p w) (R.1 w hw) hn
      rw [(hp.1 w).1] at hh
      exact hh hi
    have ho' := step y hy ho
    rcases h with h|h
    · exact ho' ⟨hi.1.trans h.2.1, h.2.2.trans hw'.2⟩
    · exact ho ⟨hi.1.trans h.1, h.2.1.trans hw'.2⟩

theorem cross_map {p : Equiv.Perm (Ends n)} {q : Equiv.Perm (Ends k)}
    {f : Ends k → Ends n} (hf : StrictMono f) (e : ∀ i, p (f i) = f (q i))
    (i j : Ends k) : Cross p (f i) (f j) ↔ Cross q i j := by
  simp only [Cross, e, hf.lt_iff_lt]

-- Connectivity propagates any closed predicate along a path of left endpoints.
theorem spread {q : Equiv.Perm (Ends k)} (hq : IsMatching q)
    (hc : (crossingGraph q).Connected) {S : Ends k → Prop}
    (hs : Closed q S) (a : Ends k) (ha : S a) (b : Ends k) : S b := by
  have get : ∀ x : Ends k, ∃ y : {i // i < q i}, (S x ↔ S y.val) := by
    intro x
    rcases lt_or_gt_of_ne (hq.1 x).2 with h|h
    · exact ⟨⟨q x, by rwa [(hq.1 x).1]⟩,hs.1 x,fun hh => by
        simpa only [(hq.1 x).1] using hs.1 (q x) hh⟩
    · exact ⟨⟨x,h⟩, Iff.rfl⟩
  obtain ⟨u,hu⟩ := get a
  obtain ⟨v,hv⟩ := get b
  have path := (SimpleGraph.reachable_iff_reflTransGen u v).mp (hc.preconnected u v)
  apply hv.mpr
  clear hv
  induction path with
  | refl => exact hu.mp ha
  | tail _ he ih => exact hs.2 _ _ ih he

theorem connected_of_root {q : Equiv.Perm (Ends k)} (hq : IsMatching q)
    (z : Ends k) (hz : z < q z) (h : ∀ x, Root q z x) : (crossingGraph q).Connected := by
  let v : {i // i < q i} := ⟨z,hz⟩
  let R := (crossingGraph q).Reachable v
  let S := fun x => ∃ u : {i // i < q i}, R u ∧ (x = u.val ∨ x = q u.val)
  have cl : Closed q S := by
    constructor
    · rintro x ⟨u,hu,rfl|rfl⟩
      · exact ⟨u,hu,Or.inr rfl⟩
      · exact ⟨u,hu,Or.inl (hq.1 _).1⟩
    · rintro x y ⟨u,hu,hx⟩ he
      have hx' : x < q x := he.elim (fun a => a.1.trans a.2.1) (fun a => a.2.1.trans a.2.2)
      have hy : y < q y := he.elim (fun a => a.2.1.trans a.2.2) (fun a => a.1.trans a.2.1)
      rcases hx with rfl|rfl
      · exact ⟨⟨y,hy⟩, SimpleGraph.Reachable.trans hu
          (SimpleGraph.Adj.reachable (G := crossingGraph q) (v := ⟨y,hy⟩) he), Or.inl rfl⟩
      · rw [(hq.1 _).1] at hx'
        exact (lt_asymm u.property hx').elim
  have all : ∀ u, R u := by
    intro u
    obtain ⟨w,hw,he⟩ := h u.val S cl ⟨v,SimpleGraph.Reachable.refl _,Or.inl rfl⟩
    rcases he with e|e
    · exact (Subtype.ext e : u = w).symm ▸ hw
    · have hh := u.property
      rw [e,(hq.1 _).1] at hh
      exact (lt_asymm w.property hh).elim
  letI : Nonempty {i // i < q i} := ⟨v⟩
  exact ⟨fun u w => (all u).symm.trans (all w)⟩

-- The partner map pairs the left endpoints with the right ones.
-- This gives even cardinality before we enumerate in order.
theorem restrictM {p : Equiv.Perm (Ends n)} (hp : IsMatching p)
    (S : Ends n → Prop) (hs : ∀ x, S x → S (p x)) :
    ∃ (m : Fin (n+1)) (q : M m.val) (f : Ends m.val → Ends n),
      StrictMono f ∧ (∀ x, S x ↔ ∃ i, f i = x) ∧ ∀ i, p (f i) = f (q.val i) := by
  classical
  let L := fun x : Subtype S => x.val < p x.val
  let u : Subtype S → Subtype S := fun x => ⟨p x.val,hs _ x.property⟩
  have hu : ∀ x, u (u x) = x := fun x => Subtype.ext (hp.1 _).1
  have hL : ∀ x, L (u x) ↔ ¬ L x := by
    intro x
    change p x.val < p (p x.val) ↔ ¬ x.val < p x.val
    rw [(hp.1 _).1,not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (hp.1 _).2)
  let e : Subtype L ≃ {x // ¬L x} :=
    { toFun := fun x => ⟨u x.val, fun h => (hL _).mp h x.property⟩
      invFun := fun x => ⟨u x.val,(hL _).mpr x.property⟩
      left_inv := fun x => Subtype.ext (hu _)
      right_inv := fun x => Subtype.ext (hu _) }
  have card : Fintype.card (Subtype S) = 2 * Fintype.card (Subtype L) := by
    have a := Fintype.card_congr (Equiv.sumCompl L)
    rw [Fintype.card_sum, ← Fintype.card_congr e] at a
    exact a.symm.trans (two_mul (Fintype.card (Subtype L))).symm
  have bound := Fintype.card_subtype_le S
  rw [show Fintype.card (Ends n) = 2*n from Fintype.card_fin _,card] at bound
  let m : Fin (n+1) := ⟨Fintype.card (Subtype L),Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left bound (by omega))⟩
  let d : Ends m.val ≃o Subtype S := Fintype.orderIsoFinOfCardEq _ card
  let f : Ends m.val → Ends n := fun i => (d i).val
  have hf : StrictMono f := fun _ _ h => d.strictMono h
  let b : Ends m.val → Ends m.val := fun i => d.symm (u (d i))
  have hb : ∀ i, p (f i) = f (b i) := by
    intro i
    dsimp [f,b]
    rw [d.apply_symm_apply]
  have inv : Function.Involutive b := by
    intro i
    apply hf.injective
    rw [← hb, ← hb, (hp.1 _).1]
  let q := Function.Involutive.toPerm b inv
  have hit : ∀ i, p (f i) = f (q i) := hb
  refine ⟨m,⟨q,?proof⟩,f,hf,?_,hit⟩
  case proof =>
    obtain ⟨c,hc⟩ := hp.2
    refine ⟨fun i => ⟨inv i,fun h => (hp.1 (f i)).2 ((hit i).trans (congrArg f h))⟩,
      c ∘ f,fun i j h => hc _ _ ((cross_map hf hit i j).mpr h)⟩
  · intro x
    constructor
    · intro hx
      exact ⟨d.symm ⟨x,hx⟩,congrArg Subtype.val (d.apply_symm_apply ⟨x,hx⟩)⟩
    · rintro ⟨i,rfl⟩
      exact (d i).property

theorem range_card {l : ℕ} {f : Fin l → Ends n} (hf : StrictMono f) :
    (Finset.univ.image f).card = l := by
  rw [Finset.card_image_of_injective _ hf.injective,Finset.card_univ,Fintype.card_fin]

theorem same_size {l : ℕ} {f : Ends k → Ends n} {g : Ends l → Ends n}
    (hf : StrictMono f) (hg : StrictMono g) (h : ∀ x, (∃ i, f i = x) ↔ ∃ i, g i = x) :
    k = l := by
  have he : Finset.univ.image f = Finset.univ.image g := by
    ext x
    simpa only [Finset.mem_image,Finset.mem_univ,true_and] using h x
  have hh := range_card hf
  rw [he,range_card hg] at hh
  omega

theorem same_map {l : ℕ} {f g : Fin l → Ends n}
    (hf : StrictMono f) (hg : StrictMono g) (h : ∀ x, (∃ i, f i = x) ↔ ∃ i, g i = x) :
    f = g := by
  apply (Finset.orderEmbOfFin_unique (range_card hf)
    (fun x => Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩) hf).trans
  symm
  apply Finset.orderEmbOfFin_unique _ _ hg
  intro x
  obtain ⟨i,e⟩ := (h (g x)).mpr ⟨x,rfl⟩
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩

variable {t : Ends k → Fin (n+1)}

-- A block contains its core endpoint first, followed by its gap.
-- The bottom element allows an empty gap without a special case.
abbrev Blocks (t : Ends k → Fin (n+1)) := Σₗ i, WithBot (Ends (t i).val)

def key (t : Ends k → Fin (n+1)) (i : Ends k) : Blocks t := toLex ⟨i,⊥⟩
def slot (t : Ends k → Fin (n+1)) (i : Ends k) (x : Ends (t i).val) :
    Blocks t := toLex ⟨i,↑x⟩

def link (f : Ends k → Ends n) (g : ∀ i, Ends (t i).val → Ends n) (v : Blocks t) :
    Ends n := Option.elim (ofLex v).2 (f (ofLex v).1) (g (ofLex v).1)

theorem blocks_all {P : Blocks t → Prop} (h : ∀ i, P (key t i))
    (h' : ∀ i x, P (slot t i x)) (v : Blocks t) : P v := by
  obtain ⟨i,a⟩ := v
  cases a with
  | bot => exact h i
  | coe x => exact h' i x

structure Layout (f : Ends k → Ends n) (g : ∀ i, Ends (t i).val → Ends n) : Prop where
  fm : StrictMono f
  gm : ∀ i, StrictMono (g i)
  before : ∀ i x, f i < g i x
  after : ∀ i j x, i < j → g i x < f j
  cover : ∀ y, (∃ i, f i = y) ∨ ∃ i x, g i x = y

variable {f : Ends k → Ends n} {g : ∀ i, Ends (t i).val → Ends n}

theorem Layout.strict (L : Layout f g) : StrictMono (link f g) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases h with
  | left _ _ h =>
    cases a with
    | bot =>
      cases b with
      | bot => exact L.fm h
      | coe y => exact (L.fm h).trans (L.before _ y)
    | coe x =>
      cases b with
      | bot => exact L.after _ _ x h
      | coe y => exact (L.after _ _ x h).trans (L.before _ y)
  | right _ b h =>
    cases a with
    | bot =>
      cases b with
      | bot => exact (lt_irrefl _ h).elim
      | coe y => exact L.before _ y
    | coe x =>
      cases b with
      | bot => exact (not_lt_of_ge bot_le h).elim
      | coe y => exact L.gm _ (WithBot.coe_lt_coe.mp h)

theorem Layout.bij (L : Layout f g) : Function.Bijective (link f g) := by
  refine ⟨L.strict.injective,fun y => ?_⟩
  rcases L.cover y with ⟨i,rfl⟩|⟨i,x,rfl⟩
  · exact ⟨key t i,rfl⟩
  · exact ⟨slot t i x,rfl⟩

theorem card_blocks (t : Ends k → Fin (n+1)) :
    Fintype.card (Blocks t) = 2 * (∑ i, (t i).val) + 2*k := by
  rw [Fintype.card_lex, Fintype.card_sigma]
  have h : ∀ i, Fintype.card (WithBot (Ends (t i).val)) = 2 * (t i).val + 1 := by
    intro i
    change Fintype.card (Option (Ends (t i).val)) = _
    rw [Fintype.card_option,Fintype.card_fin]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem layout_exists (ht : (∑ i, (t i).val) = n - k) (hk : k ≤ n) :
    ∃ f : Ends k → Ends n, ∃ g : ∀ i, Ends (t i).val → Ends n, Layout f g := by
  have card : Fintype.card (Blocks t) = 2*n := by rw [card_blocks,ht]; omega
  let d := (Fintype.orderIsoFinOfCardEq _ card).symm
  refine ⟨fun i => d (key t i),fun i x => d (slot t i x), ?_⟩
  constructor
  · exact fun i j hij => d.strictMono (Sigma.Lex.left _ _ hij)
  · exact fun i x y h => d.strictMono (Sigma.Lex.right _ _ (WithBot.coe_lt_coe.mpr h))
  · exact fun i x => d.strictMono (Sigma.Lex.right _ _ (WithBot.bot_lt_coe x))
  · exact fun i j x h => d.strictMono (Sigma.Lex.left _ _ h)
  · intro y
    obtain ⟨v,rfl⟩ := d.surjective y
    exact blocks_all (P := fun w => (∃ i, d (key t i) = d w) ∨
      ∃ i x, d (slot t i x) = d w) (fun i => .inl ⟨i,rfl⟩)
      (fun i x => .inr ⟨i,x,rfl⟩) v

theorem Layout.unique {f' : Ends k → Ends n} {g' : ∀ i, Ends (t i).val → Ends n}
    (L : Layout f g) (D : Layout f' g') : f = f' ∧ g = g' := by
  let d := Fintype.orderIsoFinOfCardEq (Blocks t) rfl
  have h : link f g ∘ d = link f' g' ∘ d :=
    same_map (L.strict.comp d.strictMono) (D.strict.comp d.strictMono)
      (fun x => iff_of_true ((L.bij.2.comp d.surjective) x)
        ((D.bij.2.comp d.surjective) x))
  have hh := d.surjective.injective_comp_right h
  exact ⟨funext fun i => congrFun hh (key t i),funext fun i => funext fun x =>
    congrFun hh (slot t i x)⟩

def Gap (f : Ends k → Ends n) (i : Ends k) (y : Ends n) : Prop :=
  f i < y ∧ ∀ j, i < j → y < f j

theorem Gap.ne {i : Ends k} {y : Ends n} (h : Gap f i y) (hf : StrictMono f)
    (j : Ends k) : f j ≠ y := by
  rcases lt_or_ge i j with e|e
  · exact (h.2 j e).ne'
  · exact ((hf.monotone e).trans_lt h.1).ne

theorem Gap.sep {i j : Ends k} {x y : Ends n} (h : Gap f i x) (u : Gap f j y)
    (e : i < j) : x < y := (h.2 _ e).trans u.1

theorem Gap.unique {i j : Ends k} {x : Ends n} (h : Gap f i x) (u : Gap f j x) :
    i = j := le_antisymm (le_of_not_gt fun e => (u.sep h e).false)
      (le_of_not_gt fun e => (h.sep u e).false)

theorem Layout.gap (L : Layout f g) (i : Ends k) (x : Ends (t i).val) : Gap f i (g i x) :=
  ⟨L.before i x,fun j => L.after i j x⟩

theorem Layout.range_gap (L : Layout f g) (i : Ends k) (y : Ends n) :
    Gap f i y ↔ ∃ x, g i x = y := by
  constructor
  · intro h
    rcases L.cover y with ⟨j,rfl⟩|⟨j,x,rfl⟩
    · exact (h.ne L.fm j rfl).elim
    · have := h.unique (L.gap j x)
      subst j
      exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact L.gap i x

theorem Gap.not_between {i : Ends k} {x y : Ends n} (h : Gap f i x) (u : Gap f i y)
    (hf : StrictMono f) (j : Ends k) : ¬ (x < f j ∧ f j < y) := by
  intro e
  rcases lt_or_ge i j with a|a
  · exact (u.2 _ a).not_gt e.2
  · exact ((hf.monotone a).trans_lt h.1).not_gt e.1

theorem Layout.noCross (L : Layout f g) {p : Equiv.Perm (Ends n)}
    {i j : Ends k} {x : Ends (t j).val} {b : Ends k} {y : Ends (t j).val}
    (a : p (f i) = f b) (c : p (g j x) = g j y) : ¬ Cross p (f i) (g j x) := by
  unfold Cross
  rw [a,c]
  exact fun h => h.elim (fun h => (L.gap j x).not_between (L.gap j y) L.fm b h.2)
    (fun h => (L.gap j x).not_between (L.gap j y) L.fm i ⟨h.1,h.2.1⟩)

theorem core_connected {p : Equiv.Perm (Ends n)}
    {z : Ends n} (hz : ∀ x, z ≤ x) {q : M k}
    (hf : StrictMono f) (range : ∀ x, Root p z x ↔ ∃ i, f i = x)
    (a : ∀ i, p (f i) = f (q.val i)) : (crossingGraph q.val).Connected := by
  obtain ⟨b,hb⟩ := (range z).mp (rootSelf _ _)
  have lt : b < q.val b := by
    apply lt_of_le_of_ne _ (q.property.1 b).2.symm
    apply hf.le_iff_le.mp
    rw [hb]
    exact hz _
  apply connected_of_root q.property b lt
  intro x S hS h
  have cl : Closed p (fun y => ∃ i, f i = y ∧ S i) := by
    constructor
    · rintro _ ⟨i,rfl,hi⟩
      exact ⟨q.val i,(a i).symm,hS.1 i hi⟩
    · rintro _ y ⟨i,rfl,hi⟩ he
      obtain ⟨j,rfl⟩ := (range y).mp
        ((rootClosed p z).2 _ _ ((range (f i)).mpr ⟨i,rfl⟩) he)
      exact ⟨j,rfl,hS.2 _ _ hi ((cross_map hf a i j).mp he)⟩
  obtain ⟨i,e,hi⟩ := (range (f x)).mpr ⟨x,rfl⟩ _ cl ⟨b,hb,h⟩
  exact hf.injective e ▸ hi

theorem gap_closed {p : Equiv.Perm (Ends n)} (hp : IsMatching p)
    {z : Ends n} (hz : ∀ x, z ≤ x) (hf : StrictMono f)
    (range : ∀ x, Root p z x ↔ ∃ i, f i = x) (i : Ends k) :
    ∀ x, Gap f i x → Gap f i (p x) := by
  intro x hx
  have out : ¬Root p z x := by
    intro h
    obtain ⟨j,e⟩ := (range _).mp h
    exact hx.ne hf j e
  have out' : ¬Root p z (p x) := by
    intro h
    exact out (by simpa only [(hp.1 x).1] using (rootClosed p z).1 _ h)
  have mem : ∀ j, Root p z (f j) := fun j => (range _).mpr ⟨j,rfl⟩
  have ne : ∀ j, p x ≠ f j := fun j e => out' (e.symm ▸ mem j)
  rcases lt_or_gt_of_ne (hp.1 x).2 with h|h
  · have hh := noInside hp hz out'
    refine ⟨lt_of_not_ge (fun e => ?_),fun j a => h.trans (hx.2 j a)⟩
    apply hh _ (mem i)
    rw [(hp.1 x).1]
    exact ⟨lt_of_le_of_ne e (ne i), hx.1⟩
  · refine ⟨hx.1.trans h,fun j a => lt_of_not_ge (fun e => ?_)⟩
    exact noInside hp hz out _ (mem j) ⟨hx.2 j a,lt_of_le_of_ne e (ne j).symm⟩

theorem find_gap {y z : Ends n} (hz : ∀ x, z ≤ x) (hr : ∃ i, f i = z)
    (h : ¬∃ i, f i = y) : ∃ i, Gap f i y := by
  obtain ⟨b,hb⟩ := hr
  let s := Finset.univ.filter (fun i => f i < y)
  have hn : s.Nonempty := ⟨b,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,lt_of_le_of_ne (hb ▸ hz y) (fun e => h ⟨b,e⟩)⟩⟩
  refine ⟨s.max' hn,(Finset.mem_filter.mp (s.max'_mem hn)).2,fun j a => ?_⟩
  apply lt_of_not_ge
  intro e
  exact a.not_ge (s.le_max' j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,lt_of_le_of_ne e (fun he => h ⟨j,he⟩)⟩))

-- Package all choices with the sum constraint as a subtype.
abbrev Sizes (n k : ℕ) := {t : Ends k → Fin (n+1) // (∑ i, (t i).val) = n-k}
abbrev Pack (n : ℕ) := Σ m : Fin (n+1), C m.val ×
  (Σ s : Sizes n m.val, ∀ i, M (s.val i).val)

def Fits (p : M n) (D : Pack n) : Prop :=
  ∃ (f : Ends D.1.val → Ends n) (g : ∀ i, Ends (D.2.2.1.val i).val → Ends n),
    Layout f g ∧ (∀ i, p.val (f i) = f (D.2.1.val i)) ∧
      ∀ i x, p.val (g i x) = g i ((D.2.2.2 i).val x)

theorem decompose (hn : 0 < n) (p : M n) : ∃ D, Fits p D := by
  classical
  let z : Ends n := ⟨0,by omega⟩
  have hz : ∀ x, z ≤ x := fun _ => Nat.zero_le _
  obtain ⟨m,q,f,hf,rf,a⟩ := restrictM p.property (Root p.val z) (rootClosed _ _).1
  have hc := core_connected (q := q) hz hf rf a
  choose t r g hg rg b using fun i => restrictM p.property (Gap f i)
    (gap_closed p.property hz hf rf i)
  have L : Layout f g := by
    constructor
    · exact hf
    · exact hg
    · exact fun i x => ((rg i _).mpr ⟨x,rfl⟩).1
    · exact fun i j x => ((rg i _).mpr ⟨x,rfl⟩).2 j
    · intro y
      by_cases h : ∃ i, f i = y
      · exact .inl h
      · obtain ⟨i,hi⟩ := find_gap hz ((rf z).mp (rootSelf _ _)) h
        exact .inr ⟨i,(rg i y).mp hi⟩
  have ht : (∑ i, (t i).val) = n-m.val := by
    have e := Fintype.card_of_bijective L.bij
    rw [card_blocks,Fintype.card_fin] at e
    omega
  exact ⟨⟨m,⟨q.val,q.property,hc⟩,⟨t,ht⟩,r⟩,f,g,L,a,b⟩

-- Glue functions on all the pieces. Apply this to partners and to colors.
theorem Layout.fill (L : Layout f g) {α : Type} (a : Ends k → α)
    (b : ∀ i, Ends (t i).val → α) :
    ∃ c : Ends n → α, (∀ i, c (f i) = a i) ∧ (∀ i x, c (g i x) = b i x) := by
  let e := Equiv.ofBijective (link f g) L.bij
  let w := fun v : Blocks t => Option.elim (ofLex v).2 (a (ofLex v).1) (b (ofLex v).1)
  refine ⟨fun y => w (e.symm y),fun i => ?_,fun i x => ?_⟩
  · exact congrArg w (e.symm_apply_apply (key t i))
  · exact congrArg w (e.symm_apply_apply (slot t i x))

theorem assemble (D : Pack n) : ∃ p, Fits p D := by
  classical
  rcases D with ⟨m,q,⟨t,ht⟩,r⟩
  obtain ⟨f,g,L⟩ := layout_exists (t := t) ht (Nat.le_of_lt_succ m.isLt)
  obtain ⟨w,a,b⟩ := L.fill (fun i => f (q.val i)) (fun i x => g i ((r i).val x))
  have hw : ∀ y, w (w y) = y ∧ w y ≠ y := by
    intro y
    rcases L.cover y with ⟨i,rfl⟩|⟨i,x,rfl⟩
    · rw [a,a,(q.property.1.1 i).1]
      exact ⟨rfl,L.fm.injective.ne (q.property.1.1 i).2⟩
    · rw [b,b,((r i).property.1 x).1]
      exact ⟨rfl,(L.gm i).injective.ne ((r i).property.1 x).2⟩
  let p := Function.Involutive.toPerm w (fun y => (hw y).1)
  have A : ∀ i, p (f i) = f (q.val i) := a
  have B : ∀ i x, p (g i x) = g i ((r i).val x) := b
  obtain ⟨u,hu⟩ := q.property.1.2
  choose v hv using fun i => (r i).property.2
  obtain ⟨c,ca,cb⟩ := L.fill u v
  have hp : IsMatching p := by
    refine ⟨hw,c,fun x y h => ?_⟩
    rcases L.cover x with ⟨i,rfl⟩|⟨i,x,rfl⟩ <;>
      rcases L.cover y with ⟨j,rfl⟩|⟨j,y,rfl⟩
    · rw [ca,ca]
      exact hu _ _ ((cross_map L.fm A i j).mp h)
    · exact (L.noCross (A i) (B j y) h).elim
    · exact (L.noCross (A j) (B i x) (Or.symm h)).elim
    · rcases lt_trichotomy i j with e|rfl|e
      · unfold Cross at h
        rw [B,B] at h
        exact (h.elim (fun z => ((L.gap i _).sep (L.gap j _) e).not_gt z.2.1)
          (fun z => ((L.gap i _).sep (L.gap j _) e).not_gt z.1)).elim
      · rw [cb,cb]
        exact hv _ _ _ ((cross_map (L.gm _) (B _) _ _).mp h)
      · unfold Cross at h
        rw [B,B] at h
        exact (h.elim (fun z => ((L.gap j _).sep (L.gap i _) e).not_gt z.1)
          (fun z => ((L.gap j _).sep (L.gap i _) e).not_gt z.2.1)).elim
  exact ⟨⟨p,hp⟩,f,g,L,A,B⟩

-- Every valid layout has the same core. Its range determines the ordered
-- core embedding, and then each gap is determined by its two cut positions.
theorem Layout.root (L : Layout f g) {p : Equiv.Perm (Ends n)}
    {q : C k} {r : ∀ i, M (t i).val}
    (a : ∀ i, p (f i) = f (q.val i)) (b : ∀ i x, p (g i x) = g i ((r i).val x))
    {z : Ends n} (hz : ∀ x, z ≤ x) (x : Ends n) :
    Root p z x ↔ ∃ i, f i = x := by
  have start : ∃ i, f i = z := by
    rcases L.cover z with h|⟨j,y,h⟩
    · exact h
    · exact ((hz (f j)).not_gt (h ▸ L.before j y)).elim
  constructor
  · intro hx
    apply hx (fun y => ∃ i, f i = y) _ start
    constructor
    · rintro _ ⟨i,rfl⟩
      exact ⟨_,(a i).symm⟩
    · rintro _ y ⟨i,rfl⟩ h
      rcases L.cover y with e|⟨j,y,rfl⟩
      · exact e
      · exact (L.noCross (a i) (b j y) h).elim
  · rintro ⟨i,rfl⟩ S c h
    obtain ⟨j,hj⟩ := start
    have cc : Closed q.val (fun i => S (f i)) :=
      ⟨fun u hu => Eq.mp (congrArg S (a u)) (c.1 _ hu),fun u v hu he =>
        c.2 _ _ hu ((cross_map L.fm a u v).mpr he)⟩
    exact spread q.property.1 q.property.2 cc j (Eq.mpr (congrArg S hj) h) i

theorem pack_unique (hn : 0 < n) {p : M n} {D D' : Pack n}
    (h : Fits p D) (h' : Fits p D') : D = D' := by
  rcases D with ⟨m,q,⟨t,ht⟩,r⟩
  rcases D' with ⟨l,q',⟨t',ht'⟩,r'⟩
  rcases h with ⟨f,g,L,a,b⟩
  rcases h' with ⟨f',g',L',a',b'⟩
  let z : Ends n := ⟨0,by omega⟩
  have hz : ∀ x, z ≤ x := fun _ => Nat.zero_le _
  have e := fun x => (L.root (q := q) (r := r) a b hz x).symm.trans
    (L'.root (q := q') (r := r') a' b' hz x)
  have he : m = l := Fin.ext (same_size L.fm L'.fm e)
  subst l
  have hff := same_map L.fm L'.fm e
  subst f'
  have hg := fun i x => (L.range_gap i x).symm.trans (L'.range_gap i x)
  have ht'': t = t' := funext fun i => Fin.ext (same_size (L.gm i) (L'.gm i) (hg i))
  subst t'
  have hgg : g = g' := funext fun i => same_map (L.gm i) (L'.gm i) (hg i)
  subst g'
  have hq : q = q' := Subtype.ext (Equiv.ext fun i =>
    L.fm.injective ((a i).symm.trans (a' i)))
  have hr : r = r' := funext fun i => Subtype.ext (Equiv.ext fun x =>
    (L.gm i).injective ((b i x).symm.trans (b' i x)))
  subst q'
  subst r'
  rfl

theorem matching_unique {D : Pack n} {p p' : M n} (h : Fits p D) (h' : Fits p' D) :
    p = p' := by
  rcases h with ⟨f,g,L,a,b⟩
  rcases h' with ⟨f',g',L',a',b'⟩
  obtain ⟨rfl,rfl⟩ := L.unique L'
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rcases L.cover x with ⟨i,rfl⟩|⟨i,y,rfl⟩
  · exact (a i).trans (a' i).symm
  · exact (b i y).trans (b' i y).symm

def splitEquiv (hn : 0 < n) : M n ≃ Pack n :=
  { toFun := fun p => (decompose hn p).choose
    invFun := fun D => (assemble D).choose
    left_inv := fun p => matching_unique (assemble _).choose_spec (decompose hn p).choose_spec
    right_inv := fun D => pack_unique hn (decompose hn _).choose_spec (assemble D).choose_spec }

theorem recurrence (n : ℕ) (hn : 0 < n) :
    count n = ∑ k : Fin (n + 1),
      (if k.val = 0 then 0 else connectedCount k.val *
        ∑ t : Fin (2 * k.val) → Fin (n + 1),
          (if (∑ i, (t i).val) = n - k.val then ∏ i, count (t i).val else 0)) := by
  classical
  change Nat.card (M n) = _
  rw [Nat.card_congr (splitEquiv hn), Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.card_prod]
  split
  next h =>
    have hc : Fintype.card (C m.val) = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      constructor
      intro q
      obtain ⟨i⟩ := q.property.2.nonempty
      have hi := i.val.isLt
      omega
    rw [hc,zero_mul]
  next h =>
    have hc : Fintype.card (C m.val) = connectedCount m.val :=
      Nat.card_eq_fintype_card.symm
    rw [hc,Fintype.card_sigma]
    congr 1
    rw [← Finset.sum_filter]
    have hs : ∀ u : Ends m.val → Fin (n+1),
        u ∈ Finset.univ.filter (fun t => (∑ i, (t i).val) = n-m.val) ↔
        (∑ i, (u i).val) = n-m.val := by simp
    rw [Finset.sum_subtype _ hs]
    apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact Nat.card_eq_fintype_card.symm

theorem count_zero : count 0 = 1 := by
  have empty : IsEmpty (Ends 0) := by
    exact ⟨fun i => Nat.not_lt_zero _ (show i.val < 0 from i.isLt)⟩
  letI : Nonempty (M 0) :=
    ⟨⟨Equiv.refl _,fun i => isEmptyElim i,fun _ => false,fun i => isEmptyElim i⟩⟩
  exact Nat.card_unique

-- A row describes a permutation by its values. A coloring witnesses validity
-- but is not counted. Distinctness and exhaustion give a bijection.
theorem by_table {d : ℕ} (a : Fin d → Ends n → Ends n) (c : Fin d → Ends n → Bool)
    (ok : ∀ i x, a i (a i x) = x ∧ a i x ≠ x)
    (colors : ∀ i x y, x < y → y < a i x → a i x < a i y → c i x ≠ c i y)
    (distinct : ∀ i j, (∀ x, a i x = a j x) → i = j)
    (full : ∀ p : M n, ∃ i, ∀ x, a i x = p.val x) : count n = d := by
  let f : Fin d → M n := fun i =>
    ⟨Function.Involutive.toPerm (a i) (fun x => (ok i x).1),ok i,c i,fun x y h =>
      h.elim (fun e => colors i x y e.1 e.2.1 e.2.2)
        (fun e => (colors i y x e.1 e.2.1 e.2.2).symm)⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun i j h => distinct i j (fun x => congrArg (fun p : M n => p.val x) h)
    · intro p
      obtain ⟨i,hi⟩ := full p
      exact ⟨i,Subtype.ext (Equiv.ext hi)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_fin _)

-- The three diameters cannot all receive distinct Boolean colors.
theorem no_triangle (p : M 3) :
    ¬ (p.val 0 = 3 ∧ p.val 1 = 4 ∧ p.val 2 = 5) := by
  rintro ⟨a,b,d⟩
  obtain ⟨c,h⟩ := p.property.2
  have h01 := h 0 1 (Or.inl (by rw [a,b]; exact ⟨by norm_num [Ends,Fin.lt_def],by norm_num [Ends,Fin.lt_def],by norm_num [Ends,Fin.lt_def]⟩))
  have h02 := h 0 2 (Or.inl (by rw [a,d]; exact ⟨by norm_num [Ends,Fin.lt_def],by norm_num [Ends,Fin.lt_def],by norm_num [Ends,Fin.lt_def]⟩))
  have h12 := h 1 2 (Or.inl (by rw [b,d]; exact ⟨by norm_num [Ends,Fin.lt_def],by norm_num [Ends,Fin.lt_def],by norm_num [Ends,Fin.lt_def]⟩))
  cases e : c 0 <;> cases f : c 1 <;> cases g : c 2 <;> simp_all

def rows1 : Fin 1 → Fin 2 → Fin 2 :=
  ![![1,0]]

def paints1 : Fin 1 → Fin 2 → Bool :=
  ![![false,false]]

set_option maxHeartbeats 4000000 in
theorem count1 : count 1 = 1 := by
  apply by_table rows1 paints1
  · change ∀ i (x : Fin 2), rows1 i (rows1 i x) = x ∧ rows1 i x ≠ x
    simp [Fin.forall_fin_succ,rows1]
  · change ∀ i (x y : Fin 2), x < y → y < rows1 i x → rows1 i x < rows1 i y →
      paints1 i x ≠ paints1 i y
    simp [Fin.forall_fin_succ,rows1,paints1]
  · change ∀ i j, (∀ x : Fin 2, rows1 i x = rows1 j x) → i = j
    simp [Fin.forall_fin_succ,rows1]
  · intro p
    let f : Fin 2 → Fin 2 := p.val
    have h : ∀ i j, f i = j ↔ f j = i := by
      intro i j
      constructor
      · rintro rfl
        exact (p.property.1 _).1
      · rintro rfl
        exact (p.property.1 _).1
    have ne : ∀ i, f i ≠ i := fun i => (p.property.1 i).2
    change ∃ i, ∀ x : Fin 2, rows1 i x = f x
    simp [Fin.forall_fin_succ,Fin.exists_fin_succ,rows1] at h ne ⊢
    grind

def rows2 : Fin 3 → Fin 4 → Fin 4 :=
  ![![1,0,3,2],
    ![2,3,0,1],
    ![3,2,1,0]]

def paints2 : Fin 3 → Fin 4 → Bool :=
  ![![false,false,false,false],
    ![true,false,false,false],
    ![false,false,false,false]]

set_option maxHeartbeats 4000000 in
theorem count2 : count 2 = 3 := by
  apply by_table rows2 paints2
  · change ∀ i (x : Fin 4), rows2 i (rows2 i x) = x ∧ rows2 i x ≠ x
    simp [Fin.forall_fin_succ,rows2]
  · change ∀ i (x y : Fin 4), x < y → y < rows2 i x → rows2 i x < rows2 i y →
      paints2 i x ≠ paints2 i y
    simp [Fin.forall_fin_succ,rows2,paints2]
  · change ∀ i j, (∀ x : Fin 4, rows2 i x = rows2 j x) → i = j
    simp [Fin.forall_fin_succ,rows2]
  · intro p
    let f : Fin 4 → Fin 4 := p.val
    have h : ∀ i j, f i = j ↔ f j = i := by
      intro i j
      constructor
      · rintro rfl
        exact (p.property.1 _).1
      · rintro rfl
        exact (p.property.1 _).1
    have ne : ∀ i, f i ≠ i := fun i => (p.property.1 i).2
    change ∃ i, ∀ x : Fin 4, rows2 i x = f x
    simp [Fin.forall_fin_succ,Fin.exists_fin_succ,rows2] at h ne ⊢
    grind

theorem all_six {P : Fin 6 → Prop}
    (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5) : ∀ x, P x := by
  simpa [Fin.forall_fin_succ] using h

def rows3 : Fin 14 → Fin 6 → Fin 6 :=
  ![![1,0,3,2,5,4],
    ![1,0,4,5,2,3],
    ![1,0,5,4,3,2],
    ![2,3,0,1,5,4],
    ![2,4,0,5,1,3],
    ![2,5,0,4,3,1],
    ![3,2,1,0,5,4],
    ![3,5,4,0,2,1],
    ![4,2,1,5,0,3],
    ![4,3,5,1,0,2],
    ![4,5,3,2,0,1],
    ![5,2,1,4,3,0],
    ![5,3,4,1,2,0],
    ![5,4,3,2,1,0]]

def paints3 : Fin 14 → Fin 6 → Bool :=
  ![![false,false,false,false,false,false],
    ![false,false,true,false,false,false],
    ![false,false,false,false,false,false],
    ![true,false,false,false,false,false],
    ![false,true,false,false,false,false],
    ![true,false,false,false,false,false],
    ![false,false,false,false,false,false],
    ![true,false,false,false,false,false],
    ![true,false,false,false,false,false],
    ![true,true,false,false,false,false],
    ![true,false,false,false,false,false],
    ![false,false,false,false,false,false],
    ![false,true,false,false,false,false],
    ![false,false,false,false,false,false]]

set_option maxHeartbeats 4000000 in
theorem count3 : count 3 = 14 := by
  apply by_table rows3 paints3
  · change ∀ i (x : Fin 6), rows3 i (rows3 i x) = x ∧ rows3 i x ≠ x
    simp [Fin.forall_fin_succ,rows3]
  · change ∀ i (x y : Fin 6), x < y → y < rows3 i x → rows3 i x < rows3 i y →
      paints3 i x ≠ paints3 i y
    simp [Fin.forall_fin_succ,rows3,paints3]
  · change ∀ i j, (∀ x : Fin 6, rows3 i x = rows3 j x) → i = j
    simp [Fin.forall_fin_succ,rows3]
  · intro p
    let f : Fin 6 → Fin 6 := p.val
    have rev : ∀ {i j}, f i = j → f j = i := by
      rintro i _ rfl
      exact (p.property.1 _).1
    -- Endpoints of an assigned pair are unavailable to the next pair.
    have free : ∀ {i j k : Fin 6}, f i = j → k ≠ i → k ≠ j → f k ≠ i ∧ f k ≠ j := by
      intro i j k h hi hj
      have u : Function.Injective f := p.val.injective
      exact ⟨fun e => hj (u (e.trans (rev h).symm)),fun e => hi (u (e.trans h.symm))⟩
    have neg : ∀ i, f i ≠ i := fun i => (p.property.1 i).2
    change ∃ i, ∀ x : Fin 6, rows3 i x = f x
    have a : f 0 = 1 ∨ f 0 = 2 ∨ f 0 = 3 ∨ f 0 = 4 ∨ f 0 = 5 := by
      have := neg 0
      omega
    -- Choose the partner of 0, then of the least unused endpoint.
    -- In each branch the third pair is forced.
    rcases a with a|a|a|a|a
    · have b : f 2 = 3 ∨ f 2 = 4 ∨ f 2 = 5 := by
        have := neg 2
        have hh := free (k := 2) a (by simp) (by simp)
        omega
      rcases b with b|b|b
      · have c : f 4 = 5 := by
          have := neg 4
          have h := free (k := 4) a (by simp) (by simp)
          have h' := free (k := 4) b (by simp) (by simp)
          omega
        exact ⟨0,all_six ⟨a.symm,(rev a).symm,b.symm,(rev b).symm,c.symm,(rev c).symm⟩⟩
      · have c : f 3 = 5 := by
          have := neg 3
          have h := free (k := 3) a (by simp) (by simp)
          have h' := free (k := 3) b (by simp) (by simp)
          omega
        exact ⟨1,all_six ⟨a.symm,(rev a).symm,b.symm,c.symm,(rev b).symm,(rev c).symm⟩⟩
      · have c : f 3 = 4 := by
          have := neg 3
          have h := free (k := 3) a (by simp) (by simp)
          have h' := free (k := 3) b (by simp) (by simp)
          omega
        exact ⟨2,all_six ⟨a.symm,(rev a).symm,b.symm,c.symm,(rev c).symm,(rev b).symm⟩⟩
    · have b : f 1 = 3 ∨ f 1 = 4 ∨ f 1 = 5 := by
        have := neg 1
        have hh := free (k := 1) a (by simp) (by simp)
        omega
      rcases b with b|b|b
      · have c : f 4 = 5 := by
          have := neg 4
          have h := free (k := 4) a (by simp) (by simp)
          have h' := free (k := 4) b (by simp) (by simp)
          omega
        exact ⟨3,all_six ⟨a.symm,b.symm,(rev a).symm,(rev b).symm,c.symm,(rev c).symm⟩⟩
      · have c : f 3 = 5 := by
          have := neg 3
          have h := free (k := 3) a (by simp) (by simp)
          have h' := free (k := 3) b (by simp) (by simp)
          omega
        exact ⟨4,all_six ⟨a.symm,b.symm,(rev a).symm,c.symm,(rev b).symm,(rev c).symm⟩⟩
      · have c : f 3 = 4 := by
          have := neg 3
          have h := free (k := 3) a (by simp) (by simp)
          have h' := free (k := 3) b (by simp) (by simp)
          omega
        exact ⟨5,all_six ⟨a.symm,b.symm,(rev a).symm,c.symm,(rev c).symm,(rev b).symm⟩⟩
    · have b : f 1 = 2 ∨ f 1 = 4 ∨ f 1 = 5 := by
        have := neg 1
        have hh := free (k := 1) a (by simp) (by simp)
        omega
      rcases b with b|b|b
      · have c : f 4 = 5 := by
          have := neg 4
          have h := free (k := 4) a (by simp) (by simp)
          have h' := free (k := 4) b (by simp) (by simp)
          omega
        exact ⟨6,all_six ⟨a.symm,b.symm,(rev b).symm,(rev a).symm,c.symm,(rev c).symm⟩⟩
      · have c : f 2 = 5 := by
          have := neg 2
          have h := free (k := 2) a (by simp) (by simp)
          have h' := free (k := 2) b (by simp) (by simp)
          omega
        exact (no_triangle p ⟨a,b,c⟩).elim
      · have c : f 2 = 4 := by
          have := neg 2
          have h := free (k := 2) a (by simp) (by simp)
          have h' := free (k := 2) b (by simp) (by simp)
          omega
        exact ⟨7,all_six ⟨a.symm,b.symm,c.symm,(rev a).symm,(rev c).symm,(rev b).symm⟩⟩
    · have b : f 1 = 2 ∨ f 1 = 3 ∨ f 1 = 5 := by
        have := neg 1
        have hh := free (k := 1) a (by simp) (by simp)
        omega
      rcases b with b|b|b
      · have c : f 3 = 5 := by
          have := neg 3
          have h := free (k := 3) a (by simp) (by simp)
          have h' := free (k := 3) b (by simp) (by simp)
          omega
        exact ⟨8,all_six ⟨a.symm,b.symm,(rev b).symm,c.symm,(rev a).symm,(rev c).symm⟩⟩
      · have c : f 2 = 5 := by
          have := neg 2
          have h := free (k := 2) a (by simp) (by simp)
          have h' := free (k := 2) b (by simp) (by simp)
          omega
        exact ⟨9,all_six ⟨a.symm,b.symm,c.symm,(rev b).symm,(rev a).symm,(rev c).symm⟩⟩
      · have c : f 2 = 3 := by
          have := neg 2
          have h := free (k := 2) a (by simp) (by simp)
          have h' := free (k := 2) b (by simp) (by simp)
          omega
        exact ⟨10,all_six ⟨a.symm,b.symm,c.symm,(rev c).symm,(rev a).symm,(rev b).symm⟩⟩
    · have b : f 1 = 2 ∨ f 1 = 3 ∨ f 1 = 4 := by
        have := neg 1
        have hh := free (k := 1) a (by simp) (by simp)
        omega
      rcases b with b|b|b
      · have c : f 3 = 4 := by
          have := neg 3
          have h := free (k := 3) a (by simp) (by simp)
          have h' := free (k := 3) b (by simp) (by simp)
          omega
        exact ⟨11,all_six ⟨a.symm,b.symm,(rev b).symm,c.symm,(rev c).symm,(rev a).symm⟩⟩
      · have c : f 2 = 4 := by
          have := neg 2
          have h := free (k := 2) a (by simp) (by simp)
          have h' := free (k := 2) b (by simp) (by simp)
          omega
        exact ⟨12,all_six ⟨a.symm,b.symm,c.symm,(rev b).symm,(rev c).symm,(rev a).symm⟩⟩
      · have c : f 2 = 3 := by
          have := neg 2
          have h := free (k := 2) a (by simp) (by simp)
          have h' := free (k := 2) b (by simp) (by simp)
          omega
        exact ⟨13,all_six ⟨a.symm,b.symm,c.symm,(rev c).symm,(rev b).symm,(rev a).symm⟩⟩

end
end Chords

theorem OMA.solution : type_of% @OMA.S_oeis_a256330.main := by
  exact ⟨Chords.count_zero, Chords.count1, Chords.count2, Chords.count3, Chords.recurrence⟩
