import OMAStatements.S_mo_406957

/- Crux. In every universe u,
  ∃ (S : Type u) (r : S → S → Prop) (d e : S) (c : S ≃ {a : S // r a d}),
    SatisfiesZF r ∧
    (∀ a b : S, r a b ↔ GraphValue r (fun p => r p e) (c a).1 (c b).1) ∧
    (∀ y : S, IsTarskiInfinite r y → ∃ f : S, IsInjection r (fun p => r p f) d y).

Code the membership relation of a countable elementary substructure of ZFSet
on a countable set. In a countably saturated ultrapower, the coded copy and
the ambient model are elementarily equivalent. Take a countable elementary
substructure closed under witnesses for both directions of the back-and-forth.
The resulting isomorphism supplies c on that substructure. -/

namespace OMA.MO406957

open FirstOrder OMA.S_mo_406957

universe u

private theorem orderedPair_exists {S : Type u} {r : S → S → Prop}
    (h : SatisfiesZF r) (a b : S) : ∃ p, IsOrderedPair r a b p := by
  obtain ⟨s, hs⟩ := h.pairing a a
  obtain ⟨t, ht⟩ := h.pairing a b
  obtain ⟨p, hp⟩ := h.pairing s t
  exact ⟨p, s, t, hs, ht, hp⟩

private theorem orderedPair_coords {S : Type u} {r : S → S → Prop}
    {a b a' b' p : S} (h : IsOrderedPair r a b p) (h' : IsOrderedPair r a' b' p) :
    a = a' ∧ b = b' := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  obtain ⟨s', t', hs', ht', hp'⟩ := h'
  have ha : ∀ q, r q p → r a q := by
    intro q hq
    rcases (hp q).1 hq with rfl | rfl
    · exact (hs a).2 (Or.inl rfl)
    · exact (ht a).2 (Or.inl rfl)
  have haa : a = a' := ((hs' a).1 (ha s' ((hp' s').2 (Or.inl rfl)))).elim id id
  subst a'
  have hu : ∀ z, (∃ q, r q p ∧ r z q) ↔ z = a ∨ z = b := by
    intro z
    constructor
    · rintro ⟨q, hq, hz⟩
      rcases (hp q).1 hq with rfl | rfl
      · exact Or.inl (((hs z).1 hz).elim id id)
      · exact (ht z).1 hz
    · exact fun hz => ⟨t, (hp t).2 (Or.inr rfl), (ht z).2 hz⟩
  have hu' : ∀ z, (∃ q, r q p ∧ r z q) ↔ z = a ∨ z = b' := by
    intro z
    constructor
    · rintro ⟨q, hq, hz⟩
      rcases (hp' q).1 hq with rfl | rfl
      · exact Or.inl (((hs' z).1 hz).elim id id)
      · exact (ht' z).1 hz
    · exact fun hz => ⟨t', (hp' t').2 (Or.inr rfl), (ht' z).2 hz⟩
  refine ⟨rfl, ?_⟩
  by_cases hb : b = a
  · subst b
    exact (((hu b').1 ((hu' b').2 (Or.inr rfl))).elim id id).symm
  · exact ((hu' b).1 ((hu b).2 (Or.inr rfl))).resolve_left hb

private theorem graphValue_in_codomain {S : Type u} {r : S → S → Prop}
    {g : S → Prop} {x y a b : S} (h : IsInjection r g x y)
    (hv : GraphValue r g a b) : r a x ∧ r b y := by
  obtain ⟨p, hg, hp⟩ := hv
  obtain ⟨a', b', ha', hb', hp'⟩ := h.1 p hg
  obtain ⟨rfl, rfl⟩ := orderedPair_coords hp hp'
  exact ⟨ha', hb'⟩

private theorem graphValue_unique {S : Type u} {r : S → S → Prop}
    {g : S → Prop} {x y a : S} (h : IsInjection r g x y) (ha : r a x) :
    ∃! b, GraphValue r g a b := by
  obtain ⟨b, hb, hu⟩ := h.2.1 a ha
  exact ⟨b, hb.2, fun t ht => hu t ⟨(graphValue_in_codomain h ht).2, ht⟩⟩

private def allHead {L : Language} {n : ℕ} (φ : L.Formula (Fin (n + 1))) :
    L.Formula (Fin n) :=
  (Language.BoundedFormula.relabel (Fin.cases (Sum.inr (0 : Fin 1)) Sum.inl) φ).all

private def exHead {L : Language} {n : ℕ} (φ : L.Formula (Fin (n + 1))) :
    L.Formula (Fin n) :=
  (Language.BoundedFormula.relabel (Fin.cases (Sum.inr (0 : Fin 1)) Sum.inl) φ).ex

@[simp] private theorem realize_allHead {L : Language} {S : Type u} [L.Structure S]
    {n : ℕ} (φ : L.Formula (Fin (n + 1))) (v : Fin n → S) :
    (allHead φ).Realize v ↔ ∀ x, φ.Realize (Fin.cons x v) := by
  rw [allHead, Language.Formula.Realize, Language.BoundedFormula.realize_all]
  apply forall_congr'
  intro x
  rw [Language.BoundedFormula.realize_relabel]
  simp only [Language.Formula.Realize]
  have hzero : (Fin.snoc (default : Fin 0 → S) x ∘
      (Fin.natAdd (0 + 1) : Fin 0 → Fin 1)) = default := Subsingleton.elim _ _
  rw [hzero]
  apply iff_of_eq
  apply congrArg (fun w => φ.Realize w)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.cases_zero, Sum.elim_inr, Fin.cons_zero]
    rw [Fin.snoc_zero]
  · simp

@[simp] private theorem realize_exHead {L : Language} {S : Type u} [L.Structure S]
    {n : ℕ} (φ : L.Formula (Fin (n + 1))) (v : Fin n → S) :
    (exHead φ).Realize v ↔ ∃ x, φ.Realize (Fin.cons x v) := by
  rw [exHead, Language.Formula.Realize, Language.BoundedFormula.realize_ex]
  apply exists_congr
  intro x
  rw [Language.BoundedFormula.realize_relabel]
  simp only [Language.Formula.Realize]
  have hzero : (Fin.snoc (default : Fin 0 → S) x ∘
      (Fin.natAdd (0 + 1) : Fin 0 → Fin 1)) = default := Subsingleton.elim _ _
  rw [hzero]
  apply iff_of_eq
  apply congrArg (fun w => φ.Realize w)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.cases_zero, Sum.elim_inr, Fin.cons_zero]
    rw [Fin.snoc_zero]
  · simp

private def memF {n : ℕ} (i j : Fin n) : setLanguage.Formula (Fin n) :=
  Language.Relations.formula₂ SetRelation.mem (.var i) (.var j)

private def eqF {n : ℕ} (i j : Fin n) : setLanguage.Formula (Fin n) :=
  Language.Term.equal (.var i) (.var j)

private def upairF {n : ℕ} (a b p : Fin n) : setLanguage.Formula (Fin n) :=
  allHead ((memF 0 p.succ).iff (eqF 0 a.succ ⊔ eqF 0 b.succ))

private def opairF {n : ℕ} (a b p : Fin n) : setLanguage.Formula (Fin n) :=
  exHead (exHead (upairF a.succ.succ a.succ.succ (Fin.succ 0) ⊓
    (upairF a.succ.succ b.succ.succ 0 ⊓ upairF (Fin.succ 0) 0 p.succ.succ)))

private def valueF {n : ℕ} (g a b : Fin n) : setLanguage.Formula (Fin n) :=
  exHead (memF 0 g.succ ⊓ opairF a.succ b.succ 0)

section FormulaRealization

variable {S : Type u} (r : S → S → Prop)

@[simp] private theorem realize_memF {n : ℕ} (i j : Fin n) (v : Fin n → S) :
    letI := setStructure r
    (memF i j).Realize v ↔ r (v i) (v j) := by
  letI := setStructure r
  unfold memF
  exact Language.Formula.realize_rel₂

@[simp] private theorem realize_eqF {n : ℕ} (i j : Fin n) (v : Fin n → S) :
    letI := setStructure r
    (eqF i j).Realize v ↔ v i = v j := by
  letI := setStructure r
  rw [eqF, Language.Formula.realize_equal]
  rfl

@[simp] private theorem realize_valueF {n : ℕ} (g a b : Fin n) (v : Fin n → S) :
    letI := setStructure r
    (valueF g a b).Realize v ↔ GraphValue r (fun p => r p (v g)) (v a) (v b) := by
  letI := setStructure r
  simp only [valueF, opairF, upairF, GraphValue, IsOrderedPair, IsUnorderedPair, realize_memF, realize_eqF,
    Language.Formula.realize_inf, Language.Formula.realize_sup, Language.Formula.realize_iff,
    realize_allHead, realize_exHead, Fin.cons_zero, Fin.cons_succ, or_self]

end FormulaRealization

private def copyImageF : (k : ℕ) → {n : ℕ} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n →
    setLanguage.Formula (Fin n)
  | 0, _, s, t, _, _, f, _ => valueF f s t
  | k + 1, _, s, t, x, e, f, d =>
      allHead ((memF 0 t.succ).iff
        (exHead ((memF 0 d.succ.succ ⊓ valueF e.succ.succ 0 s.succ.succ) ⊓
          ((if k = 0 then valueF e.succ.succ 0 x.succ.succ else ⊤) ⊓
            copyImageF k 0 (Fin.succ 0) x.succ.succ e.succ.succ f.succ.succ d.succ.succ))))

private def copyImage {S : Type u} (r : S → S → Prop) (x e f d : S) :
    ℕ → S → S → Prop
  | 0, s, t => GraphValue r (fun p => r p f) s t
  | k + 1, s, t => ∀ z, r z t ↔ ∃ b, (r b d ∧ GraphValue r (fun p => r p e) b s) ∧
      (if k = 0 then GraphValue r (fun p => r p e) b x else True) ∧
      copyImage r x e f d k b z

private theorem realize_copyImageF {S : Type u} (r : S → S → Prop) (k : ℕ) :
    letI := setStructure r
    ∀ {n : ℕ} (s t x e f d : Fin n) (v : Fin n → S),
      (copyImageF k s t x e f d).Realize v ↔
        copyImage r (v x) (v e) (v f) (v d) k (v s) (v t) := by
  letI := setStructure r
  induction k with
  | zero =>
    intros
    exact realize_valueF r _ _ _ _
  | succ k ih =>
    intro n s t x e f d v
    by_cases hk : k = 0 <;>
      simp [copyImageF, copyImage, hk, ih, realize_memF, realize_valueF,
        Language.Formula.realize_inf, Language.Formula.realize_iff, Language.Formula.realize_top]

private theorem copyImages_exist {S : Type u} {r : S → S → Prop}
    (h : SatisfiesZF r) {d e f x y : S} (hf : IsInjection r (fun p => r p f) d y)
    (k : ℕ) (s : S) (hs : r s d) : ∃! t, copyImage r x e f d k s t := by
  letI := setStructure r
  induction k generalizing s with
  | zero => exact graphValue_unique hf hs
  | succ k ih =>
    let ψ : setLanguage.Formula (Fin 4) :=
      valueF 1 0 2 ⊓ (if k = 0 then valueF 1 0 3 else ⊤)
    obtain ⟨a, ha⟩ := h.separation 3 ψ ![e, s, x] d
    have ha' (b : S) : r b a ↔ (r b d ∧ GraphValue r (fun p => r p e) b s) ∧
        (if k = 0 then GraphValue r (fun p => r p e) b x else True) := by
      rw [ha]
      by_cases hk : k = 0 <;>
        simp [setRealize, ψ, hk, realize_valueF, Language.Formula.realize_inf,
          Language.Formula.realize_top, and_assoc]
    let θ : setLanguage.Formula (Fin 6) := copyImageF k 0 1 2 3 4 5
    have hθ (b t : S) :
        setRealize r θ (Fin.cons b (Fin.cons t ![x, e, f, d])) ↔
          copyImage r x e f d k b t := by
      simpa [setRealize, θ] using
        realize_copyImageF r k 0 1 2 3 4 5 (Fin.cons b (Fin.cons t ![x, e, f, d]))
    obtain ⟨t, ht⟩ := h.replacement 4 θ ![x, e, f, d] a (by
      intro b hb
      simp_rw [hθ]
      exact ih b ((ha' b).1 hb).1.1)
    have ht' : copyImage r x e f d (k + 1) s t := by
      intro z
      simp only [ht, hθ, ha', and_assoc]
    exact ⟨t, ht', fun t' ht'' => h.extensionality t' t fun z => (ht'' z).trans (ht' z).symm⟩

private def zmem : ZFSet.{0} → ZFSet.{0} → Prop := (· ∈ ·)

private theorem zfSet_satisfies : SatisfiesZF zmem where
  extensionality _ _ := ZFSet.ext
  empty := ⟨∅, ZFSet.notMem_empty⟩
  pairing a b := ⟨{a, b}, fun _ => ZFSet.mem_pair⟩
  union a := ⟨ZFSet.sUnion a, fun _ => ZFSet.mem_sUnion⟩
  powerSet a := ⟨a.powerset, fun _ => ZFSet.mem_powerset⟩
  infinity := ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, ZFSet.notMem_empty⟩,
    fun a ha => ⟨insert a a, ZFSet.omega_succ ha, fun _ => ZFSet.mem_insert_iff.trans or_comm⟩⟩
  foundation a ha := by
    obtain ⟨y, hy, hymin⟩ := ZFSet.mem_wf.has_min (fun x => zmem x a) ha
    exact ⟨y, hy, hymin⟩
  separation n φ p a := ⟨a.sep (fun x => setRealize zmem φ (Fin.cons x p)), fun _ => ZFSet.mem_sep⟩
  replacement n φ p a h := by
    classical
    let g (x : ↥a) := (h x.1 x.2).choose
    refine ⟨ZFSet.range (g ∘ (equivShrink ↥a).symm), fun y => ZFSet.mem_range.trans ?_⟩
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ((equivShrink ↥a).symm i).2, (h _ ((equivShrink ↥a).symm i).2).choose_spec.1⟩
    · rintro ⟨x, hx, hy⟩
      refine ⟨equivShrink ↥a ⟨x, hx⟩, ?_⟩
      simpa [Function.comp_def, g] using ((h x hx).choose_spec.2 y hy).symm

private theorem zfSet_opair (a b p : ZFSet.{0}) :
    IsOrderedPair zmem a b p ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hss : s = {a} := ZFSet.ext fun z => (hs z).trans (or_self_iff.trans ZFSet.mem_singleton.symm)
    have htt : t = {a, b} := ZFSet.ext fun z => (ht z).trans ZFSet.mem_pair.symm
    subst s t
    exact ZFSet.ext fun z => (hp z).trans ZFSet.mem_pair.symm
  · rintro rfl
    exact ⟨{a}, {a, b}, fun _ => ZFSet.mem_singleton.trans or_self_iff.symm,
      fun _ => ZFSet.mem_pair, fun _ => ZFSet.mem_pair⟩

private theorem zfSet_injection {a b : ZFSet.{0}} (g : ↥a ↪ ↥b) :
    ∃ f, IsInjection zmem (fun p => zmem p f) a b := by
  let f := ZFSet.pairSep (fun x y => ∃ h : x ∈ a, (g ⟨x, h⟩).1 = y) a b
  have hf (p : ZFSet.{0}) : p ∈ f ↔ ∃ x : ↥a, p = ZFSet.pair x.1 (g x).1 := by
    rw [ZFSet.mem_pairSep]
    constructor
    · rintro ⟨x, hx, y, hy, rfl, hx', rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, (g x).1, (g x).2, rfl, x.2, rfl⟩
  have hv (x y : ZFSet.{0}) :
      GraphValue zmem (fun p => zmem p f) x y ↔ ∃ h : x ∈ a, (g ⟨x, h⟩).1 = y := by
    constructor
    · rintro ⟨p, hp, hpair⟩
      obtain ⟨x', hpp⟩ := (hf p).1 hp
      obtain ⟨hx, hy⟩ := ZFSet.pair_inj.1 (((zfSet_opair _ _ _).1 hpair).symm.trans hpp)
      subst x
      exact ⟨x'.2, hy.symm⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨_, (hf _).2 ⟨⟨x, hx⟩, rfl⟩, (zfSet_opair _ _ _).2 rfl⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hpp⟩ := (hf p).1 hp
    exact ⟨x.1, (g x).1, x.2, (g x).2, (zfSet_opair _ _ _).2 hpp⟩
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).1, ⟨(g ⟨x, hx⟩).2, (hv _ _).2 ⟨hx, rfl⟩⟩, ?_⟩
    intro y hy
    obtain ⟨hx', he⟩ := (hv x y).1 hy.2
    exact he.symm
  · intro x x' y hx hx'
    obtain ⟨hx, he⟩ := (hv x y).1 hx
    obtain ⟨hx', he'⟩ := (hv x' y).1 hx'
    exact congrArg Subtype.val (g.injective (Subtype.ext (he.trans he'.symm)))

private theorem zfSet_omega : IsOmega zmem ZFSet.omega := by
  refine ⟨⟨⟨∅, ZFSet.omega_zero, ZFSet.notMem_empty⟩,
    fun a ha => ⟨insert a a, ZFSet.omega_succ ha, fun _ => ZFSet.mem_insert_iff.trans or_comm⟩⟩, ?_⟩
  intro a ha z hz
  have hj (n : ℕ) : zmem (ZFSet.mk (PSet.ofNat n)) a := by
    induction n with
    | zero =>
      obtain ⟨w, hw, hwe⟩ := ha.1
      have he : w = ∅ := (ZFSet.eq_empty w).2 hwe
      rw [he] at hw
      exact hw
    | succ n ih =>
      obtain ⟨w, hw, hws⟩ := ha.2 _ ih
      have he : w = insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) :=
        ZFSet.ext fun t => (hws t).trans (or_comm.trans ZFSet.mem_insert_iff.symm)
      rw [he] at hw
      exact hw
  induction z using Quotient.inductionOn with
  | _ z =>
    obtain ⟨⟨n⟩, he⟩ := hz
    change zmem (ZFSet.mk z) a
    rw [ZFSet.sound he]
    exact hj n

private theorem zfSet_nat_mem {n : ℕ} {x : ZFSet.{0}} :
    x ∈ ZFSet.mk (PSet.ofNat n) ↔ ∃ i : Fin n, ZFSet.mk (PSet.ofNat i) = x := by
  induction n with
  | zero =>
    change x ∈ (∅ : ZFSet) ↔ _
    simp
  | succ n ih =>
    change x ∈ insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) ↔ _
    rw [ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨Fin.last n, rfl⟩
      · exact ⟨i.castSucc, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases (fun he => Or.inl he.symm) (fun j he => Or.inr ⟨j, he⟩) i hi

private theorem zfSet_nat_injective :
    Function.Injective (fun n : ℕ => ZFSet.mk (PSet.ofNat.{0} n)) := by
  intro a b he
  change ZFSet.mk (PSet.ofNat.{0} a) = ZFSet.mk (PSet.ofNat b) at he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have hm : ZFSet.mk (PSet.ofNat a) ∈ ZFSet.mk (PSet.ofNat b) := zfSet_nat_mem.2 ⟨⟨a, hl⟩, rfl⟩
    rw [he] at hm
    exact ZFSet.mem_irrefl _ hm
  · have hm : ZFSet.mk (PSet.ofNat b) ∈ ZFSet.mk (PSet.ofNat a) := zfSet_nat_mem.2 ⟨⟨b, hl⟩, rfl⟩
    rw [he] at hm
    exact ZFSet.mem_irrefl _ hm

private theorem zfSet_tarski_infinite {x : ZFSet.{0}} (h : IsTarskiInfinite zmem x) :
    Infinite ↥x := by
  classical
  by_contra hx
  haveI : Finite ↥x := not_infinite_iff_finite.1 hx
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ↥x
  let α := ZFSet.mk (PSet.ofNat.{0} n)
  let g : Fin n ↪ ↥α := ⟨fun i => ⟨ZFSet.mk (PSet.ofNat i), zfSet_nat_mem.2 ⟨i, rfl⟩⟩,
    fun _ _ he => Fin.ext (zfSet_nat_injective (congrArg Subtype.val he))⟩
  obtain ⟨f, hf⟩ := zfSet_injection (eqv.toEmbedding.trans g)
  have hα : α ∈ ZFSet.omega := ⟨⟨n⟩, PSet.Equiv.rfl⟩
  exact h ⟨ZFSet.omega, α, f, zfSet_omega, hα, hf⟩

private theorem zfSet_countable_injection {d : ZFSet.{0}} [Countable ↥d] (y : ZFSet.{0})
    (hy : IsTarskiInfinite zmem y) : ∃ f, IsInjection zmem (fun p => zmem p f) d y := by
  haveI : Infinite ↥y := zfSet_tarski_infinite hy
  obtain ⟨f, hf⟩ := exists_injective_nat ↥d
  exact zfSet_injection ((⟨f, hf⟩ : ↥d ↪ ℕ).trans (Infinite.natEmbedding ↥y))

open Filter

private abbrev Ultra (A : Type*) := (hyperfilter ℕ).toFilter.Product (fun _ : ℕ => A)

private noncomputable def ultraRep {A : Type*} (a : Ultra A) : ℕ → A :=
  Quotient.out a

private theorem ultraRep_spec {A : Type*} (a : Ultra A) :
    ((ultraRep a : ℕ → A) : Ultra A) = a :=
  Quotient.out_eq a

private theorem ultraRealize {L : Language} {A : Type*} [L.Structure A] [Nonempty A]
    {α : Type*} (φ : L.Formula α) (a : α → ℕ → A) :
    (φ.Realize (fun i => (a i : Ultra A))) ↔
      ∀ᶠ j in hyperfilter ℕ, φ.Realize (fun i => a i j) :=
  Language.Ultraproduct.realize_formula_cast φ a

private def agree {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b

private theorem ultraForth {L : Language} [Countable L.Symbols] {A B : Type*}
    [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B] {n : ℕ}
    {a : Fin n → Ultra A} {b : Fin n → Ultra B} (h : agree (L := L) a b) (x : Ultra A) :
    ∃ y : Ultra B, agree (L := L) (Fin.cons x a) (Fin.cons y b) := by
  classical
  letI : Nonempty (L.Formula (Fin (n + 1))) := ⟨⊤⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (L.Formula (Fin (n + 1)))
  let ψ (j : ℕ) := if (enum j).Realize (Fin.cons x a) then enum j else (enum j).not
  have hψ (j : ℕ) : (ψ j).Realize (Fin.cons x a) := by
    by_cases hj : (enum j).Realize (Fin.cons x a) <;>
      simp [ψ, hj, Language.Formula.realize_not]
  let P (i m : ℕ) := ∃ y : B, ∀ j : Fin m, (ψ j).Realize
    (Fin.cons y (fun k => ultraRep (b k) i))
  have hP (m : ℕ) : ∀ᶠ i in hyperfilter ℕ, P i m := by
    let χ := Language.Formula.iInf (fun j : Fin m => ψ j)
    have hx : (exHead χ).Realize a := (realize_exHead ..).2
      ⟨x, Language.Formula.realize_iInf.2 fun j => hψ j⟩
    have hb := (h (exHead χ)).1 hx
    have hb' : @Language.Formula.Realize L (Ultra B) Language.Ultraproduct.structure _
        (exHead χ) (fun j => (ultraRep (b j) : Ultra B)) := by
      simpa only [ultraRep_spec] using hb
    filter_upwards [(ultraRealize (exHead χ) (fun j => ultraRep (b j))).1 hb'] with i hi
    obtain ⟨y, hy⟩ := (realize_exHead ..).1 hi
    exact ⟨y, Language.Formula.realize_iInf.1 hy⟩
  -- At coordinate i, realize the longest available prefix of length at most i.
  let k (i : ℕ) := Nat.findGreatest (P i) i
  have hk (i : ℕ) : P i (k i) := Nat.findGreatest_spec (Nat.zero_le i)
    ⟨Classical.choice inferInstance, fun j => j.elim0⟩
  let ys (i : ℕ) := (hk i).choose
  refine ⟨(ys : Ultra B), ?_⟩
  have hys (j : ℕ) : @Language.Formula.Realize L (Ultra B) Language.Ultraproduct.structure _
      (ψ j) (Fin.cons (ys : Ultra B) b) := by
    let f : Fin (n + 1) → ℕ → B := Fin.cons ys (fun j => ultraRep (b j))
    have hcons : (fun i => (f i : Ultra B)) = Fin.cons (ys : Ultra B) b := by
      funext i
      refine Fin.cases rfl (fun i => ?_) i
      change (ultraRep (b i) : Ultra B) = b i
      exact ultraRep_spec (b i)
    refine hcons ▸ (ultraRealize (ψ j) f).2 ?_
    have htail : ∀ᶠ i in hyperfilter ℕ, j + 1 ≤ i :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop (j + 1))
    filter_upwards [hP (j + 1), htail] with i hi hji
    have hj : j < k i := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_findGreatest hji hi)
    have hcons' : (fun l => f l i) = Fin.cons (ys i) (fun l => ultraRep (b l) i) := by
      funext l
      refine Fin.cases rfl (fun _ => rfl) l
    rw [hcons']
    exact (hk i).choose_spec ⟨j, hj⟩
  intro φ
  obtain ⟨j, rfl⟩ := henum φ
  by_cases hj : (enum j).Realize (Fin.cons x a)
  · simpa [ψ, hj] using hys j
  · simpa [ψ, hj, Language.Formula.realize_not] using hys j


private theorem agree_empty {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]
    (h : A ≅[L] B) : agree (L := L) (n := 0) (A := A) (B := B) Fin.elim0 Fin.elim0 := by
  intro φ
  have hφ := (Language.elementarilyEquivalent_iff.1 h) (φ.relabel Fin.elim0)
  simp only [Language.Sentence.Realize, Language.Formula.realize_relabel] at hφ
  convert hφ using 2 <;> funext i <;> exact i.elim0

private theorem backForth {A B : Type*} {rA : A → A → Prop} {rB : B → B → Prop}
    [Nonempty A] [Nonempty B] [Countable A] [Countable B] :
    letI := setStructure rA
    letI := setStructure rB
    (h0 : agree (L := setLanguage) (n := 0) (A := A) (B := B) Fin.elim0 Fin.elim0) →
    (hL : ∀ {n} (a : Fin n → A) (b : Fin n → B), agree (L := setLanguage) a b →
      ∀ x, ∃ y, agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b)) →
    (hR : ∀ {n} (a : Fin n → A) (b : Fin n → B), agree (L := setLanguage) a b →
      ∀ y, ∃ x, agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b)) →
    ∃ e : A ≃ B, ∀ x y, rA x y ↔ rB (e x) (e y) := by
  letI := setStructure rA
  letI := setStructure rB
  intro h0 hL hR
  classical
  obtain ⟨p, hp⟩ := exists_surjective_nat A
  obtain ⟨q, hq⟩ := exists_surjective_nat B
  let step (n : ℕ) (v : {v : (Fin (2*n) → A) × (Fin (2*n) → B) //
      agree (L := setLanguage) v.1 v.2}) :
      {v : (Fin (2*(n+1)) → A) × (Fin (2*(n+1)) → B) // agree (L := setLanguage) v.1 v.2} :=
    let hy := hL v.1.1 v.1.2 v.2 (p n)
    let hx := hR (Fin.cons (p n) v.1.1) (Fin.cons hy.choose v.1.2) hy.choose_spec (q n)
    ⟨(Fin.cons hx.choose (Fin.cons (p n) v.1.1),
      Fin.cons (q n) (Fin.cons hy.choose v.1.2)), hx.choose_spec⟩
  let seq : (n : ℕ) → {v : (Fin (2*n) → A) × (Fin (2*n) → B) //
      agree (L := setLanguage) v.1 v.2} := fun n =>
    Nat.rec ⟨(Fin.elim0, Fin.elim0), h0⟩ step n
  let R (n : ℕ) (x : A) (y : B) := ∃ i, (seq n).1.1 i = x ∧ (seq n).1.2 i = y
  have mono_step {n x y} : R n x y → R (n+1) x y := by
    rintro ⟨i, h1, h2⟩
    refine ⟨i.succ.succ, ?_, ?_⟩
    · simpa only [seq, step, Fin.cons_succ] using h1
    · simpa only [seq, step, Fin.cons_succ] using h2
  have mono {n m x y} (h : n ≤ m) : R n x y → R m x y := by
    intro hxy
    induction h with
    | refl => exact hxy
    | step _ ih => exact mono_step ih
  let G (x : A) (y : B) := ∃ n, R n x y
  have compatible {x x' y y'} (h : G x y) (h' : G x' y') :
      (x = x' ↔ y = y') ∧ (rA x x' ↔ rB y y') := by
    obtain ⟨n, hn⟩ := h
    obtain ⟨m, hm⟩ := h'
    obtain ⟨i, hi, hi'⟩ := mono (le_max_left n m) hn
    obtain ⟨j, hj, hj'⟩ := mono (le_max_right n m) hm
    constructor
    · simpa only [realize_eqF, hi, hi', hj, hj'] using (seq (max n m)).2 (eqF i j)
    · simpa only [realize_memF, hi, hi', hj, hj'] using (seq (max n m)).2 (memF i j)
  have total (x : A) : ∃ y, G x y := by
    obtain ⟨n, rfl⟩ := hp x
    refine ⟨_, n+1, (Fin.succ 0), ?_, rfl⟩
    simp [seq, step, Fin.cons_succ]
  have onto (y : B) : ∃ x, G x y := by
    obtain ⟨n, rfl⟩ := hq y
    exact ⟨_, n+1, 0, rfl, rfl⟩
  let e : A → B := fun x => (total x).choose
  have he (x) : G x (e x) := (total x).choose_spec
  have hbij : Function.Bijective e := by
    constructor
    · intro x y hxy
      exact (compatible (he x) (he y)).1.2 hxy
    · intro y
      obtain ⟨x, hx⟩ := onto y
      exact ⟨x, (compatible (he x) hx).1.1 rfl⟩
  exact ⟨Equiv.ofBijective e hbij, fun x y => (compatible (he x) (he y)).2⟩


open Cardinal in
private theorem countableElementary {L : Language} [Countable L.Symbols] {A : Type*}
    [L.Structure A] [Infinite A] (s : Set A) (hs : s.Countable) :
    ∃ N : L.ElementarySubstructure A, s ⊆ N ∧ Countable N := by
  have hc : L.card ≤ ℵ₀ := mk_le_aleph0_iff.2 inferInstance
  obtain ⟨N, hN, hcard⟩ := L.exists_elementarySubstructure_card_eq s (ℵ₀ : Cardinal.{0}) le_rfl
    (by simpa using hs.le_aleph0) (by simpa using hc)
    (by simpa using (aleph0_le_mk A))
  exact ⟨N, hN, mk_le_aleph0_iff.1 (by simpa using hcard.le)⟩

private instance : Countable setLanguage.Symbols := by
  haveI (n : ℕ) : Subsingleton (SetRelation n) := ⟨by intro a b; cases a; cases b; rfl⟩
  change Countable ((Σ n, Empty) ⊕ (Σ n, SetRelation n))
  infer_instance

private def modelMem (A : Type*) [setLanguage.Structure A] (x y : A) : Prop :=
  @Language.Structure.RelMap setLanguage A _ 2 SetRelation.mem (Fin.cons x (Fin.cons y Fin.elim0))

private theorem setStructure_modelMem (A : Type*) [i : setLanguage.Structure A] :
    setStructure (modelMem A) = i := by
  cases i with
  | mk fs rs =>
    apply Language.Structure.ext
    · funext n f
      exact f.elim
    · funext n r
      cases r
      funext v
      change rs SetRelation.mem (Fin.cons (v 0) (Fin.cons (v 1) Fin.elim0)) = rs SetRelation.mem v
      congr 1
      funext j
      fin_cases j <;> rfl

private theorem modelMem_realize (A : Type*) [i : setLanguage.Structure A] {n : ℕ}
    (a b : Fin n) (v : Fin n → A) :
    (memF a b).Realize v ↔ modelMem A (v a) (v b) := by
  have he := congrArg (fun j => @Language.Formula.Realize setLanguage A j _ (memF a b) v)
    (@setStructure_modelMem A i)
  exact he.symm.to_iff.trans (@realize_memF A (modelMem A) n a b v)

private theorem baseCopy :
    ∃ (d e : ZFSet.{0}) (p : d.Nonempty),
      (letI := setStructure zmem
       letI := setStructure (fun a b : ↥d => GraphValue zmem (fun p => zmem p e) a.1 b.1)
       ZFSet.{0} ≅[setLanguage] ↥d) ∧
      ∀ y, IsTarskiInfinite zmem y → ∃ f, IsInjection zmem (fun p => zmem p f) d y := by
  classical
  letI := setStructure zmem
  haveI : Infinite ZFSet.{0} := Infinite.of_injective _ zfSet_nat_injective
  obtain ⟨N, hseed, hN⟩ := countableElementary (L := setLanguage) ({∅} : Set ZFSet.{0}) (Set.countable_singleton _)
  letI : Countable N := hN
  obtain ⟨enum, henum⟩ := exists_injective_nat N
  let g (x : N) := ZFSet.mk (PSet.ofNat.{0} (enum x))
  have hg : Function.Injective g := zfSet_nat_injective.comp henum
  let d := ZFSet.range (g ∘ (equivShrink.{0} N).symm)
  have hd (x : ZFSet.{0}) : x ∈ d ↔ ∃ a : N, g a = x := by
    change x ∈ ZFSet.range (g ∘ (equivShrink.{0} N).symm) ↔ _
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨i, h⟩
      exact ⟨(equivShrink.{0} N).symm i, h⟩
    · rintro ⟨a, rfl⟩
      exact ⟨equivShrink.{0} N a, by simp [Function.comp_def]⟩
  let c : N ≃ ↥d := Equiv.ofBijective (fun x => (⟨g x, (hd _).2 ⟨x, rfl⟩⟩ : ↥d))
    ⟨fun _ _ h => hg (congrArg Subtype.val h), fun x => by
      obtain ⟨a, ha⟩ := (hd _).1 x.2
      exact ⟨a, Subtype.ext ha⟩⟩
  let R (x y : ZFSet.{0}) := ∃ (hx : x ∈ d) (hy : y ∈ d),
    zmem (c.symm ⟨x, hx⟩).1 (c.symm ⟨y, hy⟩).1
  let e := ZFSet.pairSep R d d
  have he (x y : ↥d) : GraphValue zmem (fun p => zmem p e) x.1 y.1 ↔
      zmem (c.symm x).1 (c.symm y).1 := by
    constructor
    · rintro ⟨p, hp, hp'⟩
      obtain rfl := (zfSet_opair _ _ _).1 hp'
      obtain ⟨a, _, b, _, hab, ha, hb, h⟩ := ZFSet.mem_pairSep.1 hp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hab
      exact h
    · intro h
      exact ⟨_, ZFSet.mem_pairSep.2 ⟨x.1, x.2, y.1, y.2, rfl, x.2, y.2, h⟩,
        (zfSet_opair _ _ _).2 rfl⟩
  haveI : Countable ↥d := Countable.of_equiv N c
  let x : N := ⟨∅, hseed rfl⟩
  refine ⟨d, e, ⟨(c x).1, (c x).2⟩, ?_, zfSet_countable_injection⟩
  letI := setStructure (fun a b : ↥d => GraphValue zmem (fun p => zmem p e) a.1 b.1)
  let ce : N ≃[setLanguage] ↥d :=
    { toEquiv := c
      map_fun' := fun f => f.elim
      map_rel' := by
        intro n rel v
        cases rel
        change GraphValue zmem (fun p => zmem p e) (c (v 0)).1 (c (v 1)).1 ↔
          zmem (v 0).1 (v 1).1
        simp [he] }
  exact N.subtype.elementarilyEquivalent.symm.trans ce.toElementaryEmbedding.elementarilyEquivalent

private theorem ultra_elementarilyEquivalent {L : Language} (A : Type*) [L.Structure A]
    [Nonempty A] : Ultra A ≅[L] A := by
  apply Language.elementarilyEquivalent_iff.2
  intro φ
  exact (Language.Ultraproduct.sentence_realize (u := hyperfilter ℕ) (M := fun _ : ℕ => A) φ).trans
    eventually_const

private theorem modelMem_ultra {A : Type*} [setLanguage.Structure A] [Nonempty A]
    (a b : ℕ → A) :
    modelMem (Ultra A) (a : Ultra A) (b : Ultra A) ↔
      ∀ᶠ i in hyperfilter ℕ, modelMem A (a i) (b i) := by
  let v : Fin 2 → ℕ → A := Fin.cons a (Fin.cons b Fin.elim0)
  have hh := (ultraRealize (memF 0 (Fin.succ 0)) v)
  simp only [modelMem_realize] at hh
  exact hh

private theorem ultra_copy {A : Type u} [setLanguage.Structure A] [Nonempty A]
    (d e : A) [Nonempty {a : A // modelMem A a d}] :
    letI := setStructure (fun a b : {a : A // modelMem A a d} =>
      GraphValue (modelMem A) (fun p => modelMem A p e) a.1 b.1)
    ∃ c : Ultra {a : A // modelMem A a d} ≃
        {a : Ultra A // modelMem (Ultra A) a ((fun _ : ℕ => d) : Ultra A)},
      ∀ a b, modelMem _ a b ↔
        GraphValue (modelMem (Ultra A)) (fun p => modelMem (Ultra A) p ((fun _ : ℕ => e) : Ultra A))
          (c a).1 (c b).1 := by
  let D := {a : A // modelMem A a d}
  let d' : Ultra A := (fun _ : ℕ => d)
  let e' : Ultra A := (fun _ : ℕ => e)
  letI := setStructure (fun a b : D => GraphValue (modelMem A) (fun p => modelMem A p e) a.1 b.1)
  classical
  let f (a : Ultra D) : {x : Ultra A // modelMem (Ultra A) x d'} :=
    ⟨((fun i => (ultraRep a i).1) : Ultra A),
      (modelMem_ultra _ (fun _ => d)).2 (Eventually.of_forall fun i => (ultraRep a i).2)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      have hh := Quotient.exact (congrArg Subtype.val he)
      change ∀ᶠ i in hyperfilter ℕ, (ultraRep a i).1 = (ultraRep b i).1 at hh
      rw [← ultraRep_spec a, ← ultraRep_spec b]
      exact Quotient.sound (hh.mono fun _ => Subtype.ext)
    · rintro ⟨x, hx⟩
      let g (i : ℕ) : D := if hi : modelMem A (ultraRep x i) d then
        ⟨ultraRep x i, hi⟩ else Classical.choice inferInstance
      refine ⟨(g : Ultra D), Subtype.ext ?_⟩
      have hx' : ∀ᶠ i in hyperfilter ℕ, modelMem A (ultraRep x i) d :=
        (modelMem_ultra _ (fun _ => d)).1 ((ultraRep_spec x).symm ▸ hx)
      have hg := Quotient.exact (ultraRep_spec (g : Ultra D))
      change ∀ᶠ i in hyperfilter ℕ, ultraRep (g : Ultra D) i = g i at hg
      have hh : (f (g : Ultra D)).1 = (ultraRep x : Ultra A) := Quotient.sound (by
        change ∀ᶠ i in hyperfilter ℕ, (ultraRep (g : Ultra D) i).1 = ultraRep x i
        filter_upwards [hx', hg] with i hi hgi
        simp [hgi, g, hi])
      exact Eq.trans hh (ultraRep_spec x)
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  intro a b
  have hab : modelMem (Ultra D) a b ↔ ∀ᶠ i in hyperfilter ℕ,
      GraphValue (modelMem A) (fun p => modelMem A p e) (ultraRep a i).1 (ultraRep b i).1 := by
    have hd (x y : D) : modelMem D x y ↔
        GraphValue (modelMem A) (fun p => modelMem A p e) x.1 y.1 := Iff.rfl
    have hh := modelMem_ultra (A := D) (ultraRep a) (ultraRep b)
    simp only [ultraRep_spec, hd] at hh
    exact hh
  refine hab.trans ?_
  let v : Fin 3 → ℕ → A :=
    Fin.cons (fun _ => e) (Fin.cons (fun i => (ultraRep a i).1) (Fin.cons (fun i => (ultraRep b i).1) Fin.elim0))
  have hv := ultraRealize (valueF 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))) v
  have hr {T : Type u} [i : setLanguage.Structure T] (w : Fin 3 → T) :
      (valueF 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))).Realize w ↔
        GraphValue (modelMem T) (fun p => modelMem T p (w 0)) (w (Fin.succ 0))
          (w (Fin.succ (Fin.succ 0))) := by
    have he := congrArg (fun j => @Language.Formula.Realize setLanguage T j _
      (valueF 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))) w) (@setStructure_modelMem T i)
    exact he.symm.to_iff.trans
      (@realize_valueF T (modelMem T) 3 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) w)
  have hvU := @hr (Ultra A) Language.Ultraproduct.structure (fun i => (v i : Ultra A))
  refine Iff.trans (Filter.eventually_congr (Eventually.of_forall fun j => ?_)) (hv.symm.trans hvU)
  exact (@hr A _ (fun i => v i j)).symm

private def universalClosure {n : ℕ} (φ : setLanguage.Formula (Fin n)) :
    setLanguage.Sentence := (Language.BoundedFormula.relabel Sum.inr φ).alls

private theorem realize_universalClosure {T : Type*} (r : T → T → Prop)
    {n : ℕ} (φ : setLanguage.Formula (Fin n)) :
    (letI := setStructure r; T ⊨ universalClosure φ) ↔ ∀ v, setRealize r φ v := by
  letI := setStructure r
  change ((Language.BoundedFormula.relabel Sum.inr φ).alls).Realize
    (default : Empty → T) ↔ _
  rw [Language.BoundedFormula.realize_alls]
  exact forall_congr' fun v => Language.Formula.realize_relabel_sumInr φ

private theorem allRealize_transfer {A B : Type*} {rA : A → A → Prop} {rB : B → B → Prop}
    (h : letI := setStructure rA; letI := setStructure rB; A ≅[setLanguage] B)
    {n : ℕ} (φ : setLanguage.Formula (Fin n))
    (ha : ∀ v, setRealize rA φ v) : ∀ v, setRealize rB φ v := by
  letI := setStructure rA
  letI := setStructure rB
  exact (realize_universalClosure rB φ).1 ((Language.elementarilyEquivalent_iff.1 h _).1
    ((realize_universalClosure rA φ).2 ha))

private def subsetF {n : ℕ} (a b : Fin n) : setLanguage.Formula (Fin n) :=
  allHead (memF 0 a.succ ⟹ memF 0 b.succ)

private def emptyF {n : ℕ} (a : Fin n) : setLanguage.Formula (Fin n) :=
  allHead (memF 0 a.succ).not

private def successorF {n : ℕ} (a b : Fin n) : setLanguage.Formula (Fin n) :=
  allHead ((memF 0 b.succ).iff (memF 0 a.succ ⊔ eqF 0 a.succ))

private def inductiveF {n : ℕ} (a : Fin n) : setLanguage.Formula (Fin n) :=
  exHead (memF 0 a.succ ⊓ emptyF 0) ⊓
    allHead (memF 0 a.succ ⟹ exHead (memF 0 a.succ.succ ⊓ successorF (Fin.succ 0) 0))

private def omegaF {n : ℕ} (a : Fin n) : setLanguage.Formula (Fin n) :=
  inductiveF a ⊓ allHead (inductiveF 0 ⟹ subsetF a.succ 0)

private def uniqueHead {n : ℕ} (φ : setLanguage.Formula (Fin (n + 1))) :
    setLanguage.Formula (Fin n) :=
  exHead (φ ⊓ allHead ((φ.relabel (Fin.cases 0 (fun j => j.succ.succ))) ⟹
    eqF 0 (Fin.succ 0)))

@[simp] private theorem realize_uniqueHead {S : Type u} (r : S → S → Prop) {n : ℕ} (φ : setLanguage.Formula (Fin (n + 1)))
    (v : Fin n → S) : letI := setStructure r; (uniqueHead φ).Realize v ↔ ∃! x, φ.Realize (Fin.cons x v) := by
  letI := setStructure r
  rw [uniqueHead, realize_exHead]
  apply exists_congr
  intro x
  rw [Language.Formula.realize_inf, realize_allHead]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  simp only [Language.Formula.realize_imp, Language.Formula.realize_relabel, realize_eqF,
    Fin.cons_zero, Fin.cons_succ]
  have he : (Fin.cons y (Fin.cons x v) ∘ Fin.cases 0 (fun j => j.succ.succ)) = Fin.cons y v := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  rw [he]

private def injectionF {n : ℕ} (g x y : Fin n) : setLanguage.Formula (Fin n) :=
  allHead (memF 0 g.succ ⟹ exHead (exHead
    (memF 0 x.succ.succ.succ ⊓ memF (Fin.succ 0) y.succ.succ.succ ⊓
      opairF 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))))) ⊓
  allHead (memF 0 x.succ ⟹ uniqueHead (memF 0 y.succ.succ ⊓
    valueF g.succ.succ (Fin.succ 0) 0)) ⊓
  allHead (allHead (allHead
    (valueF g.succ.succ.succ 0 (Fin.succ (Fin.succ 0)) ⟹
     valueF g.succ.succ.succ (Fin.succ 0) (Fin.succ (Fin.succ 0)) ⟹ eqF 0 (Fin.succ 0))))

private def tarskiF {n : ℕ} (x : Fin n) : setLanguage.Formula (Fin n) :=
  (exHead (exHead (exHead (omegaF (Fin.succ (Fin.succ 0)) ⊓
    memF (Fin.succ 0) (Fin.succ (Fin.succ 0)) ⊓ injectionF 0 x.succ.succ.succ (Fin.succ 0))))).not

section TransferRealization

variable {S : Type u} (r : S → S → Prop)

@[simp] private theorem realize_upairF {n : ℕ} (a b p : Fin n) (v : Fin n → S) : letI := setStructure r
      (upairF a b p).Realize v ↔ IsUnorderedPair r (v a) (v b) (v p) := by
  letI := setStructure r
  simp [upairF, IsUnorderedPair]

@[simp] private theorem realize_opairF {n : ℕ} (a b p : Fin n) (v : Fin n → S) : letI := setStructure r
      (opairF a b p).Realize v ↔ IsOrderedPair r (v a) (v b) (v p) := by
  letI := setStructure r
  simp only [opairF, realize_exHead, Language.Formula.realize_inf, realize_upairF,
    Fin.cons_zero, Fin.cons_succ, IsOrderedPair]

@[simp] private theorem realize_model_defs {n : ℕ} (a b g : Fin n) (v : Fin n → S) : letI := setStructure r
      ((subsetF a b).Realize v ↔ IsSubset r (v a) (v b)) ∧
    ((emptyF a).Realize v ↔ IsEmptySet r (v a)) ∧
    ((successorF a b).Realize v ↔ IsSuccessor r (v a) (v b)) := by
  letI := setStructure r
  simp [subsetF, emptyF, successorF, IsSubset, IsEmptySet, IsSuccessor]

@[simp] private theorem realize_subsetF {n : ℕ} (a b : Fin n) (v : Fin n → S) : letI := setStructure r
      (subsetF a b).Realize v ↔ IsSubset r (v a) (v b) :=
  (realize_model_defs r a b a v).1

@[simp] private theorem realize_emptyF {n : ℕ} (a : Fin n) (v : Fin n → S) : letI := setStructure r
      (emptyF a).Realize v ↔ IsEmptySet r (v a) :=
  (realize_model_defs r a a a v).2.1

@[simp] private theorem realize_successorF {n : ℕ} (a b : Fin n) (v : Fin n → S) : letI := setStructure r
      (successorF a b).Realize v ↔ IsSuccessor r (v a) (v b) :=
  (realize_model_defs r a b a v).2.2

@[simp] private theorem realize_inductiveF {n : ℕ} (a : Fin n) (v : Fin n → S) : letI := setStructure r
      (inductiveF a).Realize v ↔ IsInductive r (v a) := by
  letI := setStructure r
  simp only [inductiveF, realize_exHead, realize_allHead, Language.Formula.realize_inf,
    Language.Formula.realize_imp, realize_emptyF, realize_successorF, realize_memF,
    Fin.cons_zero, Fin.cons_succ, IsInductive]

@[simp] private theorem realize_omegaF {n : ℕ} (a : Fin n) (v : Fin n → S) : letI := setStructure r
      (omegaF a).Realize v ↔ IsOmega r (v a) := by
  letI := setStructure r
  simp [omegaF, IsOmega]

@[simp] private theorem realize_injectionF {n : ℕ} (g a b : Fin n) (v : Fin n → S) : letI := setStructure r
      (injectionF g a b).Realize v ↔ IsInjection r (fun p => r p (v g)) (v a) (v b) := by
  letI := setStructure r
  simp only [injectionF, IsInjection, realize_allHead, realize_exHead, realize_uniqueHead,
    Language.Formula.realize_inf, Language.Formula.realize_imp, realize_memF,
    realize_opairF, realize_valueF, realize_eqF, Fin.cons_zero, Fin.cons_succ]
  grind

@[simp] private theorem realize_tarskiF {n : ℕ} (a : Fin n) (v : Fin n → S) : letI := setStructure r
      (tarskiF a).Realize v ↔ IsTarskiInfinite r (v a) := by
  letI := setStructure r
  simp only [tarskiF, IsTarskiInfinite, Language.Formula.realize_not, realize_exHead,
    Language.Formula.realize_inf, realize_omegaF, realize_memF, realize_injectionF,
    Fin.cons_zero, Fin.cons_succ, and_assoc]

end TransferRealization

private def separationAxiomF {n : ℕ} (ψ : setLanguage.Formula (Fin (n+1))) :
    setLanguage.Formula (Fin (n+1)) := exHead (allHead
      ((memF 0 (Fin.succ 0)).iff
        (memF 0 (Fin.succ (Fin.succ 0)) ⊓ ψ.relabel (Fin.cons 0 (fun i => i.succ.succ.succ)))))

private theorem realize_separationAxiomF {T : Type*} (r : T → T → Prop) {n : ℕ}
    (ψ : setLanguage.Formula (Fin (n+1))) (v : Fin (n+1) → T) :
    setRealize r (separationAxiomF ψ) v ↔ ∃ b, ∀ x, r x b ↔ r x (v 0) ∧ setRealize r ψ (Fin.cons x (v ∘ Fin.succ)) := by
  simp only [setRealize, separationAxiomF, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons]
  rfl


private def replacementAxiomF {n : ℕ} (ψ : setLanguage.Formula (Fin (n+2))) :
    setLanguage.Formula (Fin (n+1)) :=
      (allHead (memF 0 (Fin.succ 0) ⟹ uniqueHead
        (ψ.relabel (Fin.cons (Fin.succ 0) (Fin.cons 0 (fun i => i.succ.succ.succ)))))) ⟹
      exHead (allHead ((memF 0 (Fin.succ 0)).iff
        (exHead (memF 0 (Fin.succ (Fin.succ (Fin.succ 0))) ⊓
          ψ.relabel (Fin.cons 0 (Fin.cons (Fin.succ 0) (fun i => i.succ.succ.succ.succ)))))))

private theorem realize_replacementAxiomF {T : Type*} (r : T → T → Prop) {n : ℕ}
    (ψ : setLanguage.Formula (Fin (n+2))) (v : Fin (n+1) → T) :
    setRealize r (replacementAxiomF ψ) v ↔ ((∀ x, r x (v 0) → ∃! y, setRealize r ψ (Fin.cons x (Fin.cons y (v ∘ Fin.succ)))) →
      ∃ b, ∀ y, r y b ↔ ∃ x, r x (v 0) ∧
        setRealize r ψ (Fin.cons x (Fin.cons y (v ∘ Fin.succ)))) := by
  simp only [setRealize, replacementAxiomF, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons]
  rfl

private theorem zf_transfer {A B : Type*} {rA : A → A → Prop} {rB : B → B → Prop}
    (h : letI := setStructure rA; letI := setStructure rB; A ≅[setLanguage] B)
    (hA : SatisfiesZF rA) : SatisfiesZF rB where
  extensionality a b := by
    let φ : setLanguage.Formula (Fin 2) :=
      allHead ((memF 0 (Fin.succ 0)).iff (memF 0 (Fin.succ (Fin.succ 0)))) ⟹ eqF 0 (Fin.succ 0)
    have hr := allRealize_transfer h φ (fun v => by
      simpa only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] using (hA.extensionality (v 0) (v (Fin.succ 0))))
    simp only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] at hr
    simpa using hr ![a,b]
  empty := by
    have hr := allRealize_transfer h (exHead (emptyF 0) : setLanguage.Formula (Fin 0))
      (fun _ => by simpa [setRealize] using hA.empty)
    simpa [setRealize] using hr Fin.elim0
  pairing a b := by
    let φ : setLanguage.Formula (Fin 2) := exHead (upairF (Fin.succ 0) (Fin.succ (Fin.succ 0)) 0)
    have hr := allRealize_transfer h φ (fun v => by
      simpa only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] using hA.pairing (v 0) (v (Fin.succ 0)))
    simp only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] at hr
    simpa using hr ![a,b]
  union a := by
    let φ : setLanguage.Formula (Fin 1) := exHead (allHead
      ((memF 0 (Fin.succ 0)).iff (exHead (memF 0 (Fin.succ (Fin.succ (Fin.succ 0))) ⊓
        memF (Fin.succ 0) 0))))
    have hr := allRealize_transfer h φ (fun v => by simpa only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] using hA.union (v 0))
    simp only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] at hr
    simpa using hr ![a]
  powerSet a := by
    let φ : setLanguage.Formula (Fin 1) := exHead
      (allHead ((memF 0 (Fin.succ 0)).iff (subsetF 0 (Fin.succ (Fin.succ 0)))))
    have hr := allRealize_transfer h φ (fun v => by simpa only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] using hA.powerSet (v 0))
    simp only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] at hr
    simpa using hr ![a]
  infinity := by
    have hr := allRealize_transfer h (exHead (inductiveF 0) : setLanguage.Formula (Fin 0))
      (fun _ => by simpa [setRealize] using hA.infinity)
    simpa [setRealize] using hr Fin.elim0
  foundation a := by
    let φ : setLanguage.Formula (Fin 1) := exHead (memF 0 (Fin.succ 0)) ⟹
      exHead (memF 0 (Fin.succ 0) ⊓
        allHead (memF 0 (Fin.succ (Fin.succ 0)) ⟹ (memF 0 (Fin.succ 0)).not))
    have hr := allRealize_transfer h φ (fun v => by simpa only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] using hA.foundation (v 0))
    simp only [setRealize, φ, realize_allHead, realize_exHead, realize_memF, realize_eqF, realize_upairF, realize_inductiveF, realize_subsetF, realize_uniqueHead, Language.Formula.realize_iff, Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_relabel, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons] at hr
    simpa using hr ![a]
  separation n ψ p a := by
    have hr := allRealize_transfer h (separationAxiomF ψ) (fun v =>
      (realize_separationAxiomF rA ψ v).2 (hA.separation n ψ _ _))
    simpa using (realize_separationAxiomF rB ψ (Fin.cons a p)).1 (hr (Fin.cons a p))
  replacement n ψ p a := by
    have hr := allRealize_transfer h (replacementAxiomF ψ) (fun v =>
      (realize_replacementAxiomF rA ψ v).2 (hA.replacement n ψ _ _))
    simpa using (realize_replacementAxiomF rB ψ (Fin.cons a p)).1 (hr (Fin.cons a p))

private theorem countableClosed {A I : Type*} [Countable I] [setLanguage.Structure A] [Infinite A]
    (s : Set A) (hs : s.Countable) (arity : I → ℕ) (out : ∀ i : I, (Fin (arity i) → A) → A) :
    ∃ N : setLanguage.ElementarySubstructure A, s ⊆ N ∧ Countable N ∧
      ∀ i (v : Fin (arity i) → N), out i (Subtype.val ∘ v) ∈ N := by
  classical
  let extra (N : setLanguage.ElementarySubstructure A) : Set A :=
    ⋃ i, Set.range (fun z : Fin (arity i) → N => out i (Subtype.val ∘ z))
  have hExtra (N : setLanguage.ElementarySubstructure A) (hN : Countable N) :
      (extra N).Countable := Set.countable_iUnion fun n => Set.countable_range _
  let stage : ℕ → {N : setLanguage.ElementarySubstructure A // Countable N} :=
    Nat.rec
      ⟨(countableElementary s hs).choose, (countableElementary s hs).choose_spec.2⟩
      (fun _ N =>
        let he := countableElementary ((N.1 : Set A) ∪ extra N.1)
          (Set.Countable.union N.2 (hExtra N.1 N.2))
        ⟨he.choose, he.choose_spec.2⟩)
  have hstep (n : ℕ) : ((stage n).1 : Set A) ∪ extra (stage n).1 ⊆ (stage (n+1)).1 := by
    exact (countableElementary _ (Set.Countable.union (stage n).2 (hExtra (stage n).1 (stage n).2))).choose_spec.1
  have hp : Monotone fun n => ((stage n).1 : Set A) :=
    monotone_nat_of_le_succ (fun n => Set.subset_union_left.trans (hstep n))
  let U : Set A := ⋃ n, ((stage n).1 : Set A)
  let R : setLanguage.Substructure A := ⟨U, by intro n f; exact f.elim⟩
  have covered {n : ℕ} (v : Fin n → A) (hv : ∀ i, v i ∈ U) :
      ∃ m, ∀ i, v i ∈ (stage m).1 := by
    induction n with
    | zero => exact ⟨0, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih (v ∘ Fin.succ) (fun i => hv i.succ)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hv 0)
      exact ⟨max m k, fun i => Fin.cases (hp (le_max_right _ _) hk)
        (fun j => hp (le_max_left _ _) (hm j)) i⟩
  let N : setLanguage.ElementarySubstructure A := R.toElementarySubstructure (by
    intro n φ v a ha
    obtain ⟨m, hm⟩ := covered (Subtype.val ∘ v) fun i => (v i).2
    let w : Fin n → (stage m).1 := fun i => ⟨(v i).1, hm i⟩
    let j := (stage m).1.subtype
    have he : φ.ex.Realize default (j ∘ w) := Language.BoundedFormula.realize_ex.2 ⟨a, ha⟩
    have hm' := (j.map_boundedFormula φ.ex default w).1
      (by simpa only [Unique.eq_default (j ∘ default)] using he)
    obtain ⟨b, hb⟩ := Language.BoundedFormula.realize_ex.1 hm'
    have hp' := (j.map_boundedFormula φ default (Fin.snoc w b)).2 hb
    refine ⟨⟨b.1, Set.mem_iUnion.2 ⟨m, b.2⟩⟩, ?_⟩
    simp only [Unique.eq_default (j ∘ default), Fin.comp_snoc] at hp'
    exact hp')
  refine ⟨N, ?_, Set.countable_iUnion (fun m => (stage m).2), ?_⟩
  · intro x hx
    exact Set.mem_iUnion.2 ⟨0, (countableElementary s hs).choose_spec.1 hx⟩
  · intro i v
    obtain ⟨m, hm⟩ := covered (Subtype.val ∘ v) fun i => (v i).2
    exact Set.mem_iUnion.2 ⟨m+1, hstep m (Or.inr (Set.mem_iUnion.2 ⟨i,
      ⟨(fun j => ⟨(v j).1, hm j⟩), rfl⟩⟩))⟩

private theorem relMap_modelMem (T : Type*) [i : setLanguage.Structure T] (v : Fin 2 → T) :
    @Language.Structure.RelMap setLanguage T i 2 SetRelation.mem v ↔
      modelMem T (v 0) (v 1) := by
  have he : v = Fin.cons (v 0) (Fin.cons (v 1) Fin.elim0) := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (@Language.Structure.RelMap setLanguage T i 2 SetRelation.mem) he).to_iff

private noncomputable def memEquiv {A B : Type*} [setLanguage.Structure A] [setLanguage.Structure B]
    (f : A ≃ B) (h : ∀ a b, modelMem A a b ↔ modelMem B (f a) (f b)) :
    A ≃[setLanguage] B where
  toEquiv := f
  map_fun' := fun f => f.elim
  map_rel' := by
    intro n r v
    cases r
    exact (relMap_modelMem B _).trans ((h _ _).symm.trans (relMap_modelMem A _).symm)

private theorem agree_elementary {A A' B B' : Type*} [setLanguage.Structure A]
    [setLanguage.Structure A'] [setLanguage.Structure B] [setLanguage.Structure B']
    (f : A ↪ₑ[setLanguage] A') (g : B ↪ₑ[setLanguage] B') {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) :
    agree (L := setLanguage) (f ∘ a) (g ∘ b) ↔ agree (L := setLanguage) a b := by
  simp only [agree, f.map_formula, g.map_formula]

private theorem agree_cons_iff {A A' B B' : Type*} [setLanguage.Structure A]
    [setLanguage.Structure A'] [setLanguage.Structure B] [setLanguage.Structure B']
    (f : A ↪ₑ[setLanguage] A') (g : B ↪ₑ[setLanguage] B') {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) (x : A) (y : B) :
    agree (L := setLanguage) (Fin.cons (f x) (f ∘ a)) (Fin.cons (g y) (g ∘ b)) ↔
      agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b) := by
  simpa only [Fin.comp_cons] using agree_elementary f g (Fin.cons x a) (Fin.cons y b)

private theorem closedMatching {A : Type*} [setLanguage.Structure A] [Infinite A]
    (d : A) (R : {a : A // modelMem A a d} → {a : A // modelMem A a d} → Prop)
    [Nonempty {a : A // modelMem A a d}] (s : Set A) (hs : s.Countable)
    (seed : A) (hseed : seed ∈ s)
    (h0 : let B := {a : A // modelMem A a d}; letI := setStructure R; A ≅[setLanguage] B)
    (hL : let B := {a : A // modelMem A a d}; letI := setStructure R
      ∀ n (a : Fin n → A) (b : Fin n → B), agree (L := setLanguage) a b →
        ∀ x, ∃ y, agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b))
    (hR : let B := {a : A // modelMem A a d}; letI := setStructure R
      ∀ n (a : Fin n → A) (b : Fin n → B), agree (L := setLanguage) a b →
        ∀ y, ∃ x, agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b)) :
    ∃ N : setLanguage.ElementarySubstructure A, s ⊆ N ∧ Countable N ∧
      ∃ c : N ≃ {b : {a : A // modelMem A a d} // b.1 ∈ N},
        ∀ x y, modelMem N x y ↔ R (c x).1 (c y).1 := by
  classical
  let B := {a : A // modelMem A a d}
  letI := setStructure R
  let point : B := Classical.choice inferInstance
  -- Close under elementary witnesses for the copy and matching witnesses in both directions.
  let I := (Σ n, setLanguage.BoundedFormula Empty (n+1)) ⊕ (ℕ × Bool)
  haveI : Countable (Σ n, setLanguage.BoundedFormula Empty (n+1)) :=
    Function.Injective.countable (f := fun z => (⟨z.1+1, z.2⟩ : Σ n, setLanguage.BoundedFormula Empty n))
      (by rintro ⟨n, φ⟩ ⟨m, ψ⟩ h; cases Sigma.mk.inj h with | intro hn hf =>
        cases Nat.succ.inj hn; cases hf; rfl)
  haveI : Countable I := by dsimp [I]; infer_instance
  let arity : I → ℕ := Sum.elim (fun i => i.1) (fun i => i.1+i.1+1)
  let tv {n : ℕ} (φ : setLanguage.BoundedFormula Empty (n+1)) (v : Fin n → B) : B :=
    if h : ∃ b, φ.Realize default (Fin.snoc v b) then h.choose else point
  let matchL {n : ℕ} (a : Fin n → A) (b : Fin n → B) (x : A) : B :=
    if h : agree (L := setLanguage) a b then (hL n a b h x).choose else point
  let matchR {n : ℕ} (a : Fin n → A) (b : Fin n → B) (y : B) : A :=
    if h : agree (L := setLanguage) a b then (hR n a b h y).choose else seed
  let matchOut {n : ℕ} (left : Bool) (a b : Fin n → A) (x : A) : A :=
    if h : ∀ j, modelMem A (b j) d then
      if left then (matchL a (fun j => ⟨b j, h j⟩) x).1 else
        if hx : modelMem A x d then matchR a (fun j => ⟨b j, h j⟩) ⟨x, hx⟩ else seed
    else seed
  let out (i : I) (v : Fin (arity i) → A) : A := match i with
    | .inl ⟨n, φ⟩ =>
      if h : ∀ j, modelMem A (v j) d then (tv φ (fun j => ⟨v j, h j⟩)).1 else point.1
    | .inr (n, left) =>
      matchOut left (fun j : Fin n => v (j.castAdd n).succ)
        (fun j : Fin n => v (j.natAdd n).succ) (v (0 : Fin (n + n + 1)))
  obtain ⟨N, hN, hcount, hclosed⟩ := countableClosed (insert point.1 s)
    (hs.insert _) arity out
  let P : setLanguage.Substructure B :=
    ⟨{b | b.1 ∈ N}, by intro n f; exact f.elim⟩
  let Q := P.toElementarySubstructure (by
    intro n φ v a ha
    let vb : Fin n → B := Subtype.val ∘ v
    let va : Fin n → N := fun j => ⟨(vb j).1, (v j).2⟩
    let k : I := Sum.inl ⟨n, φ⟩
    have he : ∃ b, φ.Realize default (Fin.snoc vb b) := ⟨a, ha⟩
    have ho := hclosed k va
    change (if h : ∀ j : Fin n, modelMem A (vb j).1 d then
      (tv φ (fun j => ⟨(vb j).1, h j⟩)).1 else point.1) ∈ N at ho
    rw [dif_pos (fun j => (vb j).2)] at ho
    refine ⟨⟨tv φ vb, ho⟩, ?_⟩
    change φ.Realize default (Fin.snoc vb (tv φ vb))
    have htv : tv φ vb = he.choose := by
      dsimp only [tv]
      rw [dif_pos he]
    rw [htv]
    exact he.choose_spec)
  letI : Countable N := hcount
  haveI : Countable Q := Function.Injective.countable
    (f := fun b : Q => (⟨b.1.1, b.2⟩ : N)) (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : N => a.1) h)))
  haveI : Nonempty N := ⟨⟨seed, hN (Set.mem_insert_of_mem _ hseed)⟩⟩
  haveI : Nonempty Q := ⟨⟨point, hN (Set.mem_insert _ _)⟩⟩
  have hinit : agree (L := setLanguage) (A := N) (B := Q) (n := 0) Fin.elim0 Fin.elim0 :=
    agree_empty (N.subtype.elementarilyEquivalent.trans (h0.trans Q.subtype.elementarilyEquivalent.symm))
  have hmatch {n : ℕ} (left : Bool) (a b : Fin n → N) (x : N) :
      matchOut left (Subtype.val ∘ a) (Subtype.val ∘ b) x.1 ∈ N := by
    let v : Fin (n+n+1) → N := Fin.cons x (Fin.append a b)
    have hv := hclosed (Sum.inr (n, left)) v
    dsimp only [out, Function.comp_apply] at hv
    change matchOut left (fun j : Fin n => (v (j.castAdd n).succ).1)
      (fun j : Fin n => (v (j.natAdd n).succ).1) (v 0).1 ∈ N at hv
    have ha : (fun j : Fin n => (v (j.castAdd n).succ).1) = Subtype.val ∘ a := by
      funext j
      simp only [v, Fin.cons_succ, Fin.append_left, Function.comp_apply]
    have hb : (fun j : Fin n => (v (j.natAdd n).succ).1) = Subtype.val ∘ b := by
      funext j
      simp only [v, Fin.cons_succ, Fin.append_right, Function.comp_apply]
    rwa [ha, hb] at hv
  have hleft {n : ℕ} (a : Fin n → N) (b : Fin n → Q) (h : agree (L := setLanguage) a b)
      (x : N) : ∃ y : Q, agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b) := by
    let vb := Q.subtype ∘ b
    let an := N.subtype ∘ a
    have h' := (agree_elementary N.subtype Q.subtype a b).2 h
    let y := matchL an vb x.1
    have hy : y.1 ∈ N := by
      have ho := hmatch true a (fun j => ⟨(vb j).1, (b j).2⟩) x
      change (if h : ∀ j : Fin n, modelMem A (vb j).1 d then
        if true then (matchL an (fun j => ⟨(vb j).1, h j⟩) x.1).1 else
          if hx : modelMem A x.1 d then matchR an (fun j => ⟨(vb j).1, h j⟩) ⟨x.1, hx⟩ else seed
        else seed) ∈ N at ho
      rw [dif_pos (fun j => (vb j).2), if_pos (rfl : true = true)] at ho
      exact ho
    refine ⟨⟨y, hy⟩, (agree_cons_iff N.subtype Q.subtype a b x ⟨y, hy⟩).1 ?_⟩
    change agree (L := setLanguage) (Fin.cons x.1 an) (Fin.cons y vb)
    dsimp only [y, matchL]
    rw [dif_pos h']
    exact (hL n an vb h' x.1).choose_spec
  have hright {n : ℕ} (a : Fin n → N) (b : Fin n → Q) (h : agree (L := setLanguage) a b)
      (y : Q) : ∃ x : N, agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b) := by
    let vb := Q.subtype ∘ b
    let an := N.subtype ∘ a
    have h' := (agree_elementary N.subtype Q.subtype a b).2 h
    let x := matchR an vb y.1
    have hx : x ∈ N := by
      have ho := hmatch false a (fun j => ⟨(vb j).1, (b j).2⟩) ⟨y.1.1, y.2⟩
      change (if h : ∀ j : Fin n, modelMem A (vb j).1 d then
        if false then (matchL an (fun j => ⟨(vb j).1, h j⟩) y.1.1).1 else
          if hy : modelMem A y.1.1 d then
            matchR an (fun j => ⟨(vb j).1, h j⟩) ⟨y.1.1, hy⟩ else seed
        else seed) ∈ N at ho
      rw [dif_pos (fun j => (vb j).2), if_neg Bool.false_ne_true, dif_pos y.1.2] at ho
      exact ho
    refine ⟨⟨x, hx⟩, (agree_cons_iff N.subtype Q.subtype a b ⟨x, hx⟩ y).1 ?_⟩
    change agree (L := setLanguage) (Fin.cons x an) (Fin.cons y.1 vb)
    dsimp only [x, matchR]
    rw [dif_pos h']
    exact (hR n an vb h' y.1).choose_spec
  have result := @backForth N Q (modelMem N) (modelMem Q) _ _ _ _
  rw [setStructure_modelMem, setStructure_modelMem] at result
  obtain ⟨c, hc⟩ := result hinit hleft hright
  exact ⟨N, (Set.subset_insert _ _).trans hN, hcount, c, hc⟩

private noncomputable def ultraDiagonal {L : Language} (A : Type*) [L.Structure A]
    [Nonempty A] : A ↪ₑ[L] Ultra A where
  toFun a := ((fun _ : ℕ => a) : Ultra A)
  map_formula' := by
    intro n φ v
    have h := ultraRealize φ (fun i _ => v i)
    change _ ↔ _
    exact h.trans eventually_const

private def injectionRuleF : setLanguage.Formula (Fin 1) :=
  allHead (tarskiF 0 ⟹ exHead (injectionF 0 (Fin.succ (Fin.succ 0)) (Fin.succ 0)))

private theorem realize_injectionRuleF {A : Type*} (r : A → A → Prop) (d : A) :
    setRealize r injectionRuleF ![d] ↔
      ∀ y, IsTarskiInfinite r y → ∃ f, IsInjection r (fun p => r p f) d y := by
  simp only [setRealize, injectionRuleF, realize_allHead, Language.Formula.realize_imp,
    realize_tarskiF, realize_exHead, realize_injectionF, Fin.cons_zero, Fin.cons_succ]
  rfl

private theorem model_injectionRuleF {A : Type*} [i : setLanguage.Structure A] (d : A) :
    injectionRuleF.Realize ![d] ↔
      ∀ y, IsTarskiInfinite (modelMem A) y →
        ∃ f, IsInjection (modelMem A) (fun p => modelMem A p f) d y := by
  have h := congrArg (fun j => @Language.Formula.Realize setLanguage A j _ injectionRuleF ![d])
    (@setStructure_modelMem A i)
  exact h.symm.to_iff.trans (realize_injectionRuleF _ _)

private theorem model_valueF {A : Type*} [i : setLanguage.Structure A] (v : Fin 3 → A) :
    (valueF 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))).Realize v ↔
      GraphValue (modelMem A) (fun p => modelMem A p (v 0))
        (v (Fin.succ 0)) (v (Fin.succ (Fin.succ 0))) := by
  have h := congrArg (fun j => @Language.Formula.Realize setLanguage A j _
    (valueF 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))) v) (@setStructure_modelMem A i)
  exact h.symm.to_iff.trans (realize_valueF _ _ _ _ _)

private theorem modelWithCopy :
    ∃ (S : Type u) (r : S → S → Prop) (d e : S)
      (c : S ≃ {a : S // r a d}),
      SatisfiesZF r ∧
      (∀ a b, r a b ↔ GraphValue r (fun p => r p e) (c a).1 (c b).1) ∧
      (∀ y, IsTarskiInfinite r y → ∃ f, IsInjection r (fun p => r p f) d y) := by
  classical
  let A := ZFSet.{0}
  letI := setStructure zmem
  haveI : Nonempty A := ⟨∅⟩
  obtain ⟨d₀, e₀, ⟨z₀, hz₀⟩, heq, hinj⟩ := baseCopy
  let D := {a : A // modelMem A a d₀}
  haveI : Nonempty D := ⟨⟨z₀, hz₀⟩⟩
  letI := setStructure (fun a b : D => GraphValue (modelMem A) (fun p => modelMem A p e₀) a.1 b.1)
  let U := Ultra A
  let d := ultraDiagonal (L := setLanguage) A d₀
  let e := ultraDiagonal (L := setLanguage) A e₀
  let B := {a : U // modelMem U a d}
  let R (a b : B) := GraphValue (modelMem U) (fun p => modelMem U p e) a.1 b.1
  letI := setStructure R
  haveI : Infinite U := Infinite.of_injective _ ((ultraDiagonal (L := setLanguage) A).injective.comp zfSet_nat_injective)
  obtain ⟨c, hc⟩ := ultra_copy d₀ e₀
  let j : Ultra D ↪ₑ[setLanguage] B :=
    (memEquiv (A := Ultra D) (B := B) c (fun a b => hc a b)).toElementaryEmbedding
  let idU : U ↪ₑ[setLanguage] U := Language.ElementaryEmbedding.refl setLanguage U
  haveI : Nonempty B := ⟨c ((ultraDiagonal (L := setLanguage) D) (Classical.choice inferInstance))⟩
  have heq' : A ≅[setLanguage] D := heq
  have h0 : U ≅[setLanguage] B :=
    (ultra_elementarilyEquivalent (L := setLanguage) A).trans
      (heq'.trans ((ultra_elementarilyEquivalent (L := setLanguage) D).symm.trans j.elementarilyEquivalent))
  have hid (x : U) : idU x = x := rfl
  have hid_comp {n : ℕ} (a : Fin n → U) : idU ∘ a = a := funext fun i => hid (a i)
  have hj (x : Ultra D) : j x = c x := rfl
  have extendL n (a : Fin n → U) (b : Fin n → B) (h : agree (L := setLanguage) a b) (x : U) :
      ∃ y, agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b) := by
    let b' := c.symm ∘ b
    have hb : j ∘ b' = b := funext fun i => c.apply_symm_apply (b i)
    have ha := (agree_elementary idU j a b').1 (by simpa only [hb, hid_comp] using h)
    obtain ⟨y, hy⟩ := ultraForth ha x
    exact ⟨c y, by simpa only [hb, hid_comp, hid, hj] using (agree_cons_iff idU j a b' x y).2 hy⟩
  have extendR n (a : Fin n → U) (b : Fin n → B) (h : agree (L := setLanguage) a b) (y : B) :
      ∃ x, agree (L := setLanguage) (Fin.cons x a) (Fin.cons y b) := by
    let b' := c.symm ∘ b
    have hb : j ∘ b' = b := funext fun i => c.apply_symm_apply (b i)
    have ha := (agree_elementary idU j a b').1 (by simpa only [hb, hid_comp] using h)
    obtain ⟨x, hx⟩ := ultraForth (fun φ => (ha φ).symm) (c.symm y)
    refine ⟨x, ?_⟩
    have hx' := (agree_cons_iff idU j a b' x (c.symm y)).2 (fun φ => (hx φ).symm)
    have hcy : j (c.symm y) = y := c.apply_symm_apply y
    simpa only [hb, hcy, hid_comp, hid] using hx'
  obtain ⟨N, hN, hCount, iso, hIso⟩ := closedMatching d R {d,e}
    ((Set.countable_singleton e).insert d) d (Set.mem_insert _ _) h0 extendL extendR
  letI : Countable N := hCount
  let dN : N := ⟨d, hN (Set.mem_insert _ _)⟩
  let eN : N := ⟨e, hN (Set.mem_insert_of_mem _ rfl)⟩
  let S := Shrink.{u} N
  let s : S ≃ N := (equivShrink.{u} N).symm
  let r (x y : S) := modelMem N (s x) (s y)
  letI := setStructure r
  let m := (memEquiv s (fun _ _ => Iff.rfl)).toElementaryEmbedding
  let k := N.subtype.comp m
  let ds := s.symm dN
  let es := s.symm eN
  have hkd (w : N) : k (s.symm w) = w.1 := congrArg Subtype.val (s.apply_symm_apply w)
  have hd : k ds = d := hkd dN
  have he : k es = e := hkd eN
  have hm (a b : S) : r a b ↔ modelMem U (k a) (k b) := by
    have hh := k.map_formula (memF 0 (Fin.succ 0)) ![a,b]
    exact (modelMem_realize S _ _ _).symm.trans (hh.symm.trans (modelMem_realize U _ _ _))
  let t : {a : S // r a ds} ≃ {b : B // b.1 ∈ N} :=
    { toFun := fun a => ⟨⟨k a.1, hd ▸ (hm _ _).1 a.2⟩, (s a.1).2⟩
      invFun := fun b => ⟨s.symm ⟨b.1.1, b.2⟩, (hm _ _).2 (by
        rw [hkd, hd]
        exact b.1.2)⟩
      left_inv := by
        intro a
        apply Subtype.ext
        exact s.symm_apply_apply a.1
      right_inv := by
        intro b
        apply Subtype.ext
        apply Subtype.ext
        exact hkd ⟨b.1.1, b.2⟩ }
  let cS := s.trans (iso.trans t.symm)
  refine ⟨S, r, ds, es, cS, ?_, ?_, ?_⟩
  · apply zf_transfer (rA := zmem)
      ((ultra_elementarilyEquivalent (L := setLanguage) A).symm.trans k.elementarilyEquivalent.symm) zfSet_satisfies
  · intro a b
    have H := hIso (s a) (s b)
    let v : Fin 3 → S := ![es, (cS a).1, (cS b).1]
    have Hval := k.map_formula (valueF 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))) v
    have W : GraphValue (modelMem U) (fun p => modelMem U p (k es))
        (k (cS a).1) (k (cS b).1) ↔ GraphValue r (fun p => r p es) (cS a).1 (cS b).1 :=
      (model_valueF (k ∘ v)).symm.trans (Hval.trans (model_valueF v))
    rw [he] at W
    have ht (a : S) : k (cS a).1 = (iso (s a)).1.1 :=
      congrArg (fun x => x.1.1) (t.apply_symm_apply (iso (s a)))
    rw [ht, ht] at W
    exact H.trans W
  · apply (model_injectionRuleF ds).1
    have ha := (model_injectionRuleF d₀).2 hinj
    have hu := ((ultraDiagonal (L := setLanguage) A).map_formula injectionRuleF ![d₀]).2 ha
    apply (k.map_formula injectionRuleF ![ds]).1
    have eqv : (k ∘ ![ds]) = (ultraDiagonal (L := setLanguage) A ∘ ![d₀]) := by
      funext i
      fin_cases i
      exact hd
    exact eqv.symm ▸ hu

private def fullModel {S : Type u} {r : S → S → Prop} (h : SatisfiesZF r) :
    ClassModel S (S → Prop) where
  toClass := ⟨fun a b => r b a, fun _ _ ha => h.extensionality _ _ fun t => iff_of_eq (congrFun ha t)⟩
  mem X Y := ∃ a : S, (fun b => r b a) = X ∧ Y a

@[simp] private theorem full_mem {S : Type u} {r : S → S → Prop} (h : SatisfiesZF r)
    (a : S) (X : S → Prop) : (fullModel h).mem ((fullModel h).toClass a) X ↔ X a := by
  constructor
  · rintro ⟨b, hb, hx⟩
    rwa [(fullModel h).toClass.injective hb] at hx
  · exact fun hx => ⟨a, rfl, hx⟩

private theorem full_classAxioms {S : Type u} {r : S → S → Prop} (h : SatisfiesZF r) :
    SatisfiesClassAxioms (fullModel h) where
  extensionality X Y hxy := by
    funext a
    simpa only [full_mem, iff_eq_eq] using hxy ((fullModel h).toClass a)
  membersAreSets := by
    rintro _ _ ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  comprehension n φ p := by
    let X := fun y => (fullModel h).classRealize φ (Fin.cons ((fullModel h).toClass y) p)
    exact ⟨X, fun y => full_mem h y X⟩

private theorem full_internalization {S : Type u} {r : S → S → Prop}
    (h : SatisfiesZF r) {d e : S} (c : S ≃ {a : S // r a d})
    (he : ∀ a b, r a b ↔ GraphValue r (fun p => r p e) (c a).1 (c b).1)
    (hdy : ∀ y, IsTarskiInfinite r y → ∃ f, IsInjection r (fun p => r p f) d y) :
    SatisfiesInternalization (fullModel h) := by
  let M := fullModel h
  have hm (a b : S) : M.setMem a b ↔ r a b := full_mem h a _
  have hr : M.setMem = r := funext fun a => funext fun b => propext (hm a b)
  refine ⟨fun _ => True, ?_, ?_⟩
  · intro X
    change (∃ a, M.toClass a = X ∧ True) ↔ ∃ a, M.toClass a = X
    simp
  · intro n hn x y _ hy
    rw [hr] at hy
    obtain ⟨f, hf⟩ := hdy y hy
    let P := fun a b => r a x ∧ GraphValue r (fun p => r p f) (c a).1 b
    let J := fun p => ∃ a b, P a b ∧ IsOrderedPair r a b p
    have hJ : (fun p => M.mem (M.toClass p) J) = J :=
      funext fun p => propext (full_mem h p J)
    have hv (a b : S) : GraphValue r J a b ↔ P a b := by
      constructor
      · rintro ⟨p, ⟨a', b', hp, hpair'⟩, hpair⟩
        obtain ⟨rfl, rfl⟩ := orderedPair_coords hpair hpair'
        exact hp
      · intro hp
        obtain ⟨p, hpair⟩ := orderedPair_exists h a b
        exact ⟨p, ⟨a, b, hp, hpair⟩, hpair⟩
    refine ⟨J, ?_, ?_⟩
    · rw [hr, hJ]
      refine ⟨?_, ?_, ?_⟩
      · rintro p ⟨a, b, ⟨ha, hb⟩, hp⟩
        exact ⟨a, b, ha, (graphValue_in_codomain hf hb).2, hp⟩
      · intro a ha
        obtain ⟨b, hb, hb'⟩ := hf.2.1 (c a).1 (c a).2
        refine ⟨b, ⟨hb.1, (hv a b).2 ⟨ha, hb.2⟩⟩, ?_⟩
        exact fun t ht => hb' t ⟨ht.1, ((hv a t).1 ht.2).2⟩
      · intro a b t ha hb
        apply c.injective
        apply Subtype.ext
        exact hf.2.2 _ _ _ ((hv a t).1 ha).2 ((hv b t).1 hb).2
    · -- Express each finite iterated image using the internal coding relation.
      have hmem (a b : S) : M.mem (M.toClass a) (M.toClass b) ↔ r a b := hm a b
      have hi (k : ℕ) (s t : S) : M.iteratedImage J k s (M.toClass t) ↔
          (if k = 0 then r s x else True) ∧ copyImage r (c x).1 e f d k (c s).1 t := by
        induction k generalizing s t with
        | zero =>
          simp only [ClassModel.iteratedImage, hr, hJ, hv, copyImage, if_pos]
          constructor
          · rintro ⟨b, hb, hbt⟩
            rwa [M.toClass.injective hbt] at hb
          · exact fun ht => ⟨t, ht, rfl⟩
        | succ k ih =>
          simp only [ClassModel.iteratedImage, hr, hmem, Nat.succ_ne_zero,
            if_false, true_and, copyImage, ih]
          refine forall_congr' fun z => iff_congr Iff.rfl ?_
          constructor
          · rintro ⟨b, hb, hbx, hbz⟩
            refine ⟨(c b).1, ⟨(c b).2, (he b s).1 hb⟩, ?_, hbz⟩
            by_cases hk : k = 0
            · simpa [hk] using (he b x).1 (by simpa [hk] using hbx)
            · simp [hk]
          · rintro ⟨b, ⟨hbd, hbs⟩, hbx, hbz⟩
            obtain ⟨a, ha⟩ := c.surjective ⟨b, hbd⟩
            have hab : (c a).1 = b := congrArg Subtype.val ha
            rw [← hab] at hbs hbx hbz
            refine ⟨a, (he a s).2 hbs, ?_, hbz⟩
            by_cases hk : k = 0
            · simpa [hk] using (he a x).2 (by simpa [hk] using hbx)
            · simp [hk]
      intro s
      obtain ⟨t, ht, _⟩ := copyImages_exist h hf n (c s).1 (c s).2
      exact ⟨M.toClass t, (hi n s t).2 ⟨by simp [Nat.ne_of_gt hn], ht⟩, t, rfl, trivial⟩

theorem countermodel :
    ∃ (S C : Type u) (M : ClassModel S C),
      SatisfiesZF M.setMem ∧ SatisfiesClassAxioms M ∧ SatisfiesInternalization M := by
  obtain ⟨S, r, d, e, c, h, he, hf⟩ := modelWithCopy
  let M := fullModel h
  have hr : M.setMem = r := funext fun a => funext fun b => propext (full_mem h a _)
  exact ⟨S, S → Prop, M, hr.symm ▸ h, full_classAxioms h, full_internalization h c he hf⟩

end OMA.MO406957

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406957.main) := by
  intro h
  exact h OMA.MO406957.countermodel
