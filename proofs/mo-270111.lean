import OMAStatements.S_mo_270111

/-
Crux. For every choice of universes u, v, w, let L be the chart language
lang.{u,v} and let C = vec (Vect Index.{w}) with its chart structure.
For every A : Set C satisfying Cardinal.mk A < ℵ₁ and every f : A → C,
if for every φ : L.Formula A we have φ.Realize Subtype.val ↔ φ.Realize f,
then there exists σ : C ≃[L] C such that for every a : A, σ a.val = f a.

The back-and-forth construction uses a graph that preserves formulas at
every stage. Each stage adds at most two pairs to the initial graph and
the pairs from strictly earlier stages. Countability of those initial
segments suffices to apply one-point saturation throughout.
-/

namespace OMA.Mo270111

open FirstOrder FirstOrder.Language Cardinal
open OMA.S_mo_270111

universe u v w w'

private theorem map_mem_definable {L : FirstOrder.Language.{u, v}} {C : Type w} [L.Structure C]
    {A : Set C} {α : Type*} {X : Set (α → C)} (hX : A.Definable L X)
    (g : C ≃[L] C) (hg : ∀ x ∈ A, g x = x) {a : α → C} (ha : a ∈ X) :
    g ∘ a ∈ X := by
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hX
  change φ.Realize (Sum.elim Subtype.val a) at ha
  change φ.Realize (Sum.elim Subtype.val (g ∘ a))
  have he : (g : C → C) ∘ Sum.elim (Subtype.val : A → C) a =
      Sum.elim Subtype.val (g ∘ a) := by
    funext t
    cases t with
    | inl x => exact hg x x.property
    | inr x => rfl
  rw [← he]
  exact (g.toElementaryEmbedding.map_formula φ _).mpr ha

private theorem independent_of_automorphisms {L : FirstOrder.Language.{u, v}} {C : Type w}
    [L.Structure C] {A B D : Set C} (hAD : A ⊆ D)
    (hmove : ∀ (k : ℕ) (m : Fin k → ℕ) (b : ∀ i, ℕ → Fin (m i) → C),
      (∀ i, IndiscernibleOver (L := L) A (b i)) →
      ∃ g : C ≃[L] C, (∀ d ∈ D, g d = d) ∧
        ∀ i j, ∃ σ : C ≃[L] C, (∀ x ∈ B, σ (g x) = g x) ∧
          ∀ t, σ (b i 0 t) = b i j t) :
    IndependentOver L A B D := by
  classical
  intro n a ha X hX haX hfork
  obtain ⟨k, Y, hdivide, hcover⟩ := hfork
  choose m φ b hb hY hinc using hdivide
  obtain ⟨g, hg, hm⟩ := hmove k m b hb
  have hga : g ∘ a ∈ X :=
    map_mem_definable hX g (fun d hd => hg d (hd.elim (hAD ·) id)) haX
  obtain ⟨i, hi⟩ := hcover (g ∘ a) hga
  rw [hY i] at hi
  change (φ i).Realize (Sum.elim (g ∘ a) (b i 0)) at hi
  obtain ⟨s, hs⟩ := hinc i
  refine hs ⟨g ∘ a, fun j _ => ?_⟩
  obtain ⟨σ, hσ, hσb⟩ := hm i j
  have he : (σ : C → C) ∘ Sum.elim (g ∘ a) (b i 0) =
      Sum.elim (g ∘ a) (b i j) := by
    funext t
    cases t with
    | inl t => exact hσ (a t) (ha t)
    | inr t => exact hσb t
  rw [← he]
  exact (σ.toElementaryEmbedding.map_formula (φ i) _).mpr hi

private inductive Sym : ℕ → Type
  | zero : Sym 0
  | proj : Sym 1
  | add : Sym 2
  | act : Sym 2

private def lang : FirstOrder.Language.{u, v} :=
  ⟨fun n => ULift (Sym n), fun _ => PEmpty⟩

private abbrev vec (V : Type w) := V ⊕ (V × V)

private def projV {V : Type w} : vec V → V
  | .inl x => x
  | .inr x => x.2

private def actV {V : Type w} [Add V] : vec V → V → vec V
  | .inl x, _ => .inl x
  | .inr (x, b), a => .inr (x + a, b)

private def evalSym {V : Type w} [AddZeroClass V] :
    ∀ {n}, Sym n → (Fin n → vec V) → vec V
  | _, .zero, _ => .inl 0
  | _, .proj, x => .inl (projV (x 0))
  | _, .add, x => .inl (projV (x 0) + projV (x 1))
  | _, .act, x => actV (x 0) (projV (x 1))

private instance vecStructure (V : Type w) [AddZeroClass V] :
    lang.{u,v}.Structure (vec V) where
  funMap f := evalSym f.down
  RelMap r := PEmpty.elim r

private def chartMap {V W : Type*} [Add W] (e : V → W) (s : V → W) :
    vec V → vec W
  | .inl a => .inl (e a)
  | .inr (a,b) => .inr (e a + s b, e b)

private theorem chartMap_proj {V W : Type*} [Add W] (e s : V → W) (x : vec V) :
    projV (chartMap e s x) = e (projV x) := by
  rcases x with a | ⟨a,b⟩ <;> rfl

private def chartEquiv {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (e : V ≃+ W) (s : V → W) : vec V ≃[lang.{u,v}] vec W where
  toEquiv :=
    { toFun := chartMap e s
      invFun := fun x => match x with
        | .inl a => .inl (e.symm a)
        | .inr (a,b) => .inr (e.symm (a - s (e.symm b)), e.symm b)
      left_inv := by
        rintro (a | ⟨a,b⟩) <;> simp [chartMap]
      right_inv := by
        rintro (a | ⟨a,b⟩) <;> simp [chartMap] }
  map_fun' := by
    rintro n ⟨f⟩ x
    change chartMap e s (evalSym f x) = evalSym f (chartMap e s ∘ x)
    cases f with
    | zero => simp [evalSym, chartMap]
    | proj => simp only [evalSym, Function.comp_apply, chartMap_proj]; rfl
    | add => simp only [evalSym, Function.comp_apply, chartMap_proj]; exact congrArg Sum.inl (map_add e _ _)
    | act =>
      change chartMap e s (actV (x 0) (projV (x 1))) =
        actV (chartMap e s (x 0)) (projV (chartMap e s (x 1)))
      rw [chartMap_proj]
      rcases h : x 0 with a | ⟨a,b⟩
      · rfl
      · simp [actV, chartMap, map_add, add_right_comm]
  map_rel' := fun r => PEmpty.elim r

private theorem chartEquiv_inl {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (e : V ≃+ W) (s : V → W) (a : V) :
    (chartEquiv e s : vec V ≃[lang.{u,v}] vec W) (Sum.inl a) = Sum.inl (e a) := rfl

private theorem chartEquiv_inr {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (e : V ≃+ W) (s : V → W) (a b : V) :
    (chartEquiv e s : vec V ≃[lang.{u,v}] vec W) (Sum.inr (a,b)) =
      Sum.inr (e a + s b, e b) := rfl


private theorem map_proj {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (g : vec V ↪[lang.{u,v}] vec W) (x : vec V) :
    g (Sum.inl (projV x)) = Sum.inl (projV (g x)) := by
  exact g.map_fun (⟨Sym.proj⟩ : lang.{u,v}.Functions 1) (fun _ => x)

private theorem map_add_chart {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (g : vec V ↪[lang.{u,v}] vec W) (a b : V) :
    g (Sum.inl (a+b)) =
      Sum.inl (projV (g (Sum.inl a)) + projV (g (Sum.inl b))) := by
  have h := g.map_fun (⟨Sym.add⟩ : lang.{u,v}.Functions 2) ![Sum.inl a, Sum.inl b]
  exact h

private theorem map_act_chart {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (g : vec V ↪[lang.{u,v}] vec W) (x : vec V) (a : V) :
    g (actV x a) = actV (g x) (projV (g (Sum.inl a))) := by
  have h := g.map_fun (⟨Sym.act⟩ : lang.{u,v}.Functions 2) ![x, Sum.inl a]
  exact h

private def chartAddHom {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (g : vec V ↪[lang.{u,v}] vec W) : V →+ W where
  toFun a := projV (g (Sum.inl a))
  map_zero' := by
    have h := g.map_fun (⟨Sym.zero⟩ : lang.{u,v}.Functions 0) default
    exact congrArg projV h
  map_add' a b := congrArg projV (map_add_chart g a b)

private theorem chartAddHom_inl {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (g : vec V ↪[lang.{u,v}] vec W) (a : V) :
    g (Sum.inl a) = Sum.inl (chartAddHom g a) :=
  map_proj g (Sum.inl a)

private theorem chartAddHom_injective {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (g : vec V ↪[lang.{u,v}] vec W) : Function.Injective (chartAddHom g) := by
  intro a b h
  exact Sum.inl.inj (g.injective ((chartAddHom_inl g a).trans
    ((congrArg Sum.inl h).trans (chartAddHom_inl g b).symm)))

private theorem chart_embedding_fiber {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (g : vec V ↪[lang.{u,v}] vec W) (a b : V) :
    ∃ c : W, g (Sum.inr (a,b)) = Sum.inr (c, chartAddHom g b) := by
  have h := map_proj g (Sum.inr (a,b))
  rw [chartAddHom_inl] at h
  change Sum.inl (chartAddHom g b) = Sum.inl (projV (g (Sum.inr (a,b)))) at h
  rcases hg : g (Sum.inr (a,b)) with c | ⟨c,d⟩
  · have hc : chartAddHom g b = c := by simpa [hg, projV] using congrArg projV h
    have h' : g (Sum.inl b) = g (Sum.inr (a,b)) :=
      (chartAddHom_inl g b).trans ((congrArg Sum.inl hc).trans hg.symm)
    cases g.injective h'
  · have hd : chartAddHom g b = d := by simpa [hg, projV] using congrArg projV h
    exact ⟨c, congrArg (fun x => Sum.inr (c,x)) hd.symm⟩

private theorem chart_equiv_decompose {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (g : vec V ≃[lang.{u,v}] vec W) :
    ∃ (e : V ≃+ W) (s : V → W), g = chartEquiv e s := by
  classical
  let f := chartAddHom g.toEmbedding
  have hf : Function.Bijective f := by
    refine ⟨chartAddHom_injective _, fun b => ?_⟩
    obtain ⟨a, ha⟩ := g.surjective (Sum.inl b)
    rcases a with a | ⟨a,c⟩
    · exact ⟨a, Sum.inl.inj ((chartAddHom_inl g.toEmbedding a).symm.trans ha)⟩
    · obtain ⟨d, hd⟩ := chart_embedding_fiber g.toEmbedding a c
      have h' : (Sum.inr (d, chartAddHom g.toEmbedding c) : vec W) = Sum.inl b := hd.symm.trans ha
      cases h'
  let e := AddEquiv.ofBijective f hf
  choose s hs using chart_embedding_fiber g.toEmbedding 0
  refine ⟨e, s, FirstOrder.Language.Equiv.ext fun x => ?_⟩
  rcases x with a | ⟨a,b⟩
  · exact chartAddHom_inl g.toEmbedding a
  · have h := map_act_chart g.toEmbedding (Sum.inr (0,b)) a
    change g.toEmbedding (Sum.inr (0+a,b)) =
      actV (g.toEmbedding (Sum.inr (0,b))) (f a) at h
    rw [zero_add, hs b] at h
    simpa [actV, chartEquiv_inr, e, add_comm] using h

private abbrev F := ZMod 2

private abbrev Vect (I : Type w) := I →₀ F

private def onIndices {I : Type w} (J : Set I) : Set (vec (Vect I)) :=
  {x | match x with
    | .inl a => ↑a.support ⊆ J
    | .inr (a,b) => ↑a.support ⊆ J ∧ ↑b.support ⊆ J}


private theorem same_type_over {L : FirstOrder.Language.{u,v}} {C : Type w}
    [L.Structure C] {A : Set C} {m : ℕ} {b : ℕ → Fin m → C}
    (hb : IndiscernibleOver (L := L) A b) (j : ℕ) (φ : L.Formula (A ⊕ Fin m)) :
    φ.Realize (Sum.elim Subtype.val (b 0)) ↔
      φ.Realize (Sum.elim Subtype.val (b j)) := by
  let inj (t : ℕ) : Fin 1 ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun _ => t) (fun _ _ h => (not_lt_of_ge
      (le_of_eq (Subsingleton.elim _ _)) h).elim)
  let ψ : L[[A]].Formula (Fin m) := BoundedFormula.constantsVarsEquiv.symm φ
  have hψ (t : ℕ) :
      ψ.Realize (b t) ↔ φ.Realize (Sum.elim Subtype.val (b t)) :=
    (BoundedFormula.realize_constantsVarsEquiv (φ := ψ)).symm.trans
      (by simp [ψ, Formula.Realize])
  have h := hb 1 (inj 0) (inj j) (ψ.relabel fun t => ((0 : Fin 1), t))
  rw [Formula.realize_relabel, Formula.realize_relabel] at h
  exact (hψ 0).symm.trans (h.trans (hψ j))

private theorem tuple_automorphism {L : FirstOrder.Language.{u,v}} {C : Type w}
    [L.Structure C] {κ : Cardinal.{w}} {A : Set C} (hA : A.Countable)
    (hC : IsMonster L C κ) {m : ℕ} {b : ℕ → Fin m → C}
    (hb : IndiscernibleOver (L := L) A b) (j : ℕ) :
    ∃ σ : C ≃[L] C, (∀ x ∈ A, σ x = x) ∧ ∀ t, σ (b 0 t) = b j t := by
  let x : A ⊕ Fin m → C := Sum.elim Subtype.val (b 0)
  let y : A ⊕ Fin m → C := Sum.elim Subtype.val (b j)
  let D : Set C := Set.range x
  let pick (d : D) : A ⊕ Fin m := d.property.choose
  have hp (d : D) : x (pick d) = d := d.property.choose_spec
  let f : D → C := y ∘ pick
  have hf (t : A ⊕ Fin m) : f ⟨x t, Set.mem_range_self t⟩ = y t := by
    apply (same_type_over hb j ((Term.var (pick ⟨x t, Set.mem_range_self t⟩)).equal
      (Term.var t))).mp
    simpa only [Formula.realize_equal, Term.realize_var] using hp ⟨x t, Set.mem_range_self t⟩
  have hD : D.Countable := by
    letI : Countable A := hA
    exact Set.countable_range x
  have hg (φ : L.Formula D) : φ.Realize Subtype.val ↔ φ.Realize f := by
    have h := same_type_over hb j (φ.relabel pick)
    rw [Formula.realize_relabel, Formula.realize_relabel] at h
    change φ.Realize (x ∘ pick) ↔ φ.Realize f at h
    rwa [show x ∘ pick = Subtype.val from funext hp] at h
  obtain ⟨σ, hσ⟩ := hC.2.2.2 D ((Cardinal.mk_le_aleph0_iff.mpr hD).trans_lt hC.1) f hg
  refine ⟨σ, fun a ha => ?_, fun t => ?_⟩
  · exact (hσ ⟨x (.inl ⟨a,ha⟩), Set.mem_range_self _⟩).trans (hf (.inl ⟨a,ha⟩))
  · exact (hσ ⟨x (.inr t), Set.mem_range_self _⟩).trans (hf (.inr t))

private def supported {I : Type w} (J : Set I) : Set (Vect I) :=
  {a | ↑a.support ⊆ J}

private theorem supported_countable {I : Type w} {J : Set I} (hJ : J.Countable) :
    (supported J).Countable := by
  classical
  letI : Countable J := hJ
  change Countable (supported J)
  refine Function.Injective.countable (f :=
    (fun a : supported J => Finsupp.subtypeDomain (· ∈ J) a.val)) ?_
  intro a b h
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ J
  · exact congrArg (fun f : J →₀ F => f ⟨i,hi⟩) h
  · have ha : a.val i = 0 := Finsupp.notMem_support_iff.mp (fun hm => hi (a.property hm))
    have hb : b.val i = 0 := Finsupp.notMem_support_iff.mp (fun hm => hi (b.property hm))
    exact ha.trans hb.symm

private noncomputable def coords {I : Type w} (x : vec (Vect I)) : Finset I := by
  classical
  exact match x with
    | .inl a => a.support
    | .inr (a,b) => a.support ∪ b.support

private theorem onIndices_iff {I : Type w} {J : Set I} {x : vec (Vect I)} :
    x ∈ onIndices J ↔ ↑(coords x) ⊆ J := by
  classical
  rcases x with a | ⟨a,b⟩
  · rfl
  · simp only [coords, Finset.coe_union, Set.union_subset_iff]
    rfl

private theorem onIndices_countable {I : Type w} {J : Set I} (hJ : J.Countable) :
    (onIndices J).Countable := by
  letI : Countable (supported J) := supported_countable hJ
  change Countable (onIndices J)
  let enc : onIndices J → supported J ⊕ (supported J × supported J) := by
    rintro ⟨a | ⟨a,b⟩, hx⟩
    · exact Sum.inl ⟨a,hx⟩
    · exact Sum.inr (⟨a,hx.1⟩,⟨b,hx.2⟩)
  let dec : supported J ⊕ (supported J × supported J) → vec (Vect I)
    | .inl a => .inl a.val
    | .inr (a,b) => .inr (a.val,b.val)
  have hd (x : onIndices J) : dec (enc x) = x.val := by
    rcases x with ⟨a | ⟨a,b⟩, hx⟩ <;> rfl
  exact (show Function.Injective enc from fun a b h =>
    Subtype.ext ((hd a).symm.trans ((congrArg dec h).trans (hd b)))).countable

private theorem support_subset_of_perm_fixed {I : Type w} (p : _root_.Equiv.Perm I)
    {J K : Set I} {a : Vect I} (ha : a ∈ supported J) (hp : Set.MapsTo p J K) :
    Finsupp.domCongr p a ∈ supported K := by
  classical
  intro i hi
  have hval : (Finsupp.domCongr p a) i = a (p.symm i) := by
    exact Finsupp.equivMapDomain_apply p a i
  have hmem : p.symm i ∈ a.support := Finsupp.mem_support_iff.mpr (by
    rw [← hval]
    exact Finsupp.mem_support_iff.mp hi)
  simpa using hp (ha hmem)

private theorem perm_fixed {I : Type w} (p : _root_.Equiv.Perm I)
    {J : Set I} {a : Vect I} (ha : a ∈ supported J) (hp : ∀ i ∈ J, p i = i) :
    Finsupp.domCongr p a = a := by
  ext i
  change (Finsupp.equivMapDomain p a) i = a i
  rw [Finsupp.equivMapDomain_apply]
  by_cases hi : i ∈ J
  · rw [p.symm_apply_eq.mpr (hp i hi).symm]
  · have hs : p.symm i ∉ J := fun h => hi (by
      have he := hp (p.symm i) h
      rw [p.apply_symm_apply] at he
      exact he.symm ▸ h)
    rw [Finsupp.notMem_support_iff.mp (fun h => hs (ha h)),
      Finsupp.notMem_support_iff.mp (fun h => hi (ha h))]


private theorem f2_cases (a : F) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem find_transvection {I : Type w} {R : Set I} {r : I} (hr : r ∉ R)
    {z : Vect I} (hz : z ∉ supported R) :
    ∃ d : Vect I ≃+ Vect I, (∀ a ∈ supported R, d a = a) ∧
      d z = Finsupp.single r 1 := by
  classical
  let g : Vect I := Finsupp.single r 1
  have zero_coord {i : I} (hi : i ∉ R) {a : Vect I} (ha : a ∈ supported R) :
      a i = 0 := Finsupp.notMem_support_iff.mp (fun h => hi (ha h))
  obtain ⟨f, hf, hg, hzero⟩ :
      ∃ f : Vect I →ₗ[F] F, f z = 1 ∧ f g = 1 ∧ (∀ a ∈ supported R, f a = 0) := by
    rcases f2_cases (z r) with h | h
    · have hex : ∃ i ∈ z.support, i ∉ R := by
        by_contra! h'
        exact hz (fun i hi => h' i hi)
      obtain ⟨i, hi, hiR⟩ := hex
      have hir : i ≠ r := fun h' => (Finsupp.mem_support_iff.mp hi) (h' ▸ h)
      have hiz : z i = 1 := (f2_cases (z i)).resolve_left (Finsupp.mem_support_iff.mp hi)
      refine ⟨Finsupp.lapply r + Finsupp.lapply i, ?_, ?_, fun a ha => ?_⟩
      · change z r + z i = 1
        rw [h, hiz, zero_add]
      · change g r + g i = 1
        simp [g, hir]
      · change a r + a i = 0
        rw [zero_coord hr ha, zero_coord hiR ha, zero_add]
    · exact ⟨Finsupp.lapply r, h, Finsupp.single_eq_same, fun a ha => zero_coord hr ha⟩
  have hfg : f (g-z) = 0 := by rw [map_sub, hg, hf, sub_self]
  let d := (LinearEquiv.transvection hfg).toAddEquiv
  refine ⟨d, fun a ha => ?_, ?_⟩
  · change a + f a • (g-z) = a
    simp [hzero a ha]
  · change z + f z • (g-z) = g
    rw [hf, one_smul, add_comm, sub_add_cancel]

private theorem fix_supported_insert {I : Type w} {J : Set I} {r : I}
    (e : Vect I ≃+ Vect I) (hJ : ∀ a ∈ supported J, e a = a)
    (hr : e (Finsupp.single r 1) = Finsupp.single r 1) :
    ∀ a ∈ supported (insert r J), e a = a := by
  classical
  intro a ha
  let g : Vect I := Finsupp.single r 1
  let b := a - a r • g
  have hb : b ∈ supported J := by
    intro i hi
    by_contra hiJ
    apply (Finsupp.mem_support_iff.mp hi)
    change a i - (a r • g) i = 0
    by_cases hir : i = r
    · subst i
      simp [g, Finsupp.smul_apply]
    · have hia : a i = 0 := Finsupp.notMem_support_iff.mp fun hm =>
        (ha hm).elim hir hiJ
      simp [g, Finsupp.smul_apply, hir, hia]
  have hab : a = b + a r • g := (sub_add_cancel _ _).symm
  conv_lhs => rw [hab, map_add, hJ b hb, ZMod.map_smul e, hr]
  exact hab.symm

private theorem repair_automorphism {I : Type w} {J R : Set I} {r : I}
    (hJR : J ⊆ R) (hr : r ∉ R) (e : Vect I ≃+ Vect I) (s : Vect I → Vect I)
    (hz : e (Finsupp.single r 1) ∉ supported R)
    (hfix : ∀ x ∈ onIndices J, (chartEquiv e s : vec (Vect I) ≃[lang.{u,v}] _) x = x) :
    ∃ τ : vec (Vect I) ≃[lang.{u,v}] vec (Vect I),
      (∀ x ∈ onIndices (insert r J), τ ((chartEquiv e s : _ ≃[lang.{u,v}] _) x) = x) ∧
      ∀ x ∈ onIndices R, τ x = x := by
  classical
  obtain ⟨d, hd, hdg⟩ := find_transvection hr hz
  have he (a : Vect I) (ha : a ∈ supported J) : e a = a :=
    Sum.inl.inj (hfix (Sum.inl a) ha)
  have hs (a : Vect I) (ha : a ∈ supported J) : s a = 0 := by
    have h := hfix (Sum.inr (0,a)) ⟨by simp, ha⟩
    simpa only [map_zero, zero_add] using congrArg Prod.fst (Sum.inr.inj h)
  have hde {a : Vect I} (ha : a ∈ supported (insert r J)) : d (e a) = a := by
    exact fix_supported_insert (e.trans d) (fun a ha => by
      change d (e a) = a
      rw [he a ha, hd a (ha.trans hJR)]) hdg a ha
  let t (b : Vect I) :=
    if d b ∈ supported (insert r J) then -d (s (d b)) else 0
  refine ⟨chartEquiv d t, ?_, ?_⟩
  · rintro (a | ⟨a,b⟩) hx
    · rw [chartEquiv_inl, chartEquiv_inl, hde hx]
    · obtain ⟨ha,hb⟩ := hx
      rw [chartEquiv_inr, chartEquiv_inr, map_add, hde ha, hde hb]
      have ht : t (e b) = -d (s b) := by
        change b ∈ supported (insert r J) at hb
        simp only [t, hde hb, if_pos hb]
      rw [ht, add_neg_cancel_right]
  · rintro (a | ⟨a,b⟩) hx
    · rw [chartEquiv_inl, hd a hx]
    · obtain ⟨ha,hb⟩ := hx
      rw [chartEquiv_inr, hd a ha, hd b hb]
      have ht : t b = 0 := by
        unfold t
        rw [hd b hb]
        split
        next hb' =>
          have hbJ : b ∈ supported J := fun i hi =>
            (hb' hi).elim (fun hir => (hr (hir ▸ hb hi)).elim) id
          rw [hs b hbJ, map_zero, neg_zero]
        next => rfl
      rw [ht, add_zero]

private theorem move_indiscernibles {I : Type w} [Uncountable I]
    {J : Set I} (hJ : J.Countable) {i₁ i₂ : I} (h₁ : i₁ ∉ J) (h₂ : i₁ ≠ i₂)
    {κ : Cardinal.{w}} (hC : IsMonster lang.{u,v} (vec (Vect I)) κ)
    (k : ℕ) (m : Fin k → ℕ) (b : ∀ i, ℕ → Fin (m i) → vec (Vect I))
    (hb : ∀ i, IndiscernibleOver (L := lang.{u,v}) (onIndices J) (b i)) :
    ∃ g : vec (Vect I) ≃[lang.{u,v}] vec (Vect I),
      (∀ x ∈ onIndices (insert i₂ J), g x = x) ∧
      ∀ i j, ∃ σ : vec (Vect I) ≃[lang.{u,v}] vec (Vect I),
        (∀ x ∈ onIndices (insert i₁ J), σ (g x) = g x) ∧
        ∀ t, σ (b i 0 t) = b i j t := by
  classical
  have hauto (i : Fin k) (j : ℕ) :
      ∃ e : Vect I ≃+ Vect I, ∃ s : Vect I → Vect I,
        (∀ x ∈ onIndices J, (chartEquiv e s : _ ≃[lang.{u,v}] _) x = x) ∧
        ∀ t, (chartEquiv e s : _ ≃[lang.{u,v}] _) (b i 0 t) = b i j t := by
    obtain ⟨σ,hσ,hσb⟩ := tuple_automorphism (onIndices_countable hJ) hC (hb i) j
    obtain ⟨e,s,rfl⟩ := chart_equiv_decompose σ
    exact ⟨e,s,hσ,hσb⟩
  choose e s he hs using hauto
  let R : Set I := insert i₁ (insert i₂ J) ∪ ⋃ i, ⋃ j, ⋃ t, (coords (b i j t) : Set I)
  have hR : R.Countable := (hJ.insert i₂ |>.insert i₁).union
    (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun _ => Finset.finite_toSet _ |>.countable)
  let P (i : Fin k) (j : ℕ) : Set (Vect I) := (e i j) ⁻¹' supported R
  have hP (i : Fin k) (j : ℕ) : (P i j).Countable :=
    (supported_countable hR).preimage (e i j).injective
  let Q : Set I := R ∪ ⋃ i, ⋃ j, ⋃ a : P i j, (a.val.support : Set I)
  have hQ : Q.Countable := hR.union (Set.countable_iUnion fun i =>
    Set.countable_iUnion fun j => by
      letI : Countable (P i j) := hP i j
      exact Set.countable_iUnion fun a => a.val.support.finite_toSet.countable)
  have hex : ∃ r, r ∉ Q := by
    by_contra! h
    have hc : (Set.univ : Set I).Countable := Set.eq_univ_of_forall h ▸ hQ
    exact not_countable (Set.countable_univ_iff.mp hc)
  obtain ⟨r, hr⟩ := hex
  have hrR : r ∉ R := fun h => hr (Or.inl h)
  have hJR : J ⊆ R := fun _ h => Or.inl (Or.inr (Or.inr h))
  have hRi₁ : i₁ ∈ R := Or.inl (Or.inl rfl)
  have hRi₂ : i₂ ∈ R := Or.inl (Or.inr (Or.inl rfl))
  have hz (i : Fin k) (j : ℕ) : e i j (Finsupp.single r 1) ∉ supported R := by
    intro hz
    let a : P i j := ⟨Finsupp.single r 1,hz⟩
    apply hr
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
      Set.mem_iUnion.mpr ⟨a, Finsupp.mem_support_iff.mpr (by simp [a])⟩⟩⟩)
  let p := _root_.Equiv.swap i₁ r
  let g : vec (Vect I) ≃[lang.{u,v}] vec (Vect I) := chartEquiv (Finsupp.domCongr p) (fun _ => 0)
  have hpg {a : Vect I} {K : Set I} (ha : a ∈ supported K)
      (hp : ∀ x ∈ K, p x = x) : Finsupp.domCongr p a = a := perm_fixed p ha hp
  have hpg' : ∀ x ∈ insert i₂ J, p x = x := by
    intro x hx
    apply _root_.Equiv.swap_apply_of_ne_of_ne
    · exact fun h => (hx.elim (fun h' => h₂ (h.symm.trans h')) (fun h' => h₁ (h ▸ h')))
    · exact fun h => hrR (h ▸ (hx.elim (fun hi => hi.symm ▸ hRi₂) (hJR ·)))
  have hmap : Set.MapsTo p (insert i₁ J) (insert r J) := by
    intro x hx
    rcases hx with hx | hx
    · subst x
      simp [p]
    · have hp : p x = x := _root_.Equiv.swap_apply_of_ne_of_ne
        (fun h => h₁ (h ▸ hx)) (fun h => hrR (h ▸ hJR hx))
      rw [hp]
      exact Or.inr hx
  refine ⟨g, ?_, fun i j => ?_⟩
  · rintro (a | ⟨a,b⟩) hx
    · rw [show g = chartEquiv (Finsupp.domCongr p) (fun _ => 0) from rfl,
        chartEquiv_inl, hpg hx hpg']
    · obtain ⟨ha,hb⟩ := hx
      rw [show g = chartEquiv (Finsupp.domCongr p) (fun _ => 0) from rfl,
        chartEquiv_inr, hpg ha hpg', hpg hb hpg', add_zero]
  · obtain ⟨τ, hτ, hτR⟩ := repair_automorphism hJR hrR (e i j) (s i j) (hz i j) (he i j)
    refine ⟨τ.comp (chartEquiv (e i j) (s i j)), ?_, ?_⟩
    · intro x hx
      have hgx : g x ∈ onIndices (insert r J) := by
        rcases x with a | ⟨a,b⟩
        · exact support_subset_of_perm_fixed p hx hmap
        · obtain ⟨ha,hb⟩ := hx
          change (Finsupp.domCongr p a + 0) ∈ supported (insert r J) ∧
            Finsupp.domCongr p b ∈ supported (insert r J)
          rw [add_zero]
          exact ⟨support_subset_of_perm_fixed p ha hmap, support_subset_of_perm_fixed p hb hmap⟩
      exact hτ (g x) hgx
    · intro t
      rw [FirstOrder.Language.Equiv.comp_apply, hs i j t]
      exact hτR _ (onIndices_iff.mpr (fun y hy => Or.inr (Set.mem_iUnion.mpr
        ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨t,hy⟩⟩⟩)))

private theorem chart_independent {I : Type w} [Uncountable I]
    {J : Set I} (hJ : J.Countable) {i₁ i₂ : I} (h₁ : i₁ ∉ J) (h₂ : i₁ ≠ i₂)
    {κ : Cardinal.{w}} (hC : IsMonster lang.{u,v} (vec (Vect I)) κ) :
    IndependentOver lang.{u,v} (onIndices J) (onIndices (insert i₁ J))
      (onIndices (insert i₂ J)) :=
  independent_of_automorphisms
    (fun _ hx => onIndices_iff.mpr ((onIndices_iff.mp hx).trans (Set.subset_insert _ _)))
    (move_indiscernibles hJ h₁ h₂ hC)


private noncomputable def permChart {I : Type w} (p : _root_.Equiv.Perm I) :
    vec (Vect I) ≃[lang.{u,v}] vec (Vect I) :=
  chartEquiv (Finsupp.domCongr p) (fun _ => 0)

private theorem permChart_fixes {I : Type w} {J : Set I} {p : _root_.Equiv.Perm I}
    (hp : ∀ i ∈ J, p i = i) {x : vec (Vect I)} (hx : x ∈ onIndices J) :
    (permChart p : vec (Vect I) ≃[lang.{u,v}] vec (Vect I)) x = x := by
  rcases x with a | ⟨a,b⟩
  · exact congrArg Sum.inl (perm_fixed p hx hp)
  · obtain ⟨ha,hb⟩ := hx
    unfold permChart
    rw [chartEquiv_inr, perm_fixed p ha hp, perm_fixed p hb hp, add_zero]

private theorem permChart_maps {I : Type w} {J K : Set I} {p : _root_.Equiv.Perm I}
    (hp : Set.MapsTo p J K) {x : vec (Vect I)} (hx : x ∈ onIndices J) :
    ((permChart p : vec (Vect I) ≃[lang.{u,v}] vec (Vect I))) x ∈ onIndices K := by
  rcases x with a | ⟨a,b⟩
  · exact support_subset_of_perm_fixed p hx hp
  · obtain ⟨ha,hb⟩ := hx
    unfold permChart
    rw [chartEquiv_inr, add_zero]
    exact ⟨support_subset_of_perm_fixed p ha hp, support_subset_of_perm_fixed p hb hp⟩

private theorem relocate_finset {I : Type w} {D J : Set I} (hDJ : D ⊆ J)
    (hJ : (J \ D).Infinite) (E : Finset I) :
    ∃ p : _root_.Equiv.Perm I, (∀ x ∈ D, p x = x) ∧ Set.MapsTo p (E : Set I) J := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨_root_.Equiv.refl _, fun _ _ => rfl, fun x hx => False.elim (Finset.notMem_empty x hx)⟩
  | @insert a E ha ih =>
    obtain ⟨p,hp,he⟩ := ih
    by_cases hpa : p a ∈ J
    · refine ⟨p,hp,fun x hx => ?_⟩
      rw [Finset.coe_insert] at hx
      rcases hx with hx | hx
      · rwa [hx]
      · exact he hx
    · obtain ⟨y, hy, hyE⟩ := hJ.exists_notMem_finset (E.image p)
      have hswap (x : I) (hx : x ∈ E) : _root_.Equiv.swap (p a) y (p x) = p x :=
        _root_.Equiv.swap_apply_of_ne_of_ne (fun h => hpa (h ▸ he hx))
          (fun h => hyE (Finset.mem_image.mpr ⟨x,hx,h⟩))
      refine ⟨p.trans (_root_.Equiv.swap (p a) y), fun x hx => ?_, fun x hx => ?_⟩
      · change _root_.Equiv.swap (p a) y (p x) = x
        rw [hp x hx]
        exact _root_.Equiv.swap_apply_of_ne_of_ne
          (fun h => hpa (h ▸ hDJ hx)) (fun h => hy.2 (h ▸ hx))
      · rw [Finset.coe_insert] at hx
        rcases hx with hx | hx
        · subst x
          change _root_.Equiv.swap (p a) y (p a) ∈ J
          rw [_root_.Equiv.swap_apply_left]
          exact hy.1
        · change _root_.Equiv.swap (p a) y (p x) ∈ J
          rw [hswap x hx]
          exact he hx

private theorem onIndices_mono {I : Type w} {J K : Set I} (h : J ⊆ K) :
    onIndices J ⊆ onIndices K :=
  fun _ hx => onIndices_iff.mpr ((onIndices_iff.mp hx).trans h)

private def chartSubstructure {I : Type w} (J : Set I) :
    lang.{u,v}.Substructure (vec (Vect I)) where
  carrier := onIndices J
  fun_mem := by
    classical
    rintro n ⟨f⟩ x hx
    have hproj (i : Fin n) : projV (x i) ∈ supported J := by
      have hi := hx i
      rcases h : x i with a | ⟨a,b⟩
      · rw [h] at hi
        exact hi
      · rw [h] at hi
        exact hi.2
    have hadd {a b : Vect I} (ha : a ∈ supported J) (hb : b ∈ supported J) :
        a + b ∈ supported J := fun i hi =>
      (Finset.mem_union.mp (Finsupp.support_add hi)).elim (ha ·) (hb ·)
    cases f with
    | zero => change (0 : Vect I) ∈ supported J; simp [supported]
    | proj => exact hproj 0
    | add => exact hadd (hproj 0) (hproj 1)
    | act =>
      change actV (x 0) (projV (x 1)) ∈ onIndices J
      have h0 := hx 0
      rcases h : x 0 with a | ⟨a,b⟩
      · rw [h] at h0
        exact h0
      · rw [h] at h0
        exact ⟨hadd h0.1 (hproj 1), h0.2⟩

private noncomputable def chartElementary {I : Type w} {J : Set I} (hJ : J.Infinite) :
    lang.{u,v}.ElementarySubstructure (vec (Vect I)) := by
  classical
  refine (chartSubstructure J).toElementarySubstructure ?_
  intro n φ x a ha
  let D : Finset I := Finset.univ.biUnion (fun i : Fin n => coords (x i).val)
  have hD : (D : Set I) ⊆ J := by
    intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
    exact onIndices_iff.mp (x j).property hj
  obtain ⟨p,hp,hpa⟩ := relocate_finset hD (hJ.sdiff D.finite_toSet) (coords a)
  let σ : vec (Vect I) ≃[lang.{u,v}] vec (Vect I) := permChart p
  have hσa : σ a ∈ onIndices J := permChart_maps hpa (onIndices_iff.mpr (Set.Subset.rfl))
  have hσx (i : Fin n) : σ (x i).val = (x i).val :=
    permChart_fixes hp (onIndices_iff.mpr (fun _ hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩))
  refine ⟨⟨σ a,hσa⟩, ?_⟩
  have h := (σ.toElementaryEmbedding.map_boundedFormula φ default
    (Fin.snoc (Subtype.val ∘ x) a)).mpr ha
  rw [Fin.comp_snoc] at h
  simp only [FirstOrder.Language.Equiv.coe_toElementaryEmbedding] at h
  have hv : (⇑σ ∘ default : Empty → vec (Vect I)) = default := Subsingleton.elim _ _
  have hx : ⇑σ ∘ Subtype.val ∘ x = Subtype.val ∘ x := funext hσx
  rwa [hv, hx] at h


private abbrev pSymbol : lang.{u,v}.Functions 1 := ⟨Sym.proj⟩
private abbrev aSymbol : lang.{u,v}.Functions 2 := ⟨Sym.add⟩

private def fiberSentence : lang.{u,v}.Sentence :=
  .all (.ex (let a : lang.{u,v}.Term (Empty ⊕ Fin 2) := .var (.inr 0)
    let b : lang.{u,v}.Term (Empty ⊕ Fin 2) := .var (.inr 1)
    let p (x : lang.{u,v}.Term (Empty ⊕ Fin 2)) :=
      Term.func pSymbol (fun _ => x)
    (p b).bdEqual (p a) ⊓ ((p b).bdEqual b).not))

private theorem fiberSentence_iff {C : Type w} [lang.{u,v}.Structure C] :
    C ⊨ fiberSentence.{u,v} ↔ ∀ x : C, ∃ y : C,
      Structure.funMap pSymbol (fun _ => y) = Structure.funMap pSymbol (fun _ => x) ∧
        Structure.funMap pSymbol (fun _ => y) ≠ y := by
  simp [fiberSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, Fin.snoc_zero, Fin.snoc]

private theorem chart_fiberSentence (V : Type w) [AddCommGroup V] :
    vec V ⊨ fiberSentence.{u,v} := by
  rw [fiberSentence_iff]
  intro x
  refine ⟨Sum.inr (0,projV x), rfl, ?_⟩
  change Sum.inl (projV x) ≠ Sum.inr (0,projV x)
  simp

private theorem basisVector_mem {I : Type w} {J : Set I} {i : I} (hi : i ∈ J) :
    Finsupp.single i (1 : F) ∈ supported J := by
  change ↑(Finsupp.single i (1 : F)).support ⊆ J
  simpa [Finsupp.support_single i one_ne_zero] using hi

private theorem mixed_vector_algebraic {I : Type w} {J : Set I} (i₁ i₂ : I) :
    Sum.inl ((Finsupp.single i₁ 1 : Vect I) + Finsupp.single i₂ 1) ∈
      algebraicClosure lang.{u,v} (onIndices (insert i₁ J) ∪ onIndices (insert i₂ J)) := by
  let A := onIndices (insert i₁ J) ∪ onIndices (insert i₂ J)
  let v₁ : Vect I := Finsupp.single i₁ 1
  let v₂ : Vect I := Finsupp.single i₂ 1
  let a₁ : A := ⟨Sum.inl v₁, Or.inl (basisVector_mem (Set.mem_insert _ _))⟩
  let a₂ : A := ⟨Sum.inl v₂, Or.inr (basisVector_mem (Set.mem_insert _ _))⟩
  refine ⟨{Sum.inl (v₁+v₂)}, ?_, Set.finite_singleton _, rfl⟩
  change A.Definable lang.{u,v} {x : Fin 1 → vec (Vect I) | x 0 ∈ {Sum.inl (v₁+v₂)}}
  refine Set.definable_iff_exists_formula_sum.mpr ⟨?_, ?_⟩
  · exact (Term.var (Sum.inr 0)).equal (Term.func aSymbol
      ![Term.var (Sum.inl a₁), Term.var (Sum.inl a₂)])
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Formula.realize_equal,
      Term.realize_var, Term.realize_func, Sum.elim_inr]
    rfl

private theorem fiber_not_algebraic {I : Type w} [Infinite I] {J K : Set I}
    {b : Vect I} (hJ : b ∉ supported J) (hK : b ∉ supported K) (a : Vect I) :
    Sum.inr (a,b) ∉ algebraicClosure lang.{u,v} (onIndices J ∪ onIndices K) := by
  classical
  rintro ⟨X,hX,hfin,ha⟩
  have orbit (c : Vect I) : Sum.inr (a+c,b) ∈ X := by
    let s (d : Vect I) := if d = b then c else 0
    let σ : vec (Vect I) ≃[lang.{u,v}] vec (Vect I) := chartEquiv (AddEquiv.refl _) s
    have fix {D : Set I} (hD : b ∉ supported D) :
        ∀ x ∈ onIndices D, σ x = x := by
      rintro (v | ⟨v,d⟩) hx
      · rfl
      · have hdb : d ≠ b := fun h => hD (h ▸ hx.2)
        change Sum.inr (v + s d,d) = Sum.inr (v,d)
        simp [s,hdb]
    have hx := map_mem_definable hX σ (fun x hx => hx.elim (fix hJ x) (fix hK x))
      (a := fun _ => Sum.inr (a,b)) ha
    change σ (Sum.inr (a,b)) ∈ X at hx
    change Sum.inr (a + s b,b) ∈ X at hx
    simpa [s] using hx
  let f (i : I) : vec (Vect I) := Sum.inr (a + Finsupp.single i 1,b)
  have hf : Function.Injective f := by
    intro i j h
    have hs : (Finsupp.single i 1 : Vect I) = Finsupp.single j 1 :=
      add_left_cancel (congrArg Prod.fst (Sum.inr.inj h))
    have h' := congrArg (fun x : Vect I => x i) hs
    by_contra hij
    simp [Finsupp.single_eq_of_ne hij] at h'
  exact (Set.infinite_range_of_injective hf)
    (hfin.subset (Set.range_subset_iff.mpr fun i => orbit (Finsupp.single i 1)))

private theorem closure_missing_fiber {I : Type w} [Infinite I] {J : Set I}
    {i₁ i₂ : I} (h₁ : i₁ ∉ J) (h₂ : i₂ ∉ J) (hne : i₁ ≠ i₂)
    (S : lang.{u,v}.Substructure (vec (Vect I)))
    (hS : (S : Set (vec (Vect I))) =
      algebraicClosure lang.{u,v} (onIndices (insert i₁ J) ∪ onIndices (insert i₂ J))) :
    ¬ S ⊨ fiberSentence.{u,v} := by
  classical
  let b : Vect I := Finsupp.single i₁ 1 + Finsupp.single i₂ 1
  have hleft : b ∉ supported (insert i₁ J) := by
    intro hb
    have hi : i₂ ∈ b.support := Finsupp.mem_support_iff.mpr (by simp [b,hne.symm])
    exact (hb hi).elim (fun h => hne h.symm) h₂
  have hright : b ∉ supported (insert i₂ J) := by
    intro hb
    have hi : i₁ ∈ b.support := Finsupp.mem_support_iff.mpr (by simp [b,hne])
    exact (hb hi).elim hne h₁
  have hx : Sum.inl b ∈ (S : Set (vec (Vect I))) := by
    rw [hS]
    exact mixed_vector_algebraic (J := J) i₁ i₂
  let x : S := ⟨Sum.inl b,hx⟩
  intro h
  obtain ⟨y,hy,hyne⟩ := fiberSentence_iff.mp h x
  have hproj : Sum.inl (projV y.val) = Sum.inl b := congrArg Subtype.val hy
  have hne' : Sum.inl (projV y.val) ≠ y.val := fun h' => hyne (Subtype.ext h')
  have hyS : y.val ∈ (S : Set (vec (Vect I))) := y.property
  rw [hS] at hyS
  rcases hy' : y.val with a | ⟨a,c⟩
  · exact hne' (by rw [hy']; rfl)
  · rw [hy'] at hproj hyS
    have hc : c = b := Sum.inl.inj hproj
    subst c
    exact fiber_not_algebraic hleft hright a hyS

private abbrev Index : Type w := ℕ ⊕ (Bool ⊕ (ℵ₁ : Cardinal.{w}).out)

private abbrev chartTheory : lang.{u,v}.Theory :=
  lang.completeTheory (vec (Vect (Index.{w})))

private theorem index_mk : #Index.{w} = ℵ₁ := by
  have hIndex : #Index.{w} = ℵ₀ + (2 + (ℵ₁ : Cardinal.{w})) := by
    simp [Index, Cardinal.mk_sum]
  rw [hIndex]
  have h : (ℵ₀ : Cardinal.{w}) ≤ ℵ₁ := aleph0_lt_aleph_one.le
  rw [Cardinal.add_eq_max' h, max_eq_right (le_trans (ofNat_le_aleph0 (n := 2)) h),
    Cardinal.add_eq_max' h, max_eq_right h]

private instance index_uncountable : Uncountable Index.{w} :=
  Cardinal.aleph0_lt_mk_iff.mp (index_mk.symm ▸ aleph0_lt_aleph_one)

private theorem vect_mk {I : Type w} [Infinite I] : #(Vect I) = #I := by
  change #(I →₀ F) = #I
  rw [Cardinal.mk_finsupp_lift_of_infinite, Cardinal.lift_uzero, max_eq_left]
  simpa [Cardinal.mk_fintype F] using
    (natCast_le_aleph0 (n := Fintype.card F)).trans (aleph0_le_mk I)

private theorem chart_mk (V : Type w) (hV : ℵ₀ ≤ #V) : #(vec V) = #V := by
  simp only [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id]
  rw [Cardinal.mul_eq_max hV hV, max_self, Cardinal.add_eq_max hV, max_self]

private def symbolCode : lang.{u,v}.Symbols → Fin 4
  | .inl ⟨_, ⟨Sym.zero⟩⟩ => 0
  | .inl ⟨_, ⟨Sym.proj⟩⟩ => 1
  | .inl ⟨_, ⟨Sym.add⟩⟩ => 2
  | .inl ⟨_, ⟨Sym.act⟩⟩ => 3
  | .inr ⟨_, x⟩ => PEmpty.elim x

private theorem symbolCode_injective : Function.Injective (symbolCode.{u,v}) := by
  rintro (⟨_, ⟨f⟩⟩ | ⟨_, r⟩) (⟨_, ⟨g⟩⟩ | ⟨_, s⟩) h
  · cases f <;> cases g <;> first | rfl | nomatch h
  · exact PEmpty.elim s
  · exact PEmpty.elim r
  · exact PEmpty.elim r

private theorem chart_lang_bound : Cardinal.lift.{w} lang.{u,v}.card <
    Cardinal.lift.{max u v} (ℵ₁ : Cardinal.{w}) := by
  have hs : Cardinal.lift.{0} #lang.{u,v}.Symbols ≤ Cardinal.lift.{max u v} #(Fin 4) :=
    Cardinal.lift_mk_le'.mpr ⟨⟨symbolCode.{u,v},symbolCode_injective.{u,v}⟩⟩
  have h : lang.{u,v}.card ≤ 4 := by simpa [Language.card] using hs
  have hl : Cardinal.lift.{w} lang.{u,v}.card ≤ 4 := by
    simpa using (Cardinal.lift_le.{w}.mpr h)
  exact hl.trans_lt (by simpa using (show (4 : Cardinal.{max u v w}) < ℵ₁ from
    (natCast_le_aleph0 (n := 4)).trans_lt aleph0_lt_aleph_one))

private theorem chart_transfer {M : Type*} [lang.{u,v}.Structure M]
    [M ⊨ (chartTheory.{u,v,w} : lang.{u,v}.Theory)] {α : Type*} [Finite α] (φ : lang.Formula α)
    (h : ∀ x : α → vec (Vect Index.{w}), φ.Realize x) :
    ∀ x : α → M, φ.Realize x := by
  let ψ : lang.Sentence := (φ.relabel (Sum.inr : α → Empty ⊕ α)).iAlls α
  have hm : vec (Vect Index.{w}) ⊨ ψ := by
    simpa [ψ, Sentence.Realize] using h
  have hM : M ⊨ ψ := Theory.realize_sentence_of_mem chartTheory.{u,v,w} (by exact hm)
  simpa [ψ, Sentence.Realize] using hM

private abbrev zSymbol : lang.{u,v}.Functions 0 := ⟨Sym.zero⟩
private abbrev rSymbol : lang.{u,v}.Functions 2 := ⟨Sym.act⟩

private def tZero {α : Type*} : lang.{u,v}.Term α := .func zSymbol default
private def tProj {α : Type*} (a : lang.{u,v}.Term α) : lang.Term α :=
  .func pSymbol (fun _ => a)
private def tAdd {α : Type*} (a b : lang.{u,v}.Term α) : lang.Term α :=
  .func aSymbol ![a,b]
private def tAct {α : Type*} (a b : lang.{u,v}.Term α) : lang.Term α :=
  .func rSymbol ![a,b]

private def mZero {M : Type*} [lang.{u,v}.Structure M] : M :=
  Structure.funMap (zSymbol : lang.{u,v}.Functions 0) default
private def mProj {M : Type*} [lang.{u,v}.Structure M] (x : M) : M :=
  Structure.funMap (pSymbol : lang.{u,v}.Functions 1) (fun _ => x)
private def mAdd {M : Type*} [lang.{u,v}.Structure M] (x y : M) : M :=
  Structure.funMap (aSymbol : lang.{u,v}.Functions 2) ![x,y]
private def mAct {M : Type*} [lang.{u,v}.Structure M] (x y : M) : M :=
  Structure.funMap (rSymbol : lang.{u,v}.Functions 2) ![x,y]

private theorem realize_tZero {M α : Type*} [lang.{u,v}.Structure M] (x : α → M) :
    (tZero : lang.{u,v}.Term α).realize x = mZero (M := M) := by
  unfold tZero mZero
  rw [Term.realize_func]
  congr
  exact Subsingleton.elim _ _

private theorem realize_tProj {M α : Type*} [lang.{u,v}.Structure M]
    (a : lang.{u,v}.Term α) (x : α → M) :
    (tProj a).realize x = mProj (a.realize x) := rfl

private theorem realize_tAdd {M α : Type*} [lang.{u,v}.Structure M]
    (a b : lang.{u,v}.Term α) (x : α → M) :
    (tAdd a b).realize x = mAdd (a.realize x) (b.realize x) := by
  unfold tAdd mAdd
  rw [Term.realize_func]
  congr
  funext i
  fin_cases i <;> rfl

private theorem realize_tAct {M α : Type*} [lang.{u,v}.Structure M]
    (a b : lang.{u,v}.Term α) (x : α → M) :
    (tAct a b).realize x = mAct (a.realize x) (b.realize x) := by
  unfold tAct mAct
  rw [Term.realize_func]
  congr
  funext i
  fin_cases i <;> rfl

private def lawsFormula : lang.{u,v}.Formula (Fin 3) :=
  let x : lang.{u,v}.Term (Fin 3) := .var 0
  let y : lang.{u,v}.Term (Fin 3) := .var 1
  let z : lang.{u,v}.Term (Fin 3) := .var 2
  (tProj (tProj x)).equal (tProj x) ⊓
  (tProj tZero).equal tZero ⊓
  (tProj (tAdd x y)).equal (tAdd x y) ⊓
  (tAdd (tProj x) (tProj y)).equal (tAdd x y) ⊓
  (tAdd x tZero).equal (tProj x) ⊓
  (tAdd x x).equal tZero ⊓
  (tAdd x y).equal (tAdd y x) ⊓
  (tAdd (tAdd x y) z).equal (tAdd x (tAdd y z)) ⊓
  (tAct x (tProj y)).equal (tAct x y) ⊓
  (tAct x tZero).equal x ⊓
  (tAct (tAct x y) z).equal (tAct x (tAdd y z)) ⊓
  (tProj (tAct x y)).equal (tProj x) ⊓
  ((tProj x).equal x).imp ((tAct x y).equal x) ⊓
  ((tProj x).equal x).not.imp (((tProj (tAct x y)).equal (tAct x y)).not) ⊓
  ((tProj x).equal x).not.imp (((tAct x y).equal (tAct x z)).imp ((tProj y).equal (tProj z)))

private theorem chart_valid_laws {I : Type w} (e : Fin 3 → vec (Vect I)) :
    lawsFormula.{u,v}.Realize e := by
  have hTwo (a : Vect I) : a + a = 0 := by
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul F, show ((2 : ℕ) : F) = 0 by decide, zero_smul]
  simp only [lawsFormula, Formula.realize_inf, Formula.realize_equal, Formula.realize_imp,
    Formula.realize_not, realize_tZero, realize_tProj, realize_tAdd, realize_tAct, Term.realize_var]
  rcases h₀ : e 0 with a | ⟨a,b⟩ <;>
    rcases h₁ : e 1 with c | ⟨c,d⟩ <;>
    rcases h₂ : e 2 with e' | ⟨e',f⟩ <;>
    simp [h₀,h₁,h₂,mZero,mProj,mAdd,mAct,Structure.funMap,evalSym,actV,projV,
      add_comm, add_left_comm, add_assoc,hTwo]

private def transFormula : lang.{u,v}.Formula (Fin 2) :=
  let x : lang.{u,v}.Term (Fin 2) := .var 0
  let y : lang.{u,v}.Term (Fin 2) := .var 1
  let x' : lang.{u,v}.Term (Fin 2 ⊕ Fin 1) := .var (.inl 0)
  let y' : lang.{u,v}.Term (Fin 2 ⊕ Fin 1) := .var (.inl 1)
  let a : lang.{u,v}.Term (Fin 2 ⊕ Fin 1) := .var (.inr 0)
  (((tProj x).equal (tProj y) ⊓ ((tProj x).equal x).not) ⊓ ((tProj y).equal y).not).imp
    ((tAct x' a).bdEqual y').ex

private theorem realize_transFormula {M : Type*} [lang.{u,v}.Structure M] (e : Fin 2 → M) :
    transFormula.{u,v}.Realize e ↔
      ((mProj (e 0) = mProj (e 1) ∧ mProj (e 0) ≠ e 0) ∧ mProj (e 1) ≠ e 1) →
        ∃ a : M, mAct (e 0) a = e 1 := by
  simp [transFormula, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.equal, Term.realize_relabel, realize_tProj, realize_tAct, Fin.snoc_zero]

private theorem chart_valid_trans {I : Type w} (e : Fin 2 → vec (Vect I)) :
    transFormula.{u,v}.Realize e := by
  rw [realize_transFormula]
  rintro ⟨⟨he,hn₀⟩,hn₁⟩
  rcases h₀ : e 0 with a | ⟨a,b⟩
  · rw [h₀] at hn₀
    exact (hn₀ rfl).elim
  rcases h₁ : e 1 with c | ⟨c,d⟩
  · rw [h₁] at hn₁
    exact (hn₁ rfl).elim
  rw [h₀,h₁] at he
  have h : b = d := Sum.inl.inj he
  refine ⟨Sum.inl (c-a), ?_⟩
  change (Sum.inr (a + (c-a),b) : vec (Vect I)) = Sum.inr (c,d)
  rw [add_comm a, sub_add_cancel,h]

private theorem chart_representation {M : Type w'} [lang.{u,v}.Structure M]
    [M ⊨ chartTheory.{u,v,w}] :
    ∃ I : Type w', Nonempty (vec (Vect I) ≃[lang.{u,v}] M) := by
  classical
  let p : M → M := mProj
  let a : M → M → M := mAdd
  let r : M → M → M := mAct
  let z : M := mZero
  have laws (x y t : M) := chart_transfer lawsFormula (chart_valid_laws (I := Index.{w})) ![x,y,t]
  simp only [lawsFormula, Formula.realize_inf, Formula.realize_equal, Formula.realize_imp,
    Formula.realize_not, realize_tZero, realize_tProj, realize_tAdd, realize_tAct,
    Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at laws
  have hp (x : M) : p (p x) = p x := by have := laws x x x; tauto
  have hz : p z = z := by have := laws z z z; tauto
  have hpa (x y : M) : p (a x y) = a x y := by have := laws x y x; tauto
  have hap (x y : M) : a (p x) (p y) = a x y := by have := laws x y x; tauto
  have haz (x : M) : a x z = p x := by have := laws x x x; tauto
  have haa (x : M) : a x x = z := by have := laws x x x; tauto
  have hac (x y : M) : a x y = a y x := by have := laws x y x; tauto
  have hassoc (x y t : M) : a (a x y) t = a x (a y t) := by have := laws x y t; tauto
  have hrp (x y : M) : r x (p y) = r x y := by have := laws x y x; tauto
  have hrz (x : M) : r x z = x := by have := laws x x x; tauto
  have hrr (x y t : M) : r (r x y) t = r x (a y t) := by have := laws x y t; tauto
  have hpr (x y : M) : p (r x y) = p x := by have := laws x y x; tauto
  have hrfix (x y : M) (h : p x = x) : r x y = x := by have := laws x y x; tauto
  have hrfib (x y : M) (h : p x ≠ x) : p (r x y) ≠ r x y := by have := laws x y x; tauto
  have hrfree (x y t : M) (h : p x ≠ x) (he : r x y = r x t) : p y = p t := by
    have := laws x y t
    tauto
  have htrans (x y : M) (hxy : p x = p y) (hx : p x ≠ x) (hy : p y ≠ y) :
      ∃ v : M, r x v = y :=
    (realize_transFormula ![x,y]).mp
      (chart_transfer transFormula (chart_valid_trans (I := Index.{w})) ![x,y]) ⟨⟨hxy,hx⟩,hy⟩
  let V := {x : M // p x = x}
  letI : Zero V := ⟨⟨z,hz⟩⟩
  letI : Add V := ⟨fun x y => ⟨a x.val y.val,hpa _ _⟩⟩
  letI : Neg V := ⟨id⟩
  letI : AddGroup V := AddGroup.ofRightAxioms
    (fun x y t => Subtype.ext (hassoc x.val y.val t.val))
    (fun x => Subtype.ext ((haz x.val).trans x.property))
    (fun x => Subtype.ext (haa x.val))
  letI : AddCommGroup V :=
    { ‹AddGroup V› with add_comm := fun x y => Subtype.ext (hac x.val y.val) }
  letI : Module F V := AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]
    exact Subtype.ext (haa x.val))
  have hfiber : M ⊨ fiberSentence.{u,v} := Theory.realize_sentence_of_mem chartTheory.{u,v,w}
    (by exact chart_fiberSentence (Vect Index.{w}))
  choose o ho hn using fun b : V => fiberSentence_iff.mp hfiber b.val
  have hop (b : V) : p (o b) = b.val := (ho b).trans b.property
  let g : vec V → M
    | .inl x => x.val
    | .inr (x,b) => r (o b) x.val
  have gproj (x : vec V) : p (g x) = (projV x).val := by
    rcases x with x | ⟨x,b⟩
    · exact x.property
    · exact (hpr (o b) x.val).trans (hop b)
  have gfib (x b : V) : p (g (.inr (x,b))) ≠ g (.inr (x,b)) :=
    hrfib (o b) x.val (hn b)
  have gbij : Function.Bijective g := by
    constructor
    · rintro (x | ⟨x,b⟩) (y | ⟨y,c⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso
        exact gfib y c (h ▸ x.property)
      · exfalso
        exact gfib x b (h.symm ▸ y.property)
      · have hbc : b = c := Subtype.ext
          ((gproj (.inr (x,b))).symm.trans ((congrArg p h).trans (gproj (.inr (y,c)))))
        subst c
        have hxy : x = y := Subtype.ext (x.property.symm.trans
          ((hrfree (o b) x.val y.val (hn b) h).trans y.property))
        subst y
        rfl
    · intro x
      by_cases hx : p x = x
      · exact ⟨.inl ⟨x,hx⟩,rfl⟩
      · let b : V := ⟨p x,hp x⟩
        obtain ⟨v,hv⟩ := htrans (o b) x (hop b) (hn b) hx
        exact ⟨.inr (⟨p v,hp v⟩,b),(hrp (o b) v).trans hv⟩
  let iso : vec V ≃[lang.{u,v}] M :=
    { toEquiv := _root_.Equiv.ofBijective g gbij
      map_fun' := by
        rintro n ⟨s⟩ x
        change g (evalSym s x) = Structure.funMap (L := lang.{u,v}) (⟨s⟩ : lang.{u,v}.Functions n) (g ∘ x)
        cases s with
        | zero =>
          change z = Structure.funMap (zSymbol : lang.{u,v}.Functions 0) (g ∘ x)
          rw [show g ∘ x = default from Subsingleton.elim _ _]
          rfl
        | proj =>
          rw [show g ∘ x = fun _ => g (x 0) from funext fun i => congrArg (g ∘ x) (Subsingleton.elim i 0)]
          exact (gproj (x 0)).symm
        | add =>
          rw [show g ∘ x = ![g (x 0),g (x 1)] from by funext i; fin_cases i <;> rfl]
          change a (projV (x 0)).val (projV (x 1)).val = a (g (x 0)) (g (x 1))
          rw [← gproj, ← gproj]
          exact hap _ _
        | act =>
          rw [show g ∘ x = ![g (x 0),g (x 1)] from by funext i; fin_cases i <;> rfl]
          change g (actV (x 0) (projV (x 1))) = r (g (x 0)) (g (x 1))
          rw [← hrp, gproj]
          rcases x 0 with c | ⟨c,b⟩
          · exact (hrfix c.val (projV (x 1)).val c.property).symm
          · exact (hrr (o b) c.val (projV (x 1)).val).symm
      map_rel' := fun q => PEmpty.elim q }
  let basis := Module.Free.chooseBasis F V
  exact ⟨_, ⟨iso.comp (chartEquiv basis.repr.symm.toAddEquiv (fun _ => 0))⟩⟩

private theorem chart_index_equiv (I : Type w) (hI : #(vec (Vect I)) = ℵ₁) :
    Nonempty (I ≃ Index.{w}) := by
  have hi : Infinite I := by
    cases finite_or_infinite I with
    | inl h =>
      letI := Fintype.ofFinite I
      letI : Finite (Vect I) := Finite.of_equiv (I → F) Finsupp.equivFunOnFinite.symm
      have hfin : #(vec (Vect I)) < ℵ₀ := Cardinal.lt_aleph0_of_finite _
      rw [hI] at hfin
      exact (hfin.not_ge aleph0_lt_aleph_one.le).elim
    | inr h => exact h
  have he : #(vec (Vect I)) = #I :=
    (chart_mk (Vect I) ((vect_mk (I := I)).symm ▸ aleph0_le_mk I)).trans vect_mk
  exact Cardinal.eq.mp (he.symm.trans (hI.trans index_mk.symm))

private theorem chart_cardinality : #(vec (Vect Index.{w})) = ℵ₁ :=
  (chart_mk (Vect Index.{w}) ((vect_mk (I := Index.{w})).symm ▸ aleph0_le_mk Index.{w})).trans
    (vect_mk.trans index_mk)

private theorem chart_categorical : UncountablyCategorical.{u,v,w} chartTheory.{u,v,w} := by
  let C := Theory.ModelType.of chartTheory.{u,v,w} (vec (Vect Index.{w}))
  have hC : #C = ℵ₁ := chart_cardinality
  refine ⟨ℵ₁, aleph0_lt_aleph_one, ⟨C,hC⟩, ?_⟩
  have realize (M : Theory.ModelType.{u,v,w} chartTheory.{u,v,w}) (hM : #M = ℵ₁) :
      Nonempty (M ≃[lang.{u,v}] C) := by
    obtain ⟨I,⟨e⟩⟩ := chart_representation (M := M)
    obtain ⟨f⟩ := chart_index_equiv I (e.toEquiv.cardinal_eq.trans hM)
    exact ⟨(chartEquiv (Finsupp.domCongr f) (fun _ => 0)).comp e.symm⟩
  intro M N hM hN
  obtain ⟨e⟩ := realize M hM
  obtain ⟨f⟩ := realize N hN
  exact ⟨f.symm.comp e⟩

private theorem exists_outside_countable {I : Type w} [Uncountable I] {D : Set I}
    (hD : D.Countable) : ∃ i, i ∉ D := by
  by_contra! h
  exact not_countable (Set.countable_univ_iff.mp (Set.eq_univ_of_forall h ▸ hD))

private theorem exists_vector_outside {I : Type w} [Uncountable I] {D : Set I}
    (hD : D.Countable) : ∃ a : Vect I, a ∉ supported D := by
  obtain ⟨i,hi⟩ := exists_outside_countable hD
  exact ⟨Finsupp.single i 1, fun h => hi (h (Finsupp.mem_support_iff.mpr (by simp)))⟩

private theorem vector_orbit {I : Type w} [Uncountable I] {D : Set I} (hD : D.Countable)
    {a b : Vect I} (ha : a ∉ supported D) (hb : b ∉ supported D) :
    ∃ e : Vect I ≃+ Vect I, (∀ x ∈ supported D, e x = x) ∧ e a = b := by
  obtain ⟨i,hi⟩ := exists_outside_countable hD
  obtain ⟨ea,hfa,hea⟩ := find_transvection hi ha
  obtain ⟨eb,hfb,heb⟩ := find_transvection hi hb
  refine ⟨ea.trans eb.symm, fun x hx => ?_, ?_⟩
  · change eb.symm (ea x) = x
    rw [hfa x hx]
    exact eb.symm_apply_eq.mpr (hfb x hx).symm
  · change eb.symm (ea a) = b
    rw [hea, ← heb, eb.symm_apply_apply]

private theorem supported_finite {I : Type w} {D : Set I} (hD : D.Finite) :
    (supported D).Finite := by
  classical
  letI := hD.fintype
  let f (a : supported D) (i : D) : F := a.val i
  change Finite (supported D)
  refine Finite.of_injective f ?_
  intro a b h
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ D
  · exact congrFun h ⟨i,hi⟩
  · exact (Finsupp.notMem_support_iff.mp fun ht => hi (a.property ht)).trans
      (Finsupp.notMem_support_iff.mp fun ht => hi (b.property ht)).symm

private theorem chart_fix {I : Type w} {D : Set I} (e : Vect I ≃+ Vect I)
    (s : Vect I → Vect I) (he : ∀ x ∈ supported D, e x = x)
    (hs : ∀ x ∈ supported D, s x = 0) :
    ∀ x ∈ onIndices D, (chartEquiv e s : _ ≃[lang.{u,v}] _) x = x := by
  rintro (x | ⟨x,b⟩) hx
  · rw [chartEquiv_inl, he x hx]
  · change Sum.inr (e x + s b,e b) = Sum.inr (x,b)
    rw [he x hx.1, he b hx.2, hs b hx.2, add_zero]

private theorem formula_finite_support {I : Type w} {A : Set (vec (Vect I))} {J : Set I}
    (hA : A ⊆ onIndices J) (φ : (lang.{u,v}[[A]]).Formula (Fin 1)) :
    ∃ D : Finset I, (D : Set I) ⊆ J ∧
      ∀ (g : vec (Vect I) ≃[lang.{u,v}] vec (Vect I)),
        (∀ x ∈ onIndices (D : Set I), g x = x) →
        ∀ x : vec (Vect I), φ.Realize (fun _ => x) ↔ φ.Realize (fun _ => g x) := by
  classical
  let θ : lang.{u,v}.Formula (A ⊕ Fin 1) := BoundedFormula.constantsVarsEquiv φ
  let d (a : A ⊕ Fin 1) := a.elim (coords ∘ Subtype.val) (fun _ => ∅)
  let D := θ.freeVarFinset.biUnion d
  refine ⟨D, ?_, fun g hg x => ?_⟩
  · intro i hi
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hi
    rcases a with a | a
    · exact onIndices_iff.mp (hA a.property) ha
    · exact (Finset.notMem_empty _ ha).elim
  · let ev (x : vec (Vect I)) : A ⊕ Fin 1 → vec (Vect I) :=
      Sum.elim Subtype.val (fun _ => x)
    have hθ (x : vec (Vect I)) : θ.Realize (ev x) ↔ φ.Realize (fun _ => x) :=
      BoundedFormula.realize_constantsVarsEquiv
    rw [← hθ x, ← hθ (g x), ← g.toElementaryEmbedding.map_formula θ (ev x)]
    let ψ := θ.restrictFreeVar id
    let v : θ.freeVarFinset → vec (Vect I) := fun a => ev (g x) a.val
    have hv (a : θ.freeVarFinset) : v a = (g ∘ ev x) a.val := by
      rcases a with ⟨a | a,ha⟩
      · exact (hg a.val (onIndices_iff.mpr fun i hi =>
          Finset.mem_biUnion.mpr ⟨Sum.inl a,ha,hi⟩)).symm
      · rfl
    exact ((BoundedFormula.realize_restrictFreeVar (φ := θ) (f := id)
      (v := v) (xs := default) (g ∘ ev x) hv).symm.trans
        (BoundedFormula.realize_restrictFreeVar (φ := θ) (f := id)
          (v := v) (xs := default) (ev (g x)) (fun _ => rfl)))

private theorem chart_saturated {I : Type w} [Uncountable I]
    (A : Set (vec (Vect I))) (hA : A.Countable)
    (p : Set ((lang.{u,v}[[A]]).Formula (Fin 1)))
    (hp : ∀ f : Finset ((lang.{u,v}[[A]]).Formula (Fin 1)), ↑f ⊆ p →
      ∃ x : vec (Vect I), ∀ φ ∈ f, φ.Realize (fun _ => x)) :
    ∃ x : vec (Vect I), ∀ φ ∈ p, φ.Realize (fun _ => x) := by
  classical
  let X (φ : (lang.{u,v}[[A]]).Formula (Fin 1)) :=
    {x : vec (Vect I) | φ.Realize (fun _ => x)}
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (X '' p) (by
    intro T hT
    have he (B : T) : ∃ φ ∈ p, X φ = B.val := hT B.property
    choose φ hφ hB using he
    have hf : ↑(Finset.univ.image φ) ⊆ p := by
      intro θ hθ
      obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hθ
      exact hφ B
    obtain ⟨x,hx⟩ := hp (Finset.univ.image φ) hf
    refine ⟨x, Set.mem_sInter.mpr fun B hB' => ?_⟩
    let b : T := ⟨B,hB'⟩
    change x ∈ (b : Set (vec (Vect I)))
    rw [← hB b]
    exact hx _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
  have hmem (φ) (hφ : φ ∈ p) : X φ ∈ U := hU ⟨φ,hφ,rfl⟩
  rcases U.le_cofinite_or_eq_pure with hu | ⟨x,rfl⟩
  · let J : Set I := ⋃ x : A, (coords x.val : Set I)
    letI : Countable A := hA
    have hJ : J.Countable := Set.countable_iUnion fun x => (coords x.val).finite_toSet.countable
    have hAJ : A ⊆ onIndices J := fun x hx =>
      onIndices_iff.mpr fun i hi => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hi⟩
    let Orb (D : Set I) (x : vec (Vect I)) :=
      {y | ∃ g : vec (Vect I) ≃[lang.{u,v}] vec (Vect I),
        (∀ z ∈ onIndices D, g z = z) ∧ g y = x}
    have finish (x : vec (Vect I)) (hx : ∀ D : Finset I, ↑D ⊆ J → Orb D x ∈ U) :
        ∃ x : vec (Vect I), ∀ φ ∈ p, φ.Realize (fun _ => x) := by
      refine ⟨x, fun φ hφ => ?_⟩
      obtain ⟨D,hD,hinv⟩ := formula_finite_support hAJ φ
      obtain ⟨y,hy,⟨g,hg,rfl⟩⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hmem φ hφ) (hx D hD))
      exact (hinv g hg y).mp hy
    have remove (Y : Set (vec (Vect I))) (hY : Y.Finite) : Yᶜ ∈ U :=
      hu (Filter.mem_cofinite.mpr (by simpa using hY))
    let vectors : Set (vec (Vect I)) := Set.range Sum.inl
    let fiber (b : Vect I) : Set (vec (Vect I)) := Set.range fun a : Vect I => Sum.inr (a,b)
    rcases U.mem_or_compl_mem vectors with hv | hv
    · obtain ⟨a,ha⟩ := exists_vector_outside hJ
      refine finish (.inl a) fun D hD => ?_
      have he := remove (Sum.inl '' supported (D : Set I)) ((supported_finite D.finite_toSet).image _)
      apply Filter.mem_of_superset (Filter.inter_mem hv he)
      rintro y ⟨⟨c,rfl⟩,hc⟩
      have hc' : c ∉ supported (D : Set I) := fun h => hc ⟨c,h,rfl⟩
      obtain ⟨e,he,hea⟩ := vector_orbit D.finite_toSet.countable hc' (fun h => ha (h.trans hD))
      exact ⟨chartEquiv e (fun _ => 0),chart_fix.{u,v} e _ he (fun _ _ => rfl),
        (chartEquiv_inl.{u,v} e _ c).trans (congrArg Sum.inl hea)⟩
    · by_cases h : ∃ b, fiber b ∈ U
      · obtain ⟨b,hb⟩ := h
        obtain ⟨a,ha⟩ := exists_vector_outside (hJ.union b.support.finite_toSet.countable)
        refine finish (.inr (a,b)) fun D hD => ?_
        let K : Set I := (D : Set I) ∪ ↑b.support
        have hK : K.Finite := D.finite_toSet.union b.support.finite_toSet
        have he := remove ((fun c : Vect I => (Sum.inr (c,b) : vec (Vect I))) '' supported K)
          ((supported_finite hK).image _)
        apply Filter.mem_of_superset (Filter.inter_mem hb he)
        rintro y ⟨⟨c,rfl⟩,hc⟩
        have hc' : c ∉ supported K := fun h => hc ⟨c,h,rfl⟩
        obtain ⟨e,he,hea⟩ := vector_orbit hK.countable hc'
          (fun h => ha (h.trans (Set.union_subset_union hD Set.Subset.rfl)))
        have heb : e b = b := he b Set.subset_union_right
        refine ⟨chartEquiv e (fun _ => 0),chart_fix.{u,v} e _ (fun z hz => he z (hz.trans Set.subset_union_left))
          (fun _ _ => rfl), ?_⟩
        rw [chartEquiv_inr.{u,v}, hea, heb, add_zero]
      · obtain ⟨b,hb⟩ := exists_vector_outside hJ
        refine finish (.inr (0,b)) fun D hD => ?_
        let bad := ⋃ d ∈ supported (D : Set I), fiber d
        have hbad : bad ∉ U := fun hh => h
          ((U.finite_biUnion_mem_iff (supported_finite D.finite_toSet)).mp hh |>.imp
            fun _ h' => h'.2)
        have hc := (U.mem_or_compl_mem bad).resolve_left hbad
        apply Filter.mem_of_superset (Filter.inter_mem hv hc)
        rintro (c | ⟨a,c⟩) ⟨h₁,h₂⟩
        · exact False.elim (h₁ ⟨c,rfl⟩)
        · have hc' : c ∉ supported (D : Set I) := fun h =>
            h₂ (Set.mem_iUnion₂.mpr ⟨c,h,⟨a,rfl⟩⟩)
          obtain ⟨e,he,heb⟩ := vector_orbit D.finite_toSet.countable hc' (fun h => hb (h.trans hD))
          let s (d : Vect I) := if d = c then -(e a) else 0
          refine ⟨chartEquiv e s,chart_fix.{u,v} e s he (fun d hd => ?_), ?_⟩
          · have hd' : d ≠ c := fun h => hc' (h ▸ hd)
            simp [s,hd']
          · rw [chartEquiv_inr.{u,v}, heb]
            simp [s]
  · exact ⟨x,fun φ hφ => by
      change x ∈ X φ
      simpa using hmem φ hφ⟩

section Homogeneity

variable {L : FirstOrder.Language.{u,v}} {C : Type w} [L.Structure C]

private def PreservesFormulas (L : FirstOrder.Language.{u,v}) {C : Type w} [L.Structure C]
    (R : Set (C × C)) : Prop :=
  ∀ φ : L.Formula R, φ.Realize (fun r => r.val.1) ↔ φ.Realize (fun r => r.val.2)

private theorem realize_on_graph {R : Set (C × C)} (hR : PreservesFormulas L R)
    {α : Type w'} (φ : L.Formula α) (x y : α → C)
    (hxy : ∀ i, (x i,y i) ∈ R) : φ.Realize x ↔ φ.Realize y := by
  simpa only [Formula.realize_relabel, Function.comp_def] using
    hR (φ.relabel fun i => (⟨(x i,y i),hxy i⟩ : R))

private theorem graph_union {ι : Type*} [Nonempty ι] {R : ι → Set (C × C)}
    (hd : Directed (· ⊆ ·) R) (hR : ∀ i, PreservesFormulas L (R i)) :
    PreservesFormulas L (⋃ i, R i) := by
  classical
  intro φ
  let G := ⋃ i, R i
  let s : Finset (C × C) := φ.freeVarFinset.image Subtype.val
  have hs : ↑s ⊆ G := by
    intro g hg
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hg
    exact r.property
  obtain ⟨i,hi⟩ := hd.exists_mem_subset_of_finset_subset_biUnion hs
  let ψ : L.Formula (φ.freeVarFinset) := φ.restrictFreeVar id
  let x (r : φ.freeVarFinset) := r.val.val.1
  let y (r : φ.freeVarFinset) := r.val.val.2
  have hxy (r : φ.freeVarFinset) : (x r,y r) ∈ R i :=
    hi (Finset.mem_image.mpr ⟨r.val,r.property,rfl⟩)
  have hx : ψ.Realize x ↔ φ.Realize (fun r => r.val.1) :=
    BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := x) (xs := default) (fun r => r.val.1) (fun _ => rfl)
  have hy : ψ.Realize y ↔ φ.Realize (fun r => r.val.2) :=
    BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := y) (xs := default) (fun r => r.val.2) (fun _ => rfl)
  exact hx.symm.trans ((realize_on_graph (hR i) ψ x y hxy).trans hy)

private abbrev RealizesOnePointTypes (L : FirstOrder.Language.{u,v})
    (C : Type w) [L.Structure C] : Prop :=
  ∀ (A : Set C), A.Countable → ∀ p : Set (L[[A]].Formula (Fin 1)),
    (∀ s : Finset (L[[A]].Formula (Fin 1)), ↑s ⊆ p →
      ∃ x : C, ∀ φ ∈ s, φ.Realize (fun _ => x)) →
    ∃ x : C, ∀ φ ∈ p, φ.Realize (fun _ => x)

private theorem graph_extend_left (hsat : RealizesOnePointTypes L C)
    {R : Set (C × C)} (hRc : R.Countable) (hR : PreservesFormulas L R) (a : C) :
    ∃ b : C, PreservesFormulas L (insert (a,b) R) := by
  classical
  let A := Prod.snd '' R
  have hAc : A.Countable := hRc.image _
  let i (r : R) : A := ⟨r.val.2,⟨r.val,r.property,rfl⟩⟩
  let name (φ : L.Formula (R ⊕ Fin 1)) : L[[A]].Formula (Fin 1) :=
    BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.map i id))
  let left (x : C) : R ⊕ Fin 1 → C := Sum.elim (fun r => r.val.1) (fun _ => x)
  let right (x : C) : R ⊕ Fin 1 → C := Sum.elim (fun r => r.val.2) (fun _ => x)
  have hname (φ : L.Formula (R ⊕ Fin 1)) (x : C) :
      (name φ).Realize (fun _ => x) ↔ φ.Realize (right x) := by
    have h : (φ.relabel (Sum.map i id)).Realize
        (Sum.elim (Subtype.val : A → C) (fun _ => x)) ↔
          (name φ).Realize (fun _ => x) := by
      simpa [name, Formula.Realize] using
        (BoundedFormula.realize_constantsVarsEquiv (φ := name φ)
          (v := (fun _ => x)) (xs := default))
    rw [Formula.realize_relabel] at h
    have he : Sum.elim (Subtype.val : A → C) (fun _ => x) ∘ Sum.map i id = right x := by
      funext j
      cases j <;> rfl
    simpa only [he] using h.symm
  let p : Set (L[[A]].Formula (Fin 1)) :=
    {ψ | ∃ φ : L.Formula (R ⊕ Fin 1), φ.Realize (left a) ∧ name φ = ψ}
  have hfin (s : Finset (L[[A]].Formula (Fin 1))) (hs : ↑s ⊆ p) :
      ∃ x : C, ∀ ψ ∈ s, ψ.Realize (fun _ => x) := by
    let seed (j : s) := (hs j.property).choose
    let θ := Formula.iInf seed
    have hθ : θ.Realize (left a) :=
      Formula.realize_iInf.mpr fun j => (hs j.property).choose_spec.1
    have he : (θ.iExs (Fin 1)).Realize (fun r => r.val.1) :=
      Formula.realize_iExs.mpr ⟨fun _ => a,hθ⟩
    obtain ⟨z,hz⟩ := Formula.realize_iExs.mp ((hR (θ.iExs (Fin 1))).mp he)
    have hz' : θ.Realize (right (z 0)) := by
      convert hz using 1
      funext j
      rcases j with j | j
      · rfl
      · exact congrArg z (Subsingleton.elim _ _)
    refine ⟨z 0,fun ψ hψ => ?_⟩
    let j : s := ⟨ψ,hψ⟩
    have hj : name (seed j) = ψ := (hs j.property).choose_spec.2
    rw [← hj]
    exact (hname (seed j) _).mpr (Formula.realize_iInf.mp hz' j)
  obtain ⟨b,hb⟩ := hsat A hAc p hfin
  have htypes (φ : L.Formula (R ⊕ Fin 1)) :
      φ.Realize (left a) ↔ φ.Realize (right b) := by
    refine ⟨fun h => (hname φ b).mp (hb _ ⟨φ,h,rfl⟩),fun h => ?_⟩
    by_contra hn
    exact ((hname φ.not b).mp (hb _ ⟨φ.not, Formula.realize_not.mpr hn,rfl⟩)) h
  let pick (r : (↑(insert (a,b) R) : Type w)) : R ⊕ Fin 1 :=
    if h : r.val ∈ R then Sum.inl ⟨r.val,h⟩ else Sum.inr 0
  have hleft (r : (↑(insert (a,b) R) : Type w)) : left a (pick r) = r.val.1 := by
    by_cases h : r.val ∈ R
    · simp [pick,h,left]
    · have hr := (Set.mem_insert_iff.mp r.property).resolve_right h
      rw [show pick r = Sum.inr 0 from dif_neg h,hr]
      rfl
  have hright (r : (↑(insert (a,b) R) : Type w)) : right b (pick r) = r.val.2 := by
    by_cases h : r.val ∈ R
    · simp [pick,h,right]
    · have hr := (Set.mem_insert_iff.mp r.property).resolve_right h
      rw [show pick r = Sum.inr 0 from dif_neg h,hr]
      rfl
  refine ⟨b,fun φ => ?_⟩
  simpa only [Formula.realize_relabel, Function.comp_def, hleft, hright] using
    htypes (φ.relabel pick)

private theorem mem_swapped_graph {R : Set (C × C)} {x y : C} :
    (x,y) ∈ Prod.swap '' R ↔ (y,x) ∈ R := by
  constructor
  · rintro ⟨⟨a,b⟩,h,he⟩
    cases he
    exact h
  · intro h
    exact ⟨(y,x),h,rfl⟩

private theorem graph_swap {R : Set (C × C)} (hR : PreservesFormulas L R) :
    PreservesFormulas L (Prod.swap '' R) := by
  intro φ
  exact (realize_on_graph hR φ (fun r => r.val.2) (fun r => r.val.1)
    (fun r => mem_swapped_graph.mp (show (r.val.1,r.val.2) ∈ Prod.swap '' R
      from r.property))).symm

private theorem graph_extend_both (hsat : RealizesOnePointTypes L C)
    {R : Set (C × C)} (hRc : R.Countable) (hR : PreservesFormulas L R) (a : C) :
    ∃ b c : C, PreservesFormulas L (insert (c,a) (insert (a,b) R)) := by
  obtain ⟨b,hb⟩ := graph_extend_left hsat hRc hR a
  let S := insert (a,b) R
  have hS : S.Countable := hRc.insert _
  obtain ⟨c,hc⟩ := graph_extend_left hsat (hS.image Prod.swap) (graph_swap hb) a
  refine ⟨b,c,fun φ => ?_⟩
  exact realize_on_graph (graph_swap hc) φ (fun r => r.val.1) (fun r => r.val.2) (fun r => by
    apply mem_swapped_graph.mpr
    rcases Set.mem_insert_iff.mp r.property with hr | hr
    · refine Set.mem_insert_iff.mpr (Or.inl ?_)
      exact congrArg Prod.swap hr
    · exact Set.mem_insert_of_mem _ (mem_swapped_graph.mpr hr))

private theorem graph_automorphism {R : Set (C × C)} (hR : PreservesFormulas L R)
    (hl : ∀ x : C, ∃ y : C, (x,y) ∈ R)
    (hr : ∀ y : C, ∃ x : C, (x,y) ∈ R) :
    ∃ σ : C ≃[L] C, ∀ x y : C, (x,y) ∈ R → σ x = y := by
  classical
  choose f hf using hl
  let e : C ↪ₑ[L] C :=
    { toFun := f
      map_formula' {_} φ x :=
        (realize_on_graph hR φ x (f ∘ x) (fun i => hf (x i))).symm }
  have heq (x y : C) (hxy : (x,y) ∈ R) : f x = y := by
    let φ : L.Formula (Fin 2) := (Term.var 0).equal (Term.var 1)
    have h := realize_on_graph hR φ (![x,x]) (![f x,y]) (fun i => by
      fin_cases i
      · exact hf x
      · exact hxy)
    simpa [φ] using h.mp (by simp [φ])
  have hsur : Function.Surjective e := by
    intro y
    obtain ⟨x,hx⟩ := hr y
    exact ⟨x,heq x y hx⟩
  let σ : C ≃[L] C :=
    { toEquiv := _root_.Equiv.ofBijective e ⟨e.injective,hsur⟩
      map_fun' := e.map_fun
      map_rel' := e.map_rel }
  exact ⟨σ,heq⟩

private theorem graph_back_and_forth (hsat : RealizesOnePointTypes L C)
    (hC : #C = ℵ₁) {G : Set (C × C)} (hGc : G.Countable) (hG : PreservesFormulas L G) :
    ∃ σ : C ≃[L] C, ∀ x y : C, (x,y) ∈ G → σ x = y := by
  classical
  let J := (ℵ₁ : Cardinal.{w}).ord.ToType
  have hj : #J = #C := (Cardinal.mk_ord_toType _).trans hC.symm
  let e : J ≃ C := (Cardinal.eq.mp hj).some
  letI : Nonempty J := Cardinal.nonempty_ord_toType (Cardinal.aleph_pos 1).ne'
  letI (j : J) : Countable (Set.Iio j) :=
    Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp
      (Cardinal.mk_Iio_toType_ord_lt j))
  let rows (j : J) (bc : C × C) : Set (C × C) := {(bc.2,e j),(e j,bc.1)}
  let step (j : J) (R : Set (C × C)) : C × C :=
    if h : R.Countable ∧ PreservesFormulas L R then
      let q := graph_extend_both hsat h.1 h.2 (e j)
      (q.choose,q.choose_spec.choose)
    else (e j,e j)
  let add : J → C × C := wellFounded_lt.fix fun j prev =>
    step j (G ∪ ⋃ i : Set.Iio j, rows i (prev i i.property))
  let prior (j : J) : Set (C × C) := G ∪ ⋃ i : Set.Iio j, rows i (add i)
  let stage (j : J) : Set (C × C) := prior j ∪ rows j (add j)
  have hadd (j : J) : add j = step j (prior j) := by
    exact WellFounded.fix_eq wellFounded_lt _ j
  have hbase (j : J) : G ⊆ stage j := Set.subset_union_left.trans Set.subset_union_left
  have hprev {i j : J} (h : i < j) : stage i ⊆ prior j := by
    intro r hr
    rcases hr with (hr | hr) | hr
    · exact Or.inl hr
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hr
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k.val,k.property.trans h⟩,hk⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,h⟩,hr⟩)
  have hm : Monotone stage := fun _ _ h => h.eq_or_lt.elim
    (fun he => he ▸ Set.Subset.rfl) (fun hlt => (hprev hlt).trans Set.subset_union_left)
  have hcount (j : J) : (prior j).Countable := hGc.union (Set.countable_iUnion fun i => by
    change ({((add i).2,e i),(e i,(add i).1)} : Set (C × C)).Countable
    exact ((Set.finite_singleton _).insert _).countable)
  have hstage (j : J) : PreservesFormulas L (stage j) := by
    refine wellFounded_lt.induction (C := fun i : J => PreservesFormulas L (stage i)) j ?_
    intro j ih
    have hp : PreservesFormulas L (prior j) := by
      by_cases hn : Nonempty (Set.Iio j)
      · letI := hn
        have hlim : prior j = ⋃ i : Set.Iio j, stage i := by
          apply Set.Subset.antisymm
          · intro r hr
            rcases hr with hr | hr
            · exact Set.mem_iUnion.mpr ⟨hn.some,hbase _ hr⟩
            · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hr
              exact Set.mem_iUnion.mpr ⟨i,Or.inr hi⟩
          · exact Set.iUnion_subset fun i => hprev i.property
        rw [hlim]
        exact graph_union (fun i k => ⟨max i k,hm (le_max_left i k),hm (le_max_right i k)⟩)
          (fun i => ih i (Set.mem_Iio.mp i.property))
      · letI : IsEmpty (Set.Iio j) := not_nonempty_iff.mp hn
        simpa only [prior, Set.iUnion_of_empty, Set.union_empty] using hG
    have h : (prior j).Countable ∧ PreservesFormulas L (prior j) := ⟨hcount j,hp⟩
    let q := graph_extend_both hsat h.1 h.2 (e j)
    have he : stage j = insert (q.choose_spec.choose,e j) (insert (e j,q.choose) (prior j)) := by
      simp only [stage,hadd,step,dif_pos h,rows,q]
      ext r
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [he]
    exact q.choose_spec.choose_spec
  let R := ⋃ j, stage j
  have hR : PreservesFormulas L R := graph_union hm.directed_le hstage
  have hleft (x : C) : ∃ y : C, (x,y) ∈ R := by
    obtain ⟨j,rfl⟩ := e.surjective x
    exact ⟨(add j).1,Set.mem_iUnion.mpr ⟨j,Or.inr (by simp [rows])⟩⟩
  have hright (y : C) : ∃ x : C, (x,y) ∈ R := by
    obtain ⟨j,rfl⟩ := e.surjective y
    exact ⟨(add j).2,Set.mem_iUnion.mpr ⟨j,Or.inr (by simp [rows])⟩⟩
  obtain ⟨σ,hσ⟩ := graph_automorphism hR hleft hright
  exact ⟨σ,fun x y h => hσ x y (Set.mem_iUnion.mpr ⟨‹Nonempty J›.some,hbase _ h⟩)⟩

private theorem strong_homogeneity (hsat : RealizesOnePointTypes L C) (hC : #C = ℵ₁)
    (A : Set C) (hA : A.Countable) (f : A → C)
    (hf : ∀ φ : L.Formula A, φ.Realize Subtype.val ↔ φ.Realize f) :
    ∃ σ : C ≃[L] C, ∀ a : A, σ a.val = f a := by
  classical
  let G := Set.range fun a : A => (a.val,f a)
  letI : Countable A := hA
  have hGc : G.Countable := Set.countable_range _
  let pick (r : G) := r.property.choose
  have hp (r : G) : ((pick r).val,f (pick r)) = r.val := r.property.choose_spec
  have hG : PreservesFormulas L G := by
    intro φ
    have hl : (Subtype.val : A → C) ∘ pick = fun r => r.val.1 :=
      funext fun r => congrArg Prod.fst (hp r)
    have hr : f ∘ pick = fun r => r.val.2 :=
      funext fun r => congrArg Prod.snd (hp r)
    simpa only [Formula.realize_relabel,hl,hr] using hf (φ.relabel pick)
  obtain ⟨σ,hσ⟩ := graph_back_and_forth hsat hC hGc hG
  exact ⟨σ,fun a => hσ a.val (f a) (Set.mem_range_self a)⟩

end Homogeneity

private theorem chart_eligible :
    UncountablyCategorical.{u,v,w} (chartTheory.{u,v,w} : lang.{u,v}.Theory) ∧
      IsMonster lang.{u,v} (vec (Vect Index.{w})) ℵ₁ := by
  refine ⟨chart_categorical, aleph0_lt_aleph_one, chart_lang_bound, ?_, ?_⟩
  · intro A hA
    exact chart_saturated A
      (Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hA))
  · intro A hA
    exact strong_homogeneity (L := lang.{u,v}) (chart_saturated (I := Index.{w}))
      chart_cardinality A
      (Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hA))

private theorem counterexample :
    ¬ (type_of% @OMA.S_mo_270111.main.{u,v,w}) := by
  classical
  intro hmain
  let J : Set Index.{w} := Set.range (Sum.inl : ℕ → Index.{w})
  let i₁ : Index.{w} := Sum.inr (Sum.inl false)
  let i₂ : Index.{w} := Sum.inr (Sum.inl true)
  have hJ : J.Countable := Set.countable_range _
  have hiJ : J.Infinite := Set.infinite_range_of_injective Sum.inl_injective
  have h₁ : i₁ ∉ J := by
    rintro ⟨n, hn⟩
    simp [i₁] at hn
  have h₂ : i₂ ∉ J := by
    rintro ⟨n, hn⟩
    simp [i₂] at hn
  have hne : i₁ ≠ i₂ := by
    intro h
    exact Bool.noConfusion (Sum.inl.inj (Sum.inr.inj h))
  let T : lang.{u,v}.Theory := chartTheory.{u,v,w}
  let C : T.ModelType.{u,v,w} := Theory.ModelType.of T (vec (Vect Index.{w}))
  let M₀ : lang.ElementarySubstructure C := chartElementary hiJ
  let M₁ : lang.ElementarySubstructure C := chartElementary (hiJ.mono (Set.subset_insert i₁ J))
  let M₂ : lang.ElementarySubstructure C := chartElementary (hiJ.mono (Set.subset_insert i₂ J))
  obtain ⟨hcat, hmon⟩ := chart_eligible.{u,v,w}
  have hsmall (i : Index.{w}) : #(onIndices (insert i J)) < ℵ₁ :=
    (Cardinal.countable_iff_lt_aleph_one _).mp (onIndices_countable (hJ.insert i))
  have hcomplete : T.IsComplete := completeTheory.isComplete _ _
  obtain ⟨S,hS,hmod⟩ := hmain lang T hcomplete hcat C ℵ₁ hmon M₀ M₁ M₂
    (hsmall i₁) (hsmall i₂) (onIndices_mono (Set.subset_insert i₁ J))
    (onIndices_mono (Set.subset_insert i₂ J)) (chart_independent hJ h₁ hne hmon)
  have hmem : fiberSentence.{u,v} ∈ T := chart_fiberSentence _
  exact closure_missing_fiber h₁ h₂ hne S hS (hmod.realize_of_mem _ hmem)

end OMA.Mo270111

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270111.main) :=
  OMA.Mo270111.counterexample
