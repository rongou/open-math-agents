import OMAStatements.S_mo_272081

/- Crux. For every uncountable type I, let X be the type of sequences
   x : ℕ → Option I with infinitely many coordinates equal to none.
   For each countable T ⊆ I and x ∈ X let C(T,x) consist of the y ∈ X
   with ∀ n a, a ∈ T → (y n = some a ↔ x n = some a).
   For every such T, every x ∈ X and every n : ℕ, there exist a : I,
   a countable U ⊆ I and y ∈ X such that
   C(U,y) ⊆ C(T,x) ∩ {z ∈ X | z n = some a}. -/

open Cardinal Set Function OMA.S_mo_272081

universe u

namespace MO272081

private inductive Term (A : Type u) (l : Cardinal.{u}) : Type u
  | var : A → Term A l
  | bot : Term A l
  | compl : Term A l → Term A l
  | inf : Term A l → Term A l → Term A l
  | sup : Term A l → Term A l → Term A l
  | join (S : Set l.out) (hs : #S < l) (f : S → Term A l) : Term A l

private structure Model (A : Type u) [BooleanAlgebra A] (κ l : Cardinal.{u}) where
  Carrier : Type u
  alg : BooleanAlgebra Carrier
  complete : @IsComplete l Carrier alg
  hom : @BoundedLatticeHom A Carrier _ _ _ _
  preserves : @IsHom κ A Carrier _ alg hom

private instance (A : Type u) [BooleanAlgebra A] (κ l : Cardinal.{u})
    (m : Model A κ l) : BooleanAlgebra m.Carrier := m.alg

private noncomputable def modelJoin {A : Type u} [BooleanAlgebra A] {κ l : Cardinal.{u}}
    (m : Model A κ l) {S : Set l.out} (hs : #S < l) (f : S → m.Carrier) : m.Carrier :=
  (m.complete (range f) (Cardinal.mk_range_le.trans_lt hs)).choose

private theorem modelJoin_lub {A : Type u} [BooleanAlgebra A] {κ l : Cardinal.{u}}
    (m : Model A κ l) {S : Set l.out} (hs : #S < l) (f : S → m.Carrier) :
    IsLUB (range f) (modelJoin m hs f) :=
  (m.complete (range f) (Cardinal.mk_range_le.trans_lt hs)).choose_spec

private noncomputable def evalTerm {A : Type u} [BooleanAlgebra A] {κ l : Cardinal.{u}}
    (m : Model A κ l) : Term A l → m.Carrier
  | .var a => m.hom a
  | .bot => ⊥
  | .compl t => (evalTerm m t)ᶜ
  | .inf s t => evalTerm m s ⊓ evalTerm m t
  | .sup s t => evalTerm m s ⊔ evalTerm m t
  | .join _ hs f => modelJoin m hs fun x => evalTerm m (f x)

private abbrev Evaluation (A : Type u) [BooleanAlgebra A] (κ l : Cardinal.{u}) :=
  (m : Model A κ l) → m.Carrier

private noncomputable def evalAll {A : Type u} [BooleanAlgebra A] {κ l : Cardinal.{u}}
    (t : Term A l) : Evaluation A κ l := fun m => evalTerm m t

private noncomputable def termRange (A : Type u) [BooleanAlgebra A] (κ l : Cardinal.{u}) :
    BooleanSubalgebra (Evaluation A κ l) where
  carrier := range evalAll
  bot_mem' := ⟨.bot, rfl⟩
  compl_mem' := fun ⟨t, ht⟩ => ⟨.compl t, by subst ht; rfl⟩
  supClosed' := by
    rintro x ⟨s, rfl⟩ y ⟨t, rfl⟩
    exact ⟨.sup s t, rfl⟩
  infClosed' := by
    rintro x ⟨s, rfl⟩ y ⟨t, rfl⟩
    exact ⟨.inf s t, rfl⟩

-- The evaluations of terms form a small subalgebra of the product of all models.
private theorem freeExists (κ l : Cardinal.{u})
    (A : Type u) [BooleanAlgebra A] :
    ∃ (F : Type u) (inst : BooleanAlgebra F),
      letI := inst
      ∃ η : BoundedLatticeHom A F, IsFreeCompletion κ l η := by
  classical
  let R := termRange A κ l
  let rep (t : Term A l) : R := ⟨evalAll t, t, rfl⟩
  have hrep : Surjective rep := by
    rintro ⟨x, t, ht⟩
    exact ⟨t, Subtype.ext ht⟩
  letI : Small.{u} R := small_of_surjective hrep
  let F := Shrink.{u} R
  let e : F ≃ R := (equivShrink R).symm
  letI : BooleanAlgebra F := e.booleanAlgebra
  let real (t : Term A l) : F := e.symm (rep t)
  let val (x : F) (m : Model A κ l) : m.Carrier := (e x).val m
  have real_val (t : Term A l) (m : Model A κ l) : val (real t) m = evalTerm m t := by
    simp [val, real, rep, evalAll]
  have extF {x y : F} (h : ∀ m, val x m = val y m) : x = y :=
    e.injective (Subtype.ext (funext h))
  have leF {x y : F} : x ≤ y ↔ ∀ m, val x m ≤ val y m := Iff.rfl
  have val_bot (m : Model A κ l) : val ⊥ m = ⊥ := by
    change (e (e.symm ⊥)).val m = _
    rw [e.apply_symm_apply]
    rfl
  have val_top (m : Model A κ l) : val ⊤ m = ⊤ := by
    change (e (e.symm ⊤)).val m = _
    rw [e.apply_symm_apply]
    rfl
  have val_compl (x : F) (m : Model A κ l) : val xᶜ m = (val x m)ᶜ := by
    change (e (e.symm ((e x)ᶜ))).val m = _
    rw [e.apply_symm_apply]
    rfl
  have val_inf (x y : F) (m : Model A κ l) : val (x ⊓ y) m = val x m ⊓ val y m := by
    change (e (e.symm (e x ⊓ e y))).val m = _
    rw [e.apply_symm_apply]
    rfl
  have val_sup (x y : F) (m : Model A κ l) : val (x ⊔ y) m = val x m ⊔ val y m := by
    change (e (e.symm (e x ⊔ e y))).val m = _
    rw [e.apply_symm_apply]
    rfl
  have real_bot : real .bot = ⊥ := extF fun m => (real_val _ m).trans (val_bot m).symm
  have real_compl (p : Term A l) : real (.compl p) = (real p)ᶜ := by
    apply extF
    intro m
    simp only [real_val, val_compl, evalTerm]
  have real_inf (p q : Term A l) : real (.inf p q) = real p ⊓ real q := by
    apply extF
    intro m
    simp only [real_val, val_inf, evalTerm]
  have real_sup (p q : Term A l) : real (.sup p q) = real p ⊔ real q := by
    apply extF
    intro m
    simp only [real_val, val_sup, evalTerm]
  let π (m : Model A κ l) : BoundedLatticeHom F m.Carrier :=
    { toFun := fun x => val x m
      map_bot' := val_bot m
      map_top' := val_top m
      map_sup' := fun x y => val_sup x y m
      map_inf' := fun x y => val_inf x y m }
  have liftLUB (s : Set F) (x : F) (h : ∀ m, IsLUB (π m '' s) (π m x)) :
      IsLUB s x := by
    constructor
    · intro y hy
      exact leF.2 fun m => (h m).1 ⟨y, hy, rfl⟩
    · intro y hy
      exact leF.2 fun m => (h m).2 (by
        rintro _ ⟨z, hz, rfl⟩
        exact leF.1 (hy hz) m)
  have termLUB (S : Set l.out) (hs : #S < l) (f : S → Term A l) (m : Model A κ l) :
      IsLUB (π m '' range (real ∘ f)) (π m (real (.join S hs f))) := by
    rw [← range_comp]
    change IsLUB (range fun t => val (real (f t)) m) (val (real (.join S hs f)) m)
    simpa only [real_val, evalTerm] using modelJoin_lub m hs (fun t => evalTerm m (f t))
  have complete (s : Set F) (hs : #s < l) :
      ∃ x, IsLUB s x ∧ ∀ m, IsLUB (π m '' s) (π m x) := by
    obtain ⟨k⟩ := (Cardinal.le_def s l.out).1 (show #s ≤ #l.out by simpa only [Cardinal.mk_out] using hs.le)
    let S : Set l.out := range k
    let q : s ≃ S := Equiv.ofInjective k k.injective
    have hS : #S < l := (Cardinal.mk_congr q).symm.trans_lt hs
    have hr : Surjective real := e.symm.surjective.comp hrep
    let f (i : S) : Term A l := (hr (q.symm i).val).choose
    have hf (i : S) : real (f i) = (q.symm i).val := (hr (q.symm i).val).choose_spec
    have hsEq : s = range (real ∘ f) := by
      ext x
      constructor
      · intro hx
        exact ⟨q ⟨x, hx⟩, (hf _).trans (congrArg Subtype.val (q.symm_apply_apply _))⟩
      · rintro ⟨j, rfl⟩
        change real (f j) ∈ s
        rw [hf]
        exact (q.symm j).prop
    rw [hsEq]
    exact ⟨real (.join S hS f), liftLUB _ _ (termLUB S hS f), termLUB S hS f⟩
  have πHom (m : Model A κ l) : IsHom l (π m) := by
    intro s x hs hx
    obtain ⟨y, hy, hym⟩ := complete s hs
    rw [hx.unique hy]
    exact hym m
  let η : BoundedLatticeHom A F :=
    { toFun := fun a => real (.var a)
      map_bot' := extF fun m => by rw [real_val, val_bot]; exact map_bot m.hom
      map_top' := extF fun m => by rw [real_val, val_top]; exact map_top m.hom
      map_inf' := fun _ _ => extF fun m => by
        rw [real_val, val_inf, real_val, real_val]
        exact map_inf m.hom _ _
      map_sup' := fun _ _ => extF fun m => by
        rw [real_val, val_sup, real_val, real_val]
        exact map_sup m.hom _ _ }
  have evalVar (m : Model A κ l) (a : A) : π m (η a) = m.hom a := real_val _ m
  refine ⟨F, inferInstance, η, fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨x, hx, _⟩ := complete s hs
    exact ⟨x, hx⟩
  · intro s x hs hx
    apply liftLUB
    intro m
    rw [image_image]
    change IsLUB ((fun a => π m (η a)) '' s) (π m (η x))
    simpa only [evalVar] using m.preserves s x hs hx
  · intro D inst hD g hg
    let m : Model A κ l := ⟨D, inst, hD, g, hg⟩
    refine ⟨π m, ⟨πHom m, BoundedLatticeHom.ext (evalVar m)⟩, ?_⟩
    rintro h' ⟨hh', hcomp⟩
    apply BoundedLatticeHom.ext
    intro x
    obtain ⟨t, rfl⟩ := e.symm.surjective.comp hrep x
    change h' (real t) = π m (real t)
    induction t with
    | var a => exact (DFunLike.congr_fun hcomp a).trans (evalVar m a).symm
    | bot => rw [real_bot, map_bot, map_bot]
    | compl t ih => rw [real_compl, map_compl', map_compl', ih]
    | inf p q hp hq => rw [real_inf, map_inf, map_inf, hp, hq]
    | sup p q hp hq => rw [real_sup, map_sup, map_sup, hp, hq]
    | join S hs f ih =>
      have hS := (Cardinal.mk_range_le (f := real ∘ f)).trans_lt hs
      have hc := liftLUB _ _ (termLUB S hs f)
      have he : h' '' range (real ∘ f) = π m '' range (real ∘ f) := by
        rw [← range_comp, ← range_comp]
        exact congrArg range (funext ih)
      have hL := hh' _ _ hS hc
      rw [he] at hL
      exact hL.unique (termLUB S hs f m)

private noncomputable abbrev big : Cardinal.{u} := Order.succ ℵ₁

private abbrev Seq (I : Type u) :=
  {x : ℕ → Option I // ∀ n, ∃ m ≥ n, x m = none}

private def Agree {I : Type u} (T : Set I) (x y : Seq I) : Prop :=
  ∀ n a, a ∈ T → (x.val n = some a ↔ y.val n = some a)

private def Cell {I : Type u} (T : Set I) (x : Seq I) : Set (Seq I) :=
  {y | Agree T x y}

private theorem self_mem_cell {I : Type u} (T : Set I) (x : Seq I) : x ∈ Cell T x :=
  fun _ _ _ => Iff.rfl

private theorem cell_subset {I : Type u} {T U : Set I} {x y : Seq I}
    (hTU : T ⊆ U) (hy : y ∈ Cell T x) : Cell U y ⊆ Cell T x :=
  fun _ hz n a ha => (hy n a ha).trans (hz n a (hTU ha))

private theorem refine_coordinate {I : Type u} [Uncountable I] {T : Set I}
    (hT : T.Countable) (x : Seq I) (n : ℕ) :
    ∃ a : I, ∃ U : Set I, U.Countable ∧ ∃ y : Seq I,
      Cell U y ⊆ Cell T x ∩ {z | z.val n = some a} := by
  classical
  suffices hex : ∃ a : I, ∃ y : Seq I, y ∈ Cell T x ∧ y.val n = some a by
    obtain ⟨a, y, hy, hya⟩ := hex
    refine ⟨a, insert a T, hT.insert a, y, fun z hz => ⟨?_, ?_⟩⟩
    · exact cell_subset (subset_insert a T) hy hz
    · exact (hz n a (mem_insert a T)).mp hya
  cases hx : x.val n with
  | some a => exact ⟨a, x, self_mem_cell T x, hx⟩
  | none =>
    have hn : ∃ a : I, a ∉ T := by
      by_contra h
      push_neg at h
      exact Set.not_countable_univ (Set.eq_univ_of_forall h ▸ hT)
    obtain ⟨a, ha⟩ := hn
    let y : Seq I :=
      ⟨update x.val n (some a), fun k => by
        obtain ⟨m, hm, hmx⟩ := x.prop (max k (n + 1))
        have hmn : m ≠ n := by omega
        exact ⟨m, le_max_left _ _ |>.trans hm, by rw [update_of_ne hmn, hmx]⟩⟩
    refine ⟨a, y, ?_, update_self n (some a) x.val⟩
    intro k t ht
    change x.val k = some t ↔ update x.val n (some a) k = some t
    by_cases hk : k = n
    · subst k
      have hat : a ≠ t := fun e => ha (e ▸ ht)
      simp [hx, hat]
    · rw [update_of_ne hk]

private def Supports {I : Type u} (T : Set I) (S : Set (Seq I)) : Prop :=
  ∀ ⦃x y⦄, Agree T x y → (x ∈ S ↔ y ∈ S)

private def Supported {I : Type u} (S : Set (Seq I)) : Prop :=
  ∃ T : Set I, T.Countable ∧ Supports T S

private theorem supports_mono {I : Type u} {T U : Set I} {S : Set (Seq I)}
    (hTU : T ⊆ U) (h : Supports T S) : Supports U S :=
  fun _ _ hxy => h (fun n a ha => hxy n a (hTU ha))

private theorem common_support {I : Type u} {J : Type*} [Countable J] (f : J → Set (Seq I))
    (hf : ∀ j, Supported (f j)) :
    ∃ T : Set I, T.Countable ∧ ∀ j, Supports T (f j) := by
  choose t ht h using hf
  exact ⟨⋃ j, t j, countable_iUnion ht,
    fun j => supports_mono (subset_iUnion t j) (h j)⟩

private def alg (I : Type u) : BooleanSubalgebra (Set (Seq I)) where
  carrier := {S | Supported S}
  bot_mem' := ⟨∅, countable_empty, fun _ _ _ => Iff.rfl⟩
  compl_mem' := by
    rintro S ⟨T, hT, h⟩
    exact ⟨T, hT, fun _ _ hxy => not_congr (h hxy)⟩
  supClosed' := by
    rintro S ⟨T, hT, ht⟩ R ⟨U, hU, hu⟩
    refine ⟨T ∪ U, hT.union hU, fun _ _ hxy => ?_⟩
    exact or_congr (supports_mono subset_union_left ht hxy) (supports_mono subset_union_right hu hxy)
  infClosed' := by
    rintro S ⟨T, hT, ht⟩ R ⟨U, hU, hu⟩
    refine ⟨T ∪ U, hT.union hU, fun _ _ hxy => ?_⟩
    exact and_congr (supports_mono subset_union_left ht hxy) (supports_mono subset_union_right hu hxy)

private theorem alg_lub {I : Type u} (s : Set (alg I)) (hs : s.Countable) :
    ∃ a : alg I, IsLUB s a ∧
      (a : Set (Seq I)) = ⋃ t : s, (t.val : Set (Seq I)) := by
  letI : Countable s := hs
  let f (t : s) := (t.val : Set (Seq I))
  obtain ⟨T, hT, ht⟩ := common_support f (fun t => t.val.prop)
  have hU : Supported (⋃ t, f t) := by
    refine ⟨T, hT, fun _ _ hxy => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr (fun t => ht t hxy)
  refine ⟨⟨⋃ t, f t, hU⟩, ⟨?_, ?_⟩, rfl⟩
  · intro a ha
    exact subset_iUnion f ⟨a, ha⟩
  · intro a ha
    exact iUnion_subset (fun t => ha t.prop)

-- Conditions are nonempty cells ordered by inclusion.
private abbrev Pos (I : Type u) :=
  {p : Set (Seq I) // ∃ T : Set I, T.Countable ∧ ∃ x, p = Cell T x}

private def condition {I : Type u} (T : Set I) (hT : T.Countable) (x : Seq I) : Pos I :=
  ⟨Cell T x, T, hT, x, rfl⟩

private def cone {I : Type u} (S : Set (Seq I)) : LowerSet (Pos I) where
  carrier := {p | p.val ⊆ S}
  lower' := by
    intro p q hpq hq
    exact fun _ hx => hq (hpq hx)

private abbrev Reg (I : Type u) := Heyting.Regular (LowerSet (Pos I))

private noncomputable def regSet {I : Type u} (S : Set (Seq I)) : Reg I :=
  Heyting.Regular.toRegular (cone S)

private theorem reg_mono {I : Type u} : Monotone (regSet (I := I)) :=
  fun _ _ h => Heyting.Regular.toRegular.monotone (fun _ hp => fun _ hx => h (hp hx))

private theorem reg_bot {I : Type u} : regSet (⊥ : Set (Seq I)) = ⊥ := by
  have h : cone (⊥ : Set (Seq I)) = ⊥ := by
    apply SetLike.ext
    intro p
    constructor
    · intro hp
      obtain ⟨T, _, x, hx⟩ := p.prop
      have hxp : x ∈ p.val := hx ▸ self_mem_cell T x
      change p.val ⊆ (∅ : Set (Seq I)) at hp
      exact (show x ∈ (∅ : Set (Seq I)) from hp hxp).elim
    · exact False.elim
  unfold regSet
  rw [h]
  exact Heyting.Regular.toRegular_coe ⊥

private theorem reg_top {I : Type u} : regSet (⊤ : Set (Seq I)) = ⊤ := by
  have h : cone (⊤ : Set (Seq I)) = ⊤ := by
    apply SetLike.ext
    intro p
    change p.val ⊆ (Set.univ : Set (Seq I)) ↔ True
    exact iff_of_true (subset_univ _) trivial
  unfold regSet
  rw [h]
  exact Heyting.Regular.toRegular_coe ⊤

private theorem reg_inf {I : Type u} (S T : Set (Seq I)) :
    regSet (S ⊓ T) = regSet S ⊓ regSet T := by
  have h : cone (S ⊓ T) = cone S ⊓ cone T := by
    apply SetLike.ext
    intro p
    change p.val ⊆ S ∩ T ↔ p.val ⊆ S ∧ p.val ⊆ T
    exact Set.subset_inter_iff
  apply Heyting.Regular.coe_injective
  change (cone (S ⊓ T))ᶜᶜ = (cone S)ᶜᶜ ⊓ (cone T)ᶜᶜ
  rw [h, compl_compl_inf_distrib]

private theorem dense_lub {I : Type u} {J : Type*} (f : J → Set (Seq I))
    (V : Set (Seq I)) (hle : ∀ j, f j ⊆ V)
    (hd : ∀ p : Pos I, p.val ⊆ V → ∃ q : Pos I, q ≤ p ∧ ∃ j, q.val ⊆ f j) :
    IsLUB (range fun j => regSet (f j)) (regSet V) := by
  constructor
  · rintro _ ⟨j, rfl⟩
    exact reg_mono (hle j)
  · intro K hK
    apply (Heyting.Regular.gi.gc (cone V) K).2
    have hdis : Disjoint (cone V) (K.val)ᶜ := by
      rw [disjoint_iff_inf_le]
      intro p hp
      obtain ⟨q, hqp, j, hq⟩ := hd p hp.1
      have hqK : q ∈ K.val :=
        (Heyting.Regular.gi.gc (cone (f j)) K).1 (hK (mem_range_self j)) hq
      have hqN : q ∈ (K.val)ᶜ := (K.valᶜ).lower hqp hp.2
      have hbot : K.val ⊓ (K.val)ᶜ ≤ (⊥ : LowerSet (Pos I)) :=
        disjoint_iff_inf_le.1 disjoint_compl_right
      exact (show False from hbot (show q ∈ K.val ⊓ (K.val)ᶜ from ⟨hqK, hqN⟩)).elim
    simpa only [K.prop.eq] using
      (le_compl_iff_disjoint_right.2 hdis : cone V ≤ (K.val)ᶜᶜ)

private theorem reg_countable_lub {I : Type u} {J : Type*} [Countable J]
    (f : J → Set (Seq I)) (hf : ∀ j, Supported (f j)) :
    IsLUB (range fun j => regSet (f j)) (regSet (⋃ j, f j)) := by
  obtain ⟨U, hU, hs⟩ := common_support f hf
  apply dense_lub f _ (subset_iUnion f)
  intro p hp
  obtain ⟨T, hT, x, hx⟩ := p.prop
  have hxp : x ∈ p.val := hx ▸ self_mem_cell T x
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hp hxp)
  refine ⟨condition (T ∪ U) (hT.union hU) x, ?_, j, ?_⟩
  · change Cell (T ∪ U) x ⊆ p.val
    rw [hx]
    exact cell_subset subset_union_left (self_mem_cell T x)
  · intro y hy
    exact (supports_mono subset_union_right (hs j) hy).mp hj

private theorem reg_alg_lub {I : Type u} (s : Set (alg I)) (hs : s.Countable)
    (a : alg I) (ha : IsLUB s a) :
    IsLUB ((fun x : alg I => regSet (x : Set (Seq I))) '' s)
      (regSet (a : Set (Seq I))) := by
  obtain ⟨a', ha', hv⟩ := alg_lub s hs
  rw [ha.unique ha', hv, image_eq_range]
  letI : Countable s := hs
  exact reg_countable_lub (fun x : s => x.val.val) (fun x => x.val.prop)

private noncomputable def testHom (I : Type u) : BoundedLatticeHom (alg I) (Reg I) where
  toFun := fun a => regSet a.val
  map_bot' := reg_bot
  map_top' := reg_top
  map_inf' := fun a b => reg_inf a.val b.val
  map_sup' := fun a b => by
    apply IsLUB.unique (s := {regSet a.val, regSet b.val}) _ isLUB_pair
    simpa only [image_insert_eq, image_singleton] using
      reg_alg_lub {a, b} ((countable_singleton b).insert a) (a ⊔ b) isLUB_pair

private def coordinate {I : Type u} (n : ℕ) (a : I) : alg I :=
  ⟨{x | x.val n = some a}, {a}, countable_singleton a,
    fun _ _ h => h n a (mem_singleton a)⟩

private theorem coordinate_lub {I : Type u} [Uncountable I] (n : ℕ) :
    IsLUB (range fun a : I => testHom I (coordinate n a)) ⊤ := by
  rw [← reg_top]
  apply dense_lub (fun a : I => {x : Seq I | x.val n = some a}) _ (fun _ => subset_univ _)
  intro p _
  obtain ⟨T, hT, x, hx⟩ := p.prop
  obtain ⟨a, U, hU, y, hy⟩ := refine_coordinate hT x n
  exact ⟨condition U hU y, fun z hz => hx.symm ▸ (hy hz).1, a, fun z hz => (hy hz).2⟩

private theorem obstruction :
    ∃ (A B D I : Type u) (aInst : BooleanAlgebra A) (bInst : BooleanAlgebra B)
      (dInst : BooleanAlgebra D),
      letI := aInst
      letI := bInst
      letI := dInst
      ∃ (i : BoundedLatticeHom A B) (j : BoundedLatticeHom A D)
        (b : ℕ → B) (a : ℕ → I → A),
        IsComplete ℵ₁ A ∧ IsComplete ℵ₁ B ∧ IsComplete big D ∧
        IsHom ℵ₁ i ∧ Injective i ∧ IsHom ℵ₁ j ∧ (⊥ : D) ≠ ⊤ ∧ #I < big ∧
        IsLUB (range b) ⊤ ∧ (∀ n t, Disjoint (b n) (i (a n t))) ∧
        (∀ n, IsLUB (range fun t => j (a n t)) ⊤) := by
  classical
  let I := (ℵ₁ : Cardinal.{u}).out
  letI : Uncountable I := Cardinal.aleph0_lt_mk_iff.1
    (by change ℵ₀ < #(ℵ₁ : Cardinal.{u}).out; simp)
  let b (n : ℕ) : Set (Seq I) := {x | x.val n = none}
  refine ⟨alg I, Set (Seq I), Reg I, I, inferInstance, inferInstance, inferInstance,
    (alg I).subtype, testHom I, b, coordinate, ?_, ?_, ?_, ?_, (alg I).subtype_injective,
    ?_, ?_, ?_, ?_, ?_, coordinate_lub⟩
  · intro s hs
    obtain ⟨a, ha, _⟩ := alg_lub s ((countable_iff_lt_aleph_one s).2 hs)
    exact ⟨a, ha⟩
  · exact fun s _ => ⟨sSup s, isLUB_sSup s⟩
  · letI : CompleteLattice (Reg I) := Heyting.Regular.gi.liftCompleteLattice
    exact fun s _ => ⟨sSup s, isLUB_sSup s⟩
  · intro s a hs ha
    obtain ⟨a', ha', hv⟩ := alg_lub s ((countable_iff_lt_aleph_one s).2 hs)
    change IsLUB ((fun x : alg I => x.val) '' s) a.val
    rw [ha.unique ha', hv, image_eq_range]
    constructor
    · rintro _ ⟨t, rfl⟩
      exact subset_iUnion (fun j : s => j.val.val) t
    · intro V hV
      exact iUnion_subset (fun t => hV (mem_range_self t))
  · exact fun s a hs ha => reg_alg_lub s ((countable_iff_lt_aleph_one s).2 hs) a ha
  · intro he
    have h := congrArg Heyting.Regular.val he
    let x : Seq I := ⟨fun _ => none, fun n => ⟨n, le_rfl, rfl⟩⟩
    let p := condition ∅ countable_empty x
    have hp : p ∈ (⊤ : LowerSet (Pos I)) := trivial
    change (⊥ : LowerSet (Pos I)) = ⊤ at h
    rw [← h] at hp
    exact hp
  · change #(ℵ₁ : Cardinal.{u}).out < Order.succ ℵ₁
    rw [Cardinal.mk_out]
    exact Order.lt_succ _
  · constructor
    · exact fun _ _ => le_top
    · intro V hV x _
      obtain ⟨n, _, hn⟩ := x.prop 0
      exact hV (mem_range_self n) hn
  · intro n a
    rw [Set.disjoint_left]
    intro x hx hy
    have h : (none : Option I) = some a := hx.symm.trans hy
    cases h

private theorem hom_comp {κ : Cardinal.{u}} {A B D : Type u}
    [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra D]
    {f : BoundedLatticeHom A B} {g : BoundedLatticeHom B D}
    (hf : IsHom κ f) (hg : IsHom κ g) : IsHom κ (g.comp f) := by
  intro s x hs hx
  change IsLUB ((fun y => g (f y)) '' s) (g (f x))
  simpa only [image_image] using
    hg (f '' s) (f x) (Cardinal.mk_image_le.trans_lt hs) (hf s x hs hx)

private theorem hom_range {κ : Cardinal.{u}} {A B : Type u}
    [BooleanAlgebra A] [BooleanAlgebra B] {f : BoundedLatticeHom A B}
    (hf : IsHom κ f) {ι : Type*} (s : ι → A) (hs : #(range s) < κ)
    {a : A} (ha : IsLUB (range s) a) : IsLUB (range fun t => f (s t)) (f a) := by
  change IsLUB (range (f ∘ s)) (f a)
  rw [range_comp]
  exact hf (range s) a hs ha

private theorem natRange {A : Type u} (f : ℕ → A) : #(range f) < (ℵ₁ : Cardinal.{u}) :=
  (Cardinal.countable_iff_lt_aleph_one _).1 (Set.countable_range _)

end MO272081

open MO272081 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272081.main) := by
  classical
  intro H
  obtain ⟨A, B, D, I, ha, hb, hd, i, j, b, a, hA, hB, hD, hi, hii, hj, hDne,
    hI, hbtop, hdis, hjtop⟩ := obstruction
  letI := ha
  letI := hb
  letI := hd
  have hle : (ℵ₁ : Cardinal) ≤ big := (Order.lt_succ _).le
  obtain ⟨FA, hfa, ηA, hFA⟩ := freeExists ℵ₁ big A
  obtain ⟨FB, hfb, ηB, hFB⟩ := freeExists ℵ₁ big B
  letI := hfa
  letI := hfb
  obtain ⟨h, ⟨hh, hcomm⟩, _⟩ := hFA.2.2 FB hFB.1 (ηB.comp i) (hom_comp hi hFB.2.1)
  have hhinj := H ℵ₁ big Cardinal.isRegular_aleph_one
    (Cardinal.isRegular_succ Cardinal.aleph0_lt_aleph_one.le) hle A B FA FB
    i ηA ηB h hA hB hi hii hFA hFB hh hcomm
  obtain ⟨g, ⟨hg, hgj⟩, _⟩ := hFA.2.2 D hD j hj
  have hex (n : ℕ) : ∃ x : FA, IsLUB (range fun t => ηA (a n t)) x :=
    hFA.1 _ (Cardinal.mk_range_le.trans_lt hI)
  choose s hs using hex
  have hgS (n : ℕ) : g (s n) = ⊤ := by
    have he (t : I) : g (ηA (a n t)) = j (a n t) :=
      DFunLike.congr_fun hgj (a n t)
    apply IsLUB.unique _ (hjtop n)
    simpa only [he] using hom_range hg _ (Cardinal.mk_range_le.trans_lt hI) (hs n)
  have hbS (n : ℕ) : ηB (b n) ≤ (h (s n))ᶜ := by
    apply le_compl_comm.mp
    apply (hom_range hh _ (Cardinal.mk_range_le.trans_lt hI) (hs n)).2
    rintro _ ⟨t, rfl⟩
    have he : h (ηA (a n t)) = ηB (i (a n t)) := DFunLike.congr_fun hcomm (a n t)
    change h (ηA (a n t)) ≤ _
    rw [he]
    exact ((hdis n t).map ηB).le_compl_left
  let r (n : ℕ) := (s n)ᶜ
  obtain ⟨z, hz⟩ := hFA.1 (range r) ((natRange r).trans_le hle)
  have hztop : h z = ⊤ := by
    apply top_unique
    apply (show IsLUB (range fun n => ηB (b n)) ⊤ by
      simpa using hom_range hFB.2.1 b (natRange b) hbtop).2
    rintro _ ⟨n, rfl⟩
    exact (by simpa only [r, map_compl'] using hbS n : ηB (b n) ≤ h (r n)).trans
      (OrderHomClass.monotone h (hz.1 (mem_range_self n)))
  have hzTop : z = ⊤ := hhinj (hztop.trans (map_top h).symm)
  have gzBot : g z = ⊥ := by
    apply bot_unique
    apply (hom_range hg r ((natRange r).trans_le hle) hz).2
    rintro _ ⟨n, rfl⟩
    simp [r, map_compl', hgS]
  exact hDne (gzBot.symm.trans (hzTop ▸ map_top g))
