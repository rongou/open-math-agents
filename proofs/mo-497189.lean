import OMAStatements.S_mo_497189

-- Cosheaves have enough projectives?  A counterexample on the sequential fan.
-- Credit: @AgenticEdge-CA

open CategoryTheory TopologicalSpace Opposite OMA.S_mo_497189
noncomputable section
universe u
namespace FanExample

inductive Fan : Type u
  | tip
  | pt (i n : ℕ)

open Fan

instance : TopologicalSpace Fan.{u} where
  IsOpen s := tip ∈ s → ∀ i : ℕ, ∃ N : ℕ, ∀ n ≥ N, pt i n ∈ s
  isOpen_univ _ _ := ⟨0, fun _ _ => trivial⟩
  isOpen_inter s t hs ht h i := by
    obtain ⟨m, hm⟩ := hs h.1 i
    obtain ⟨n, hn⟩ := ht h.2 i
    exact ⟨max m n, fun k hk => ⟨hm k (le_trans (le_max_left _ _) hk),
      hn k (le_trans (le_max_right _ _) hk)⟩⟩
  isOpen_sUnion S hS h i := by
    obtain ⟨s, hs, h⟩ := Set.mem_sUnion.mp h
    obtain ⟨m, hm⟩ := hS s hs h i
    exact ⟨m, fun n hn => Set.mem_sUnion.mpr ⟨s, hs, hm n hn⟩⟩

abbrev K := ULift.{u} (ZMod 2)
abbrev O := Opens Fan.{u}
abbrev C := CosheafCat Fan.{u} K.{u}

-- The parameter none gives just the tip. The parameter some i adds the i-th spoke.
def allowed (a : Option ℕ) (U : O.{u}) : Option ℕ → Prop
  | none => tip ∈ U
  | some n => ∃ j, a = some j ∧ pt j n ∈ U

lemma allowed_mono {a : Option ℕ} {U V : O.{u}} (h : U ≤ V) :
    ∀ t, allowed a U t → allowed a V t := by
  rintro (_ | n) ht
  · exact h ht
  · obtain ⟨j, hj, ht⟩ := ht
    exact ⟨j, hj, h ht⟩

lemma allowed_sup {ι : Type*} {a : Option ℕ} {U : ι → O.{u}} {t : Option ℕ}
    (h : allowed a (iSup U) t) : ∃ i, allowed a (U i) t := by
  cases t with
  | none => exact Opens.mem_iSup.mp h
  | some n =>
    obtain ⟨j, hj, h⟩ := h
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
    exact ⟨i, j, hj, hi⟩

lemma allowed_inf {a : Option ℕ} {U V : O.{u}} {t : Option ℕ}
    (h : allowed a U t) (k : allowed a V t) : allowed a (U ⊓ V) t := by
  cases t with
  | none => exact ⟨h, k⟩
  | some n =>
    obtain ⟨j, rfl, h⟩ := h
    obtain ⟨l, e, k⟩ := k
    cases e
    exact ⟨j, rfl, h, k⟩

def sections (a : Option ℕ) (U : O.{u}) : Submodule K.{u} (Option ℕ → K.{u}) where
  carrier := {f | (∀ t, f t ≠ 0 → allowed a U t) ∧
    ∃ N : ℕ, ∀ n ≥ N, f (some n) = if a = none then 0 else f none}
  zero_mem' := ⟨fun _ h => (h rfl).elim, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, m, hm⟩ ⟨hg, n, hn⟩
    refine ⟨fun t ht => ?_, max m n, fun k hk => ?_⟩
    · by_cases e : f t = 0
      · exact hg t (by simpa [e] using ht)
      · exact hf t e
    · simp only [Pi.add_apply, hm k ((le_max_left _ _).trans hk),
        hn k ((le_max_right _ _).trans hk)]
      split <;> simp
  smul_mem' := by
    rintro c f ⟨hf, m, hm⟩
    refine ⟨fun t ht => hf t (fun e => ht (by simp [e])), m, fun n hn => ?_⟩
    simp only [Pi.smul_apply, hm n hn]
    split <;> simp

def inc {a : Option ℕ} {U V : O.{u}} (h : U ≤ V) :
    sections a U →ₗ[K.{u}] sections a V :=
  Submodule.inclusion (fun _ hf => ⟨fun t e => allowed_mono h t (hf.1 t e), hf.2⟩)

def diagram (a : Option ℕ) : O.{u} ⥤ ModuleCat.{u} K.{u} where
  obj U := ModuleCat.of K (sections a U)
  map f := ModuleCat.ofHom (inc f.le)
  map_id _ := by rfl
  map_comp _ _ := by rfl

variable {ι : Type u} {a : Option ℕ} {U : ι → O.{u}}

-- Assign each coordinate to a member of the cover, favoring a fixed
-- neighborhood of the tip on the tail.
lemma assign (a : Option ℕ) (U : ι → O.{u}) :
    ∃ p : Option ℕ → Option ι,
      (∀ t, allowed a (iSup U) t → ∃ i, p t = some i ∧ allowed a (U i) t) ∧
      ∀ x : sections a (iSup U), ∃ N : ℕ, ∀ n ≥ N,
        x.val (some n) ≠ 0 → p (some n) = p none := by
  classical
  let q (t : Option ℕ) := if h : ∃ i, allowed a (U i) t then some h.choose else none
  have hq (t) (h : allowed a (iSup U) t) :
      ∃ i, q t = some i ∧ allowed a (U i) t := by
    have e := allowed_sup h
    exact ⟨e.choose, dif_pos e, e.choose_spec⟩
  by_cases h : allowed a (iSup U) none
  · obtain ⟨i, hi⟩ := allowed_sup h
    let p (t) := if allowed a (U i) t then some i else q t
    refine ⟨p, fun t ht => ?_, fun x => ?_⟩
    · by_cases e : allowed a (U i) t
      · exact ⟨i, if_pos e, e⟩
      · simpa only [p, if_neg e] using hq t ht
    · cases a with
      | none =>
        refine ⟨0, fun n _ hn => ?_⟩
        obtain ⟨j, hj, _⟩ := x.property.1 _ hn
        contradiction
      | some j =>
        obtain ⟨m, hm⟩ := (U i).isOpen hi j
        refine ⟨m, fun n hn _ => ?_⟩
        exact (if_pos (show allowed (some j) (U i) (some n) from ⟨j, rfl, hm n hn⟩)).trans
          (if_pos hi).symm
  · refine ⟨q, hq, fun x => ?_⟩
    have hx : x.val none = 0 := Classical.byContradiction fun e => h (x.property.1 _ e)
    obtain ⟨m, hm⟩ := x.property.2
    exact ⟨m, fun n hn e => (e (by simp [hm n hn, hx])).elim⟩

lemma partition (a : Option ℕ) (U : ι → O.{u}) :
    ∃ D : ∀ i, sections a (iSup U) →ₗ[K.{u}] sections a (U i),
      (∀ x, Set.Finite {i | D i x ≠ 0}) ∧
      (∀ x, (∑ᶠ i, inc (le_iSup U i) (D i x)) = x) ∧
      (∀ i x t, (D i x).val t ≠ 0 → x.val t ≠ 0) := by
  classical
  obtain ⟨p, hp, htail⟩ := assign a U
  let cut (i : ι) (x : sections a (iSup U)) (t : Option ℕ) :=
    if p t = some i then x.val t else 0
  have hcut (i) (x) : cut i x ∈ sections a (U i) := by
    constructor
    · intro t ht
      by_cases e : p t = some i
      · obtain ⟨j, hj, hj'⟩ := hp t (x.property.1 t (by simpa [cut, e] using ht))
        cases e.symm.trans hj
        exact hj'
      · simp [cut, e] at ht
    · obtain ⟨m, hm⟩ := htail x
      obtain ⟨l, hl⟩ := x.property.2
      refine ⟨max m l, fun n hn => ?_⟩
      have e := hl n ((le_max_right _ _).trans hn)
      by_cases hz : x.val (some n) = 0
      · unfold cut
        rw [hz] at e ⊢
        split_ifs at e ⊢ <;> first | rfl | exact e
      · simp only [cut, hm n ((le_max_left _ _).trans hn) hz, e]
        split_ifs <;> rfl
  let D (i : ι) : sections a (iSup U) →ₗ[K.{u}] sections a (U i) :=
    { toFun := fun x => ⟨cut i x, hcut i x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext t
        change cut i (x + y) t = cut i x t + cut i y t
        simp only [cut]; split <;> simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext t
        change cut i (c • x) t = c • cut i x t
        simp only [cut]; split
        · rfl
        · exact (smul_zero _).symm }
  have fin (x : sections a (iSup U)) : Set.Finite {i | D i x ≠ 0} := by
    obtain ⟨m, hm⟩ := htail x
    let s := insert (p none) ((Finset.range m).image fun n => p (some n))
    apply Set.Finite.of_finite_image (f := some) _ (Option.some_injective _).injOn
    apply s.finite_toSet.subset
    rintro _ ⟨i, hi, rfl⟩
    by_contra e
    apply hi
    apply Subtype.ext
    funext t
    change cut i x t = 0
    unfold cut
    split
    next h =>
      by_contra hx
      apply e
      rw [← h]
      cases t with
      | none => exact Finset.mem_insert_self _ _
      | some n =>
        by_cases hn : m ≤ n
        · rw [hm n hn hx]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr
            (Nat.lt_of_not_le hn), rfl⟩)
    next => rfl
  refine ⟨D, fin, fun x => ?_, fun i x t e h => e (by change cut i x t = 0; simp [cut, h])⟩
  let v := fun i => inc (le_iSup U i) (D i x)
  have hv : Function.HasFiniteSupport v :=
    (fin x).subset (fun i hi h => hi (by simp [v, h]))
  apply Subtype.ext
  funext t
  let ev : sections a (iSup U) →ₗ[K.{u}] K.{u} :=
    (LinearMap.proj t).comp (sections a (iSup U)).subtype
  change ev (∑ᶠ i, v i) = x.val t
  rw [map_finsum ev hv]
  change (∑ᶠ i, cut i x t) = x.val t
  by_cases h : x.val t = 0
  · simp [cut, h]
  · obtain ⟨i, hi, _⟩ := hp t (x.property.1 t h)
    rw [finsum_eq_single _ i (fun j hj => by simp [cut, hi, Ne.symm hj])]
    simp [cut, hi]

lemma glue (a : Option ℕ) (U : ι → O.{u}) (B : ModuleCat.{u} K.{u})
    (f : ∀ i, sections a (U i) →ₗ[K.{u}] B)
    (hf : ∀ i j (z : sections a (U i ⊓ U j)),
      f i (inc inf_le_left z) = f j (inc inf_le_right z)) :
    ∃! g : sections a (iSup U) →ₗ[K.{u}] B,
      ∀ i (x : sections a (U i)), g (inc (le_iSup U i) x) = f i x := by
  obtain ⟨D, fin, sum, supp⟩ := partition a U
  have small (x : sections a (iSup U)) :
      Function.HasFiniteSupport (fun i => f i (D i x)) :=
    (fin x).subset (fun i hi h => hi (by simp [h]))
  let g : sections a (iSup U) →ₗ[K.{u}] B :=
    { toFun := fun x => ∑ᶠ i, f i (D i x)
      map_add' := by
        intro x y
        simp only [map_add]
        exact finsum_add_distrib (small x) (small y)
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply]
        have h (i : ι) : f i (D i (c • x)) = c • f i (D i x) :=
          (congrArg (f i) ((D i).map_smul c x)).trans ((f i).map_smul c _)
        simp only [h]
        exact (smul_finsum' c (small x)).symm }
  refine ⟨g, ?_, ?_⟩
  · intro i x
    let y := inc (le_iSup U i) x
    have hz (j) : (D j y).val ∈ sections a (U i ⊓ U j) :=
      ⟨fun t ht => allowed_inf (x.property.1 t (supp j y t ht)) ((D j y).property.1 t ht),
        (D j y).property.2⟩
    let z (j) : sections a (U i ⊓ U j) := ⟨_, hz j⟩
    let v (j) : sections a (U i) := inc inf_le_left (z j)
    have hv : Function.HasFiniteSupport v := by
      apply (fin y).subset
      intro j hj h
      apply hj
      have e := congrArg Subtype.val h
      exact Subtype.ext e
    have vsum : (∑ᶠ j, v j) = x := by
      apply (show Function.Injective (inc (a := a) (le_iSup U i)) from
        fun _ _ e => by have k := congrArg Subtype.val e; exact Subtype.ext k)
      rw [map_finsum _ hv]
      exact sum y
    change (∑ᶠ j, f j (D j y)) = f i x
    calc
      _ = ∑ᶠ j, f i (v j) := finsum_congr fun j => (hf i j (z j)).symm
      _ = f i x := by rw [← map_finsum _ hv, vsum]
  · intro g' hg
    apply LinearMap.ext
    intro x
    have hv : Function.HasFiniteSupport (fun i => inc (le_iSup U i) (D i x)) :=
      (fin x).subset (fun i hi h => hi (by simp [h]))
    calc
      g' x = g' (∑ᶠ i, inc (le_iSup U i) (D i x)) := congrArg g' (sum x).symm
      _ = g x := by rw [map_finsum _ hv]; exact finsum_congr fun i => hg i _

def homPresheaf (F : O.{u} ⥤ ModuleCat.{u} K.{u}) (B : ModuleCat.{u} K.{u}) :
    TopCat.Presheaf (Type u) (TopCat.of Fan.{u}) :=
  F.op ⋙ coyoneda.obj (op (op B))

lemma sheafHom (F : O.{u} ⥤ ModuleCat.{u} K.{u}) :
    IsCosheaf F ↔ ∀ B : ModuleCat.{u} K.{u},
      (homPresheaf F B).IsSheafUniqueGluing := by
  constructor
  · intro h B
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp
    exact (isSheaf_iff_isSheaf_of_type _ _).mpr (h (op B))
  · intro h E
    apply (isSheaf_iff_isSheaf_of_type _ _).mp
    exact (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr (h E.unop)

lemma isCosheaf (a : Option ℕ) : IsCosheaf (diagram.{u} a) := by
  rw [sheafHom]
  intro B ι U sf h
  let F := diagram.{u} a
  let s (i : ι) : op B ⟶ op (F.obj (U i)) := sf i
  let f (i : ι) : sections a (U i) →ₗ[K.{u}] B := (s i).unop.hom
  have hf (i j : ι) (z : sections a (U i ⊓ U j)) :
      f i (inc inf_le_left z) = f j (inc inf_le_right z) := by
    have e : s i ≫ (F.map (Opens.infLELeft (U i) (U j))).op =
        s j ≫ (F.map (Opens.infLERight (U i) (U j))).op := h i j
    exact congrArg (fun t : op B ⟶ op (F.obj (U i ⊓ U j)) => t.unop z) e
  obtain ⟨g, hg, uniq⟩ := glue a U B f hf
  refine ⟨(ModuleCat.ofHom g).op, ?_, ?_⟩
  · intro i
    have e : F.map (Opens.leSupr U i) ≫ ModuleCat.ofHom g = (s i).unop :=
      ModuleCat.hom_ext (LinearMap.ext (hg i))
    exact congrArg Quiver.Hom.op e
  · intro t ht
    let m : op B ⟶ op (F.obj (iSup U)) := t
    have e : m.unop.hom = g := by
      apply uniq
      intro i x
      have k : m ≫ (F.map (Opens.leSupr U i)).op = s i := ht i
      exact congrArg (fun r : op B ⟶ op (F.obj (U i)) => r.unop x) k
    exact congrArg Quiver.Hom.op (show m.unop = ModuleCat.ofHom g from ModuleCat.hom_ext e)

def sheaf (a : Option ℕ) : C.{u} := ⟨diagram a, isCosheaf a⟩

-- Projection onto the value at the tip.
def project (i : ℕ) (U : O.{u}) :
    sections (some i) U →ₗ[K.{u}] sections none U where
  toFun x := ⟨fun t => if t = none then x.val none else 0, by
    constructor
    · rintro (_ | n) h
      · exact x.property.1 none h
      · simp at h
    · exact ⟨0, fun n _ => rfl⟩⟩
  map_add' x y := by
    apply Subtype.ext
    funext t
    cases t <;> simp
  map_smul' c x := by
    apply Subtype.ext
    funext t
    cases t <;> simp

lemma tip_ext {U : O.{u}} {x y : sections none U} (h : x.val none = y.val none) :
    x = y := by
  apply Subtype.ext
  funext t
  cases t with
  | none => exact h
  | some n =>
    have z (w : sections none U) : w.val (some n) = 0 := by
      by_contra e
      obtain ⟨_, h', _⟩ := w.property.1 _ e
      contradiction
    exact (z x).trans (z y).symm

lemma proj_surj (i : ℕ) (U : O.{u}) : Function.Surjective (project i U) := by
  intro x
  by_cases h : x.val none = 0
  · exact ⟨0, tip_ext h.symm⟩
  have hu : tip ∈ U := x.property.1 none h
  obtain ⟨m, hm⟩ := U.isOpen hu i
  let y : Option ℕ → K.{u}
    | none => x.val none
    | some n => if m ≤ n then x.val none else 0
  have hy : y ∈ sections (some i) U := by
    constructor
    · rintro (_ | n) hn
      · exact hu
      · by_cases e : m ≤ n
        · exact ⟨i, rfl, hm n e⟩
        · simp [y, e] at hn
    · exact ⟨m, fun n hn => by simp [y, hn]⟩
  exact ⟨⟨y, hy⟩, tip_ext rfl⟩

def onto (i : ℕ) : sheaf.{u} (some i) ⟶ sheaf.{u} none :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (project i U)
      naturality := by intros; rfl }

instance (i : ℕ) : Epi (onto.{u} i) where
  left_cancellation := by
    intro Z g h e
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := proj_surj i U x
    exact congrArg (fun t : sheaf (some i) ⟶ Z => t.hom.app U y) e

-- Images of the members of any cover generate the global module.
lemma local_global (P : C.{u}) (V : ι → O.{u}) (hV : ⊤ ≤ iSup V)
    (S : Submodule K.{u} (P.obj.obj ⊤))
    (h : ∀ i (x : P.obj.obj (V i)), P.obj.map (homOfLE le_top) x ∈ S)
    (x : P.obj.obj ⊤) : x ∈ S := by
  let B := ModuleCat.of K.{u} ((P.obj.obj ⊤) ⧸ S)
  let T : TopCat.Sheaf (Type u) (TopCat.of Fan.{u}) :=
    ⟨homPresheaf P.obj B,
      (isSheaf_iff_isSheaf_of_type _ _).mpr (P.property (op B))⟩
  let f : P.obj.obj ⊤ ⟶ B := ModuleCat.ofHom S.mkQ
  let g : P.obj.obj ⊤ ⟶ B := 0
  have e : f.op = g.op := by
    apply T.eq_of_locally_eq' V ⊤ (fun i => homOfLE le_top) hV
    intro i
    have he : P.obj.map (homOfLE (show V i ≤ ⊤ from le_top)) ≫ f =
        P.obj.map (homOfLE le_top) ≫ g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact (Submodule.Quotient.mk_eq_zero S).mpr (h i y)
    exact congrArg Quiver.Hom.op he
  exact (Submodule.Quotient.mk_eq_zero S).mp
    (congrArg (fun t : op B ⟶ op (P.obj.obj ⊤) => t.unop x) e)

-- Leave out one selected point on every spoke from k onwards.
def window (n : ℕ → ℕ) (k : ULift.{u} ℕ) : O.{u} where
  carrier := {t | match t with
    | tip => True
    | pt i m => i < k.down ∨ m ≠ n i}
  is_open' := by
    intro _ i
    exact ⟨n i + 1, fun m hm => Or.inr (Nat.ne_of_gt hm)⟩

lemma covers (n : ℕ → ℕ) : ⊤ ≤ iSup (window.{u} n) := by
  intro t _
  apply Opens.mem_iSup.mpr
  cases t with
  | tip => exact ⟨⟨0⟩, trivial⟩
  | pt i m => exact ⟨⟨i+1⟩, Or.inl (Nat.lt_succ_self i)⟩

def reading {P : C.{u}} (L : ∀ i, P ⟶ sheaf (some i)) (n : ℕ → ℕ) (i : ℕ) :
    P.obj.obj ⊤ →ₗ[K.{u}] K.{u} :=
  (LinearMap.proj (some (n i))).comp
    ((sections (some i) ⊤).subtype.comp ((L i).hom.app ⊤).hom)

lemma diagonal {P : C.{u}} (L : ∀ i, P ⟶ sheaf (some i)) (n : ℕ → ℕ)
    (x : P.obj.obj ⊤) : ∃ m : ℕ, ∀ i ≥ m, reading L n i x = 0 := by
  let S : Submodule K.{u} (P.obj.obj ⊤) :=
    { carrier := {z | ∃ m : ℕ, ∀ i ≥ m, reading L n i z = 0}
      zero_mem' := ⟨0, fun _ _ => map_zero _⟩
      add_mem' := by
        rintro z w ⟨m, hm⟩ ⟨l, hl⟩
        refine ⟨max m l, fun i hi => ?_⟩
        rw [map_add, hm i ((le_max_left _ _).trans hi), hl i ((le_max_right _ _).trans hi),
          add_zero]
      smul_mem' := by
        rintro c z ⟨m, hm⟩
        exact ⟨m, fun i hi => by rw [map_smul, hm i hi, smul_zero]⟩ }
  apply local_global P (window n) (covers n) S _ x
  intro k y
  refine ⟨k.down, fun i hi => ?_⟩
  let f : window n k ⟶ ⊤ := homOfLE le_top
  let z : sections (some i) (window n k) := (L i).hom.app (window n k) y
  have e : (L i).hom.app ⊤ (P.obj.map f y) = inc le_top z :=
    congrArg (fun t : P.obj.obj (window n k) ⟶ (sheaf (some i)).obj.obj ⊤ => t y)
      ((L i).hom.naturality f)
  change ((L i).hom.app ⊤ (P.obj.map f y)).val (some (n i)) = 0
  rw [e]
  change z.val (some (n i)) = 0
  by_contra hz
  obtain ⟨j, hj, h⟩ := z.property.1 _ hz
  cases hj
  exact h.elim (Nat.not_lt.mpr hi) (fun h' => h' rfl)

-- Every lift to a spoke eventually has the prescribed value. Selecting
-- one such coordinate per spoke and applying the cover forces it to be zero.
lemma vanishes {P : C.{u}} [Projective P] (f : P ⟶ sheaf none)
    (x : P.obj.obj ⊤) : (f.hom.app ⊤ x).val none = 0 := by
  let L (i : ℕ) := Projective.factorThru f (onto i)
  have lift (i : ℕ) : L i ≫ onto i = f := Projective.factorThru_comp f (onto i)
  have h (i : ℕ) : ∃ n : ℕ, ((L i).hom.app ⊤ x).val (some n) = (f.hom.app ⊤ x).val none := by
    let y : sections (some i) ⊤ := (L i).hom.app ⊤ x
    obtain ⟨m, hm⟩ := y.property.2
    refine ⟨m, ?_⟩
    have e : y.val none = (f.hom.app ⊤ x).val none :=
      congrArg (fun t : P ⟶ sheaf none => (t.hom.app ⊤ x).val none) (lift i)
    exact (show y.val (some m) = y.val none from hm m le_rfl).trans e
  choose n hn using h
  obtain ⟨m, hm⟩ := diagonal L n x
  exact (hn m).symm.trans (hm m le_rfl)

lemma no_presentation : ¬ EnoughProjectives C.{u} := by
  intro h
  obtain ⟨p⟩ := h.presentation (sheaf none)
  let z : sheaf.{u} none ⟶ sheaf none := ObjectProperty.homMk 0
  have e : 𝟙 (sheaf.{u} none) = z := by
    apply (cancel_epi p.f).mp
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change p.f.hom.app U x = (0 : sections none U)
    apply tip_ext
    let j : U ⟶ ⊤ := homOfLE le_top
    have k : p.f.hom.app ⊤ (p.p.obj.map j x) = inc le_top (p.f.hom.app U x) :=
      congrArg (fun t : p.p.obj.obj U ⟶ (sheaf none).obj.obj ⊤ => t x)
        (p.f.hom.naturality j)
    have v := vanishes p.f (p.p.obj.map j x)
    rw [k] at v
    exact v
  let one : sections none (⊤ : O.{u}) :=
    ⟨fun t => if t = none then 1 else 0, by
      constructor
      · rintro (_ | n) hn
        · trivial
        · simp at hn
      · exact ⟨0, fun n _ => rfl⟩⟩
  have bad : (1 : K.{u}) = 0 :=
    congrArg (fun t : sheaf.{u} none ⟶ sheaf none => (t.hom.app ⊤ one).val none) e
  exact one_ne_zero bad

end FanExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497189.main) := by
  intro h
  exact FanExample.no_presentation (h FanExample.Fan FanExample.K)

