import OMAStatements.S_mo_453235
import Mathlib

open OMA.S_mo_453235

namespace OMA.P_mo_453235

variable {D : SmallCat} {X : SetDiagram D}

def joinZ {a b c : D.Obj} (z : ZigZag D a b) (w : ZigZag D b c) : ZigZag D a c :=
  match z with
  | .nil _ => w
  | .fwd f t => .fwd f (joinZ t w)
  | .bwd f t => .bwd f (joinZ t w)

lemma joinE {a b c : D.Obj} {z : ZigZag D a b} {w : ZigZag D b c}
    {x : X.obj a} {y : X.obj b} {v : X.obj c}
    (e : EltsZigZag X z x y) (f : EltsZigZag X w y v) :
    Nonempty (EltsZigZag X (joinZ z w) x v) := by
  induction e with
  | nil => exact ⟨f⟩
  | fwd g _ ih => exact ⟨.fwd g (Classical.choice (ih f))⟩
  | bwd g u hu _ ih => exact ⟨.bwd g u hu (Classical.choice (ih f))⟩

lemma symE {a b : D.Obj} {z : ZigZag D a b} {x : X.obj a} {y : X.obj b}
    (e : EltsZigZag X z x y) : ∃ w, Nonempty (EltsZigZag X w y x) := by
  induction e with
  | nil x => exact ⟨.nil _, ⟨.nil x⟩⟩
  | fwd f e ih =>
    obtain ⟨w,⟨t⟩⟩ := ih
    exact ⟨_, joinE t (.bwd f _ rfl (.nil _))⟩
  | bwd f u hu e ih =>
    obtain ⟨w,⟨t⟩⟩ := ih
    cases hu
    exact ⟨_, joinE t (.fwd f (.nil (X.map f u)))⟩

lemma exactC {p q : EltsObj X} (h : Quot.mk (InSameComponent X) p = Quot.mk _ q) :
    InSameComponent X p q := by
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel a b h => exact h
  | refl a => exact ⟨.nil _, ⟨.nil _⟩⟩
  | symm a b _ ih =>
    obtain ⟨z,⟨e⟩⟩ := ih
    exact symE e
  | trans a b c _ _ ih ij =>
    obtain ⟨z,⟨e⟩⟩ := ih
    obtain ⟨w,⟨f⟩⟩ := ij
    exact ⟨_, joinE e f⟩

lemma surj (I : Type) : Function.Surjective (comparisonMap X I) ↔ AKVCondition1 X I := by
  classical
  constructor
  · intro h d x
    obtain ⟨p,hp⟩ := h (fun i => Quot.mk _ (⟨d i,x i⟩ : EltsObj X))
    obtain ⟨p,rfl⟩ := Quot.exists_rep p
    exact ⟨p.base,p.elem,fun i => exactC (congrFun hp i).symm⟩
  · intro h y
    choose p hp using fun i => Quot.exists_rep (y i)
    obtain ⟨d,x,hx⟩ := h (fun i => (p i).base) (fun i => (p i).elem)
    refine ⟨Quot.mk _ ⟨d,x⟩,funext fun i => ?_⟩
    exact (Quot.sound (hx i)).symm.trans (hp i)

lemma nilEq {a : D.Obj} {x y : X.obj a} (e : EltsZigZag X (.nil a) x y) : x = y := by
  cases e
  rfl

lemma liftFam {I : Type} {a b : D.Obj} (z : ZigZag D a b)
    {x : I → X.obj a} {y : I → X.obj b}
    (h : ∀ i, Nonempty (EltsZigZag X z (x i) (y i))) :
    Nonempty (EltsZigZag (powerDiagram X I) z x y) := by
  classical
  induction z with
  | nil a =>
    have he : x = y := funext fun i => nilEq (Classical.choice (h i))
    subst y
    exact ⟨.nil _⟩
  | fwd f z ih =>
    have h' : ∀ i, Nonempty (EltsZigZag X z (X.map f (x i)) (y i)) := by
      intro i
      obtain ⟨e⟩ := h i
      cases e with | fwd _ e => exact ⟨e⟩
    exact ⟨.fwd f (Classical.choice (ih h'))⟩
  | bwd f z ih =>
    have h' : ∀ i, ∃ u, X.map f u = x i ∧ Nonempty (EltsZigZag X z u (y i)) := by
      intro i
      obtain ⟨e⟩ := h i
      cases e with | bwd _ u hu e => exact ⟨u,hu,⟨e⟩⟩
    choose u hu he using h'
    exact ⟨.bwd f u (funext hu) (Classical.choice (ih he))⟩

lemma projE {I : Type} (i : I) : ∀ {a b : D.Obj} {w : ZigZag D a b}
    {y : (powerDiagram X I).obj a} {y' : (powerDiagram X I).obj b},
    EltsZigZag (powerDiagram X I) w y y' → Nonempty (EltsZigZag X w (y i) (y' i)) := by
  intro a b w y y' e
  induction e with
  | nil u => exact ⟨.nil (u i)⟩
  | fwd f _ ih => exact ⟨.fwd f (Classical.choice ih)⟩
  | bwd f u hu _ ih => exact ⟨.bwd f (u i) (congrFun hu i) (Classical.choice ih)⟩

lemma inj (I : Type) : Function.Injective (comparisonMap X I) ↔ AKVCondition2 X I := by
  classical
  constructor
  · intro h d d' x y he
    have hq := h (show comparisonMap X I (Quot.mk _ ⟨d,x⟩) =
        comparisonMap X I (Quot.mk _ ⟨d',y⟩) from funext fun i => Quot.sound (he i))
    obtain ⟨z,⟨e⟩⟩ := exactC hq
    exact ⟨z,fun i => projE i e⟩
  · intro h p q he
    obtain ⟨⟨d,x⟩,rfl⟩ := Quot.exists_rep p
    obtain ⟨⟨d',y⟩,rfl⟩ := Quot.exists_rep q
    obtain ⟨z,hz⟩ := h d d' x y (fun i => exactC (congrFun he i))
    exact Quot.sound ⟨z,liftFam z hz⟩

lemma bij (I : Type) : IsBijective (comparisonMap X I) ↔ AKVCondition1 X I ∧ AKVCondition2 X I := by
  unfold IsBijective
  rw [inj, surj, and_comm]

lemma collapse {I : Type} (h : IsFilteredFor I D)
    {a b : D.Obj} {z : ZigZag D a b} {x : X.obj a} {y : X.obj b}
    (e : EltsZigZag X z x y) :
    ∃ (c : D.Obj) (f : D.Hom a c) (g : D.Hom b c), X.map f x = X.map g y := by
  induction e with
  | nil x => exact ⟨_,D.id _, D.id _,rfl⟩
  | fwd f e ih =>
    obtain ⟨c,g,k,hk⟩ := ih
    exact ⟨c,D.comp g f,k,(X.map_comp g f _).trans hk⟩
  | bwd f u hu e ih =>
    obtain ⟨c,g,k,hk⟩ := ih
    obtain ⟨v,⟨l,m⟩⟩ := h.bin_cocone c _
    obtain ⟨w,t,ht⟩ := h.bin_coeq (D.comp l g) (D.comp m f)
    refine ⟨w,D.comp t m,D.comp t (D.comp l k),?_⟩
    rw [←hu]
    simp only [X.map_comp]
    have eq := congrArg (fun f => X.map f u) ht
    simp only [X.map_comp] at eq
    rw [←eq, hk]

lemma filtered {I : Type} (h : IsFilteredFor I D) :
    UniformLengthTwoZigZag X I ∧ IsBijective (comparisonMap X I) := by
  classical
  have hc : AKVCondition1 X I := by
    intro d x
    obtain ⟨c,⟨f⟩⟩ := h.fam_cocone d
    exact ⟨c,fun i => X.map (f i) (x i),fun i => ⟨_,⟨.fwd (f i) (.nil _)⟩⟩⟩
  have hu : UniformLengthTwoZigZag X I := by
    intro d d' x y he
    by_cases hi : Nonempty I
    · let i₀ := Classical.choice hi
      choose c f g hfg using fun i => collapse h (Classical.choice (Classical.choose_spec (he i)))
      obtain ⟨v,⟨k⟩⟩ := h.fam_cocone c
      obtain ⟨w,l,hl⟩ := h.fam_coeq (fun i => D.comp (k i) (f i))
      obtain ⟨t,m,hm⟩ := h.fam_coeq (fun i => D.comp l (D.comp (k i) (g i)))
      let F := D.comp m (D.comp l (D.comp (k i₀) (f i₀)))
      let G := D.comp m (D.comp l (D.comp (k i₀) (g i₀)))
      refine ⟨.fwd F (.bwd G (.nil _)),by rfl,fun i => ⟨.fwd F (.bwd G (y i) ?_ (.nil _))⟩⟩
      dsimp [F,G]
      rw [←hm i i₀, ←hl i i₀]
      simp only [X.map_comp, hfg i]
    · obtain ⟨v,⟨f,g⟩⟩ := h.bin_cocone d d'
      exact ⟨.fwd f (.bwd g (.nil _)),by rfl,fun i => False.elim (hi ⟨i⟩)⟩
  exact ⟨hu,(bij I).mpr ⟨hc,fun d d' x y he => by
    obtain ⟨z,_,hz⟩ := hu d d' x y he
    exact ⟨z,hz⟩⟩⟩

lemma finiteFiltered (n : Nat) : IsFilteredFor (Fin n) natPosetCat := by
  unfold natPosetCat
  constructor
  · exact ⟨0⟩
  · intro a b
    exact ⟨max a b,⟨⟨le_max_left _ _⟩,⟨le_max_right _ _⟩⟩⟩
  · intro a b f g
    exact ⟨b,⟨le_refl _⟩,Subsingleton.elim _ _⟩
  · intro f
    exact ⟨Finset.univ.sup f,⟨fun i => ⟨Finset.le_sup (Finset.mem_univ i)⟩⟩⟩
  · intro a b u
    exact ⟨b,⟨le_refl _⟩,fun _ _ => Subsingleton.elim _ _⟩

lemma truncPair (a x : Nat) : InSameComponent truncSubDiagram ⟨a,x⟩ ⟨(0 : Nat),(0 : Nat)⟩ := by
  let c : Nat := a + x
  have f : natPosetCat.Hom a c := ⟨by dsimp [c]; omega⟩
  have g : natPosetCat.Hom (0 : Nat) c := ⟨Nat.zero_le _⟩
  change ∃ z : ZigZag natPosetCat a (0 : Nat), Nonempty (EltsZigZag truncSubDiagram z x (0 : Nat))
  refine ⟨ZigZag.fwd f (ZigZag.bwd g (@ZigZag.nil natPosetCat (0 : Nat))),⟨?_⟩⟩
  refine EltsZigZag.fwd f ?_
  refine EltsZigZag.bwd g (0 : Nat) ?_ ?_
  · change 0 - (c - 0) = x - (c - a)
    dsimp [c]
    omega
  · exact EltsZigZag.nil (X := truncSubDiagram) (a := (0 : Nat)) (0 : Nat)

lemma truncC : AKVCondition1 truncSubDiagram Nat := by
  intro d x
  exact ⟨(0 : Nat),fun _ => (0 : Nat),fun i => truncPair (d i) (x i)⟩

lemma arithF (x y k v : Nat) (h : x - v ≤ y + k) : x ≤ y + (k + v) := by omega

lemma arithB (x y k u v : Nat) (h : u ≤ y+k) (hu : u-v=x) : x ≤ y+k := by omega

lemma boundZ {a b : natPosetCat.Obj} (z : ZigZag natPosetCat a b) :
    ∃ k : Nat, ∀ {x : truncSubDiagram.obj a} {y : truncSubDiagram.obj b}, EltsZigZag truncSubDiagram z x y → Nat.le x (Nat.add y k) := by
  induction z with
  | nil => exact ⟨0,fun e => by cases e; exact Nat.le_refl _⟩
  | @fwd a b c f z ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨Nat.add k (Nat.sub b a),fun e => ?_⟩
    cases e with
    | fwd _ e =>
      have h := hk e
      change Nat.le (Nat.sub _ (Nat.sub b a)) (Nat.add _ k) at h
      exact arithF _ _ _ _ h
  | @bwd a b c f z ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k,fun e => ?_⟩
    cases e with
    | bwd _ u hu e =>
      have h := hk e
      change Nat.sub u (Nat.sub a b) = _ at hu
      exact arithB _ _ _ _ _ h hu

lemma truncNot : ¬ AKVCondition2 truncSubDiagram Nat := by
  intro h
  obtain ⟨z,hz⟩ := h (0 : Nat) (0 : Nat) id (fun _ => (0 : Nat)) (fun i => truncPair 0 i)
  obtain ⟨k,hk⟩ := boundZ z
  have hh := hk (Classical.choice (hz (k+1)))
  change k+1 ≤ 0+k at hh
  omega

end OMA.P_mo_453235

open OMA.P_mo_453235

theorem OMA.solution : type_of% @OMA.S_mo_453235.main := by
  exact ⟨fun _ _ I => surj I,fun _ _ I => inj I,fun _ _ I => bij I,
    fun _ _ _ h => filtered h,
    fun n X => (filtered (X := X) (finiteFiltered n)).2,
    truncC,(surj _).mpr truncC,truncNot,
    fun h => truncNot ((inj _).mp h),fun h => truncNot ((inj _).mp h.1)⟩
