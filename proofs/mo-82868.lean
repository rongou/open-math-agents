import OMAStatements.S_mo_82868

/-!
Concatenation acts by block sums in each colour. The associator and unitors
are the canonical transports, and the block maps satisfy their coherence
laws. A scalar species is a functor into the groupoid of finite cardinals.
For every ordered cut, induce the product of the two decoration sets along
the inclusion of the two block permutation groups into the whole group.
The action changing frames is free. Orbit counting therefore gives the
ordered Cauchy product after division by the group order. Equivariant
bijections between decorations induce maps on these quotients, making the
construction bifunctorial. Whiskering lifts it to word endofunctors.
-/
noncomputable section

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u

theorem iso_iff {X : Type u} [DecidableEq X] (a b : Word X) :
    Nonempty (a ≅ b) ↔ a.letters=b.letters := by
  constructor
  · rintro ⟨f⟩
    exact f.hom.1.down
  · intro h
    have e : a=b := by cases a;cases b;cases h;rfl
    exact ⟨eqToIso e⟩

theorem erased_iso_iff {X : Type u} [DecidableEq X] (a b : Word X) :
    Nonempty (eraseOrder a ≅ eraseOrder b) ↔ a.letters.Perm b.letters := by
  rw [List.perm_iff_count]
  constructor
  · rintro ⟨f⟩ x
    exact Fin.equiv_iff_eq.mp ⟨f.hom x⟩
  · intro h
    let f : eraseOrder a ⟶ eraseOrder b := fun x => finCongr (h x)
    exact ⟨asIso f⟩

end OMA.S_mo_82868
end

section
open CategoryTheory
open scoped BigOperators
namespace OMA.S_mo_82868
universe u

lemma join_counts {X : Type u} [DecidableEq X] (a b : Word X) (x : X) :
    (eraseOrder (join a b)).size x = (eraseOrder a).size x + (eraseOrder b).size x := by
  exact List.count_append

def endEquiv {X : Type u} [DecidableEq X] (w : Word X) :
    (w ⟶ w) ≃ ((x : X) → Equiv.Perm (Fin (w.letters.count x))) where
  toFun f := f.2
  invFun g := ⟨⟨rfl⟩,g⟩
  left_inv _ := Prod.ext (Subsingleton.elim ..) rfl
  right_inv _ := rfl

theorem automorphism_count {X : Type u} [Fintype X] [DecidableEq X] (w : Word X) :
    Nat.card (w ⟶ w) = ∏ x : X, (w.letters.count x).factorial := by
  rw [Nat.card_congr (endEquiv w),Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl fun x _ => by rw [Fintype.card_perm,Fintype.card_fin]

theorem one_letter_count (w : Word Unit) : Nat.card (w ⟶ w) = w.letters.length.factorial := by
  have length_count (l : List Unit) : l.count () = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => cases a; simp [List.count_cons,ih]
  rw [automorphism_count]
  simpa only [Fintype.prod_unique] using congrArg Nat.factorial (length_count w.letters)

end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u

def monoWord {X : Type u} (x : X) (n : ℕ) : Word X := ⟨List.replicate n x⟩

def sameFiber {X : Type u} [DecidableEq X] (x : X) (n : ℕ) :
    Fin ((monoWord x n).letters.count x) ≃ Fin n :=
  finCongr (by simp [monoWord])

def liftPerm {X : Type u} [DecidableEq X] (x : X) {m n : ℕ} (f : Fin m ≃ Fin n) :
    monoWord x m ⟶ monoWord x n :=
  ⟨⟨congrArg (fun k => List.replicate k x) (Fin.equiv_iff_eq.mp ⟨f⟩)⟩, fun y =>
    if h : y=x then by
      subst y
      exact ((sameFiber x m).trans f).trans (sameFiber x n).symm
    else finCongr (by simp [eraseOrder,monoWord,List.count_replicate,h,Ne.symm h])⟩

def monochrome {X : Type u} [DecidableEq X] (x : X) : Size ⥤ Word X where
  obj a := monoWord x a.n
  map f := liftPerm x f
  map_id a := by
    apply Prod.ext (Subsingleton.elim ..)
    funext y
    by_cases h : y=x
    · subst y
      ext k
      simp [liftPerm,CategoryStruct.id,Equiv.trans_apply] <;> rfl
    · ext k
      simp [liftPerm,h,CategoryStruct.id,finCongr]
  map_comp {a b c} f g := by
    apply Prod.ext (Subsingleton.elim ..)
    funext y
    by_cases h : y=x
    · subst y
      ext k
      simp [liftPerm,CategoryStruct.comp,Equiv.trans_apply] <;> rfl
    · ext k
      simp [liftPerm,h,CategoryStruct.comp,finCongr]

def atColor {X : Type u} [DecidableEq X] (x : X) {m n : Size}
    (f : monoWord x m.n ⟶ monoWord x n.n) : m ⟶ n :=
  (((sameFiber x m.n).symm).trans (f.2 x)).trans (sameFiber x n.n)

lemma at_lift {X : Type u} [DecidableEq X] (x : X) {m n : Size} (f : m ⟶ n) :
    atColor x (liftPerm x f) = f := by
  apply Equiv.ext; intro k
  simp [liftPerm,atColor,Equiv.trans_apply] <;> rfl

lemma lift_at {X : Type u} [DecidableEq X] (x : X) {m n : Size}
    (f : monoWord x m.n ⟶ monoWord x n.n) : liftPerm x (atColor x f) = f := by
  apply Prod.ext (Subsingleton.elim ..)
  funext y
  by_cases h : y=x
  · subst y
    ext k
    simp [liftPerm,atColor,Equiv.trans_apply] <;> rfl
  · ext k
    exact (Fin.elim0 (Fin.cast (by simp [eraseOrder,monoWord,List.count_replicate,Ne.symm h] :
      (eraseOrder (monoWord x m.n)).size y = 0) k))

def fullyFaithfulMono {X : Type u} [DecidableEq X] (x : X) :
    (monochrome x).FullyFaithful where
  preimage := atColor x
  map_preimage := lift_at x
  preimage_map := at_lift x

lemma one_essential (w : Word Unit) : ∃ n : Size, Nonempty ((monochrome ()).obj n ≅ w) := by
  refine ⟨⟨w.letters.length⟩,(iso_iff _ _).mpr ?_⟩
  change List.replicate w.letters.length () = w.letters
  induction w.letters with
  | nil => rfl
  | cons a l ih => cases a; simp [List.replicate_succ,ih]

noncomputable def oneEquivalence : Size ≌ Word Unit := by
  let F := monochrome ()
  letI : F.Full := (fullyFaithfulMono ()).full
  letI : F.Faithful := (fullyFaithfulMono ()).faithful
  letI : F.EssSurj := ⟨one_essential⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence
end OMA.S_mo_82868
end

section
namespace OMA.S_mo_82868
open CategoryTheory
universe u

lemma eq_of_arrow {X : Type u} [DecidableEq X] {a b : Word X} (f : a ⟶ b) : a=b := by
  cases a;cases b;exact congrArg Word.mk f.1.down

def loopOf {X : Type u} [DecidableEq X] {w : Word X} (p : Sym w) : w ⟶ w := ⟨⟨rfl⟩,p⟩

def blockSplit {X : Type u} [DecidableEq X] (u v : Word X) (x : X) :
    Fin (u.letters.count x) ⊕ Fin (v.letters.count x) ≃ Fin ((join u v).letters.count x) :=
  finSumFinEquiv.trans (finCongr (join_counts u v x).symm)

def blockHom {X : Type u} [DecidableEq X] (u v : Word X) :
    Sym u × Sym v →* Sym (join u v) where
  toFun g x := (blockSplit u v x).permCongr (Equiv.Perm.sumCongrHom _ _ (g.1 x,g.2 x))
  map_one' := by
    funext x
    change (blockSplit u v x).permCongrHom ((Equiv.Perm.sumCongrHom _ _) 1) = 1
    rw [map_one,map_one]
  map_mul' g h := by
    funext x
    exact (congrArg (blockSplit u v x).permCongr ((Equiv.Perm.sumCongrHom _ _).map_mul (g.1 x,g.2 x) (h.1 x,h.2 x))).trans
      ((blockSplit u v x).permCongr_mul _ _)

theorem block_injective {X : Type u} [DecidableEq X] (u v : Word X) :
    Function.Injective (blockHom u v) := by
  intro g h eq
  have hx (x : X) : (g.1 x,g.2 x)=(h.1 x,h.2 x) :=
    Equiv.Perm.sumCongrHom_injective ((blockSplit u v x).permCongr.injective (congrFun eq x))
  exact Prod.ext (funext fun x => congrArg Prod.fst (hx x)) (funext fun x => congrArg Prod.snd (hx x))

def sizeAction {X : Type u} [DecidableEq X] (F : Word X ⥤ Size) (w : Word X) :
    Sym w →* Equiv.Perm (Fin (F.obj w).n) where
  toFun p := F.map (loopOf p)
  map_one' := F.map_id w
  map_mul' p q := F.map_comp (loopOf q) (loopOf p)

def transferMap {X : Type u} [DecidableEq X] (n : Word X → ℕ)
    (a : ∀ w : Word X, Sym w →* Equiv.Perm (Fin (n w)))
    {u v : Word X} (e : u=v) (f : u ⟶ v) : Fin (n u) ≃ Fin (n v) := by
  subst v;exact a u f.2

def fromAction {X : Type u} [DecidableEq X] (n : Word X → ℕ)
    (a : ∀ w : Word X, Sym w →* Equiv.Perm (Fin (n w))) : Word X ⥤ Size where
  obj w := ⟨n w⟩
  map f := transferMap n a (eq_of_arrow f) f
  map_id w := (a w).map_one
  map_comp {u v w} f g := by
    obtain rfl := eq_of_arrow f
    obtain rfl := eq_of_arrow g
    exact (a u).map_mul g.2 f.2

def concatMap {X : Type u} [DecidableEq X] {a b c d : Word X} (f : a ⟶ c) (g : b ⟶ d) :
    join a b ⟶ join c d := by
  obtain rfl := eq_of_arrow f
  obtain rfl := eq_of_arrow g
  exact loopOf (blockHom a b (f.2,g.2))

def concatFunctor {X : Type u} [DecidableEq X] : (Word X × Word X) ⥤ Word X where
  obj p := join p.1 p.2
  map f := concatMap f.1 f.2
  map_id p := Prod.ext (Subsingleton.elim ..) ((blockHom p.1 p.2).map_one)
  map_comp {p q r} f g := by
    rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩;rcases r with ⟨e,h⟩
    obtain rfl := eq_of_arrow f.1
    obtain rfl := eq_of_arrow f.2
    obtain rfl := eq_of_arrow g.1
    obtain rfl := eq_of_arrow g.2
    exact Prod.ext (Subsingleton.elim ..) ((blockHom a b).map_mul (g.1.2,g.2.2) (f.1.2,f.2.2))

end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u
variable {X : Type u} [DecidableEq X]

/-- An arrow permutes the first multiplicity-many indices of each colour and fixes the rest. -/
def indexMap {a b : Word X} (f : a ⟶ b) (x : X) (i : ℕ) : ℕ :=
  if h : i<a.letters.count x then (f.2 x ⟨i,h⟩).val else i

lemma index_ext {a b : Word X} {f g : a ⟶ b}
    (h : ∀ x i, indexMap f x i = indexMap g x i) : f=g := by
  apply Prod.ext (Subsingleton.elim ..)
  funext x
  apply Equiv.ext; intro k; apply Fin.ext
  have hk : k.val < a.letters.count x := k.isLt
  simpa only [indexMap,dif_pos hk] using h x k.val

lemma index_id (a : Word X) (x : X) (i : ℕ) : indexMap (𝟙 a) x i = i := by
  unfold indexMap; split <;> rfl

lemma index_comp {a b c : Word X} (f : a ⟶ b) (g : b ⟶ c) (x : X) (i : ℕ) :
    indexMap (f ≫ g) x i = indexMap g x (indexMap f x i) := by
  obtain rfl := eq_of_arrow f
  by_cases h : i<a.letters.count x
  · have hf : (f.2 x ⟨i,h⟩).val < a.letters.count x := (f.2 x ⟨i,h⟩).isLt
    simp only [indexMap,dif_pos h,dif_pos hf];rfl
  · simp [indexMap,h]

lemma index_cast {a b : Word X} (h : a=b) (x : X) (i : ℕ) :
    indexMap (eqToHom h) x i = i := by subst b; exact index_id _ _ _

lemma block_left (a b : Word X) (f : Sym a) (g : Sym b) (x : X) (k : Fin (a.letters.count x)) :
    (blockHom a b (f,g) x ((blockSplit a b x) (.inl k))).val = (f x k).val := by
  change ((blockSplit a b x).permCongr _ ((blockSplit a b x) (.inl k))).val = _
  rw [Equiv.permCongr_apply,(blockSplit a b x).symm_apply_apply]
  rfl

lemma block_right (a b : Word X) (f : Sym a) (g : Sym b) (x : X) (k : Fin (b.letters.count x)) :
    (blockHom a b (f,g) x ((blockSplit a b x) (.inr k))).val = a.letters.count x+(g x k).val := by
  change ((blockSplit a b x).permCongr _ ((blockSplit a b x) (.inr k))).val = _
  rw [Equiv.permCongr_apply,(blockSplit a b x).symm_apply_apply]
  rfl

lemma index_tensor {a b c d : Word X} (f : a ⟶ c) (g : b ⟶ d) (x : X) (i : ℕ) :
    indexMap (concatMap f g) x i =
      if i<a.letters.count x then indexMap f x i else a.letters.count x + indexMap g x (i-a.letters.count x) := by
  obtain rfl := eq_of_arrow f
  obtain rfl := eq_of_arrow g
  have sum : (join a b).letters.count x = a.letters.count x + b.letters.count x := join_counts _ _ _
  by_cases hl : i<a.letters.count x
  · have hw : i < (join a b).letters.count x := by omega
    simp only [if_pos hl,indexMap,dif_pos hl,dif_pos hw]
    exact block_left a b f.2 g.2 x ⟨i,hl⟩
  · rw [if_neg hl]
    by_cases hr : i-a.letters.count x < b.letters.count x
    · have hw : i < (join a b).letters.count x := by omega
      simp only [indexMap,dif_pos hr,dif_pos hw]
      let k : Fin (b.letters.count x) := ⟨_,hr⟩
      have ek : (⟨i,hw⟩ : Fin ((join a b).letters.count x)) = (blockSplit a b x) (.inr k) := by
        apply Fin.ext;change i=a.letters.count x+(i-a.letters.count x);omega
      change (blockHom a b (f.2,g.2) x ⟨i,hw⟩).val = _
      rw [ek];exact block_right _ _ _ _ _ _
    · have hw : ¬i < (join a b).letters.count x := by omega
      simp only [indexMap,dif_neg hr,dif_neg hw];omega

end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u
variable {X : Type u} [DecidableEq X]

def emptyWord (X : Type u) : Word X := ⟨[]⟩
lemma join_assoc (a b c : Word X) : join (join a b) c = join a (join b c) :=
  congrArg Word.mk (List.append_assoc ..)
lemma join_empty (a : Word X) : join a (emptyWord X) = a := by cases a; simp [join,emptyWord]
lemma empty_join (a : Word X) : join (emptyWord X) a = a := by cases a;rfl

lemma concat_comp {a b c d e h : Word X} (f : a ⟶ c) (g : b ⟶ d) (f' : c ⟶ e) (g' : d ⟶ h) :
    concatMap f g ≫ concatMap f' g' = concatMap (f ≫ f') (g ≫ g') :=
  (concatFunctor.map_comp (X:= (a,b)) (Y:=(c,d)) (Z:=(e,h)) (f,g) (f',g')).symm

lemma concat_id (a b : Word X) : concatMap (𝟙 a) (𝟙 b) = 𝟙 (join a b) := concatFunctor.map_id (a,b)

lemma tensor_cast {a b c d : Word X} (e : a=c) (h : b=d) :
    concatMap (eqToHom e) (eqToHom h) = eqToHom (congrArg₂ join e h) := by
  subst c;subst d;exact concat_id _ _

lemma assoc_natural {a b c d e h : Word X} (f : a ⟶ d) (g : b ⟶ e) (j : c ⟶ h) :
    concatMap (concatMap f g) j ≫ eqToHom (join_assoc d e h) =
      eqToHom (join_assoc a b c) ≫ concatMap f (concatMap g j) := by
  apply index_ext;intro x i
  rw [index_comp,index_cast,index_comp,index_cast]
  have sizes : (join a b).letters.count x = a.letters.count x + b.letters.count x := join_counts _ _ _
  simp only [index_tensor,sizes]
  by_cases l : i<a.letters.count x
  · have m : i<a.letters.count x+b.letters.count x := by omega
    simp only [if_pos l,if_pos m]
  · by_cases m : i<a.letters.count x+b.letters.count x
    · have r : i-a.letters.count x < b.letters.count x := by omega
      simp only [if_neg l,if_pos m,if_pos r]
    · have r : ¬i-a.letters.count x < b.letters.count x := by omega
      simp only [if_neg l,if_neg m,if_neg r,Nat.sub_sub,Nat.add_assoc]

lemma left_natural {a b : Word X} (f : a ⟶ b) :
    concatMap (𝟙 (emptyWord X)) f ≫ eqToHom (empty_join b) = eqToHom (empty_join a) ≫ f := by
  apply index_ext;intro x i
  rw [index_comp,index_cast,index_comp,index_cast]
  simp only [index_tensor,emptyWord,List.count_nil,Nat.not_lt_zero,if_false,
    Nat.sub_zero,Nat.zero_add]

lemma right_natural {a b : Word X} (f : a ⟶ b) :
    concatMap f (𝟙 (emptyWord X)) ≫ eqToHom (join_empty b) = eqToHom (join_empty a) ≫ f := by
  apply index_ext;intro x i
  simp only [index_comp,index_cast,index_tensor,index_id]
  by_cases h : i<a.letters.count x
  · simp [h]
  · simp [h,indexMap];omega

instance wordMonoidal : MonoidalCategory (Word X) where
  tensorObj := join
  whiskerLeft a {_ _} g := concatMap (𝟙 a) g
  whiskerRight f b := concatMap f (𝟙 b)
  tensorHom := concatMap
  tensorUnit := emptyWord X
  associator a b c := eqToIso (join_assoc a b c)
  leftUnitor a := eqToIso (empty_join a)
  rightUnitor a := eqToIso (join_empty a)
  tensorHom_def f g := by change _ = concatMap _ _ ≫ concatMap _ _;rw [concat_comp,Category.comp_id,Category.id_comp]
  id_tensorHom_id := concat_id
  tensorHom_comp_tensorHom f g h j := (concat_comp f g h j)
  whiskerLeft_id := concat_id
  id_whiskerRight := concat_id
  associator_naturality := assoc_natural
  leftUnitor_naturality := left_natural
  rightUnitor_naturality := right_natural
  pentagon a b c d := by
    change concatMap (eqToHom (join_assoc a b c)) (eqToHom (rfl : d=d)) ≫
      eqToHom (join_assoc a (join b c) d) ≫ concatMap (eqToHom (rfl : a=a)) (eqToHom (join_assoc b c d)) =
      eqToHom (join_assoc (join a b) c d) ≫ eqToHom (join_assoc a b (join c d))
    simp only [tensor_cast,eqToHom_trans]
  triangle a b := by
    change eqToHom (join_assoc a (emptyWord X) b) ≫ concatMap (eqToHom (rfl : a=a)) (eqToHom (empty_join b)) =
      concatMap (eqToHom (join_empty a)) (eqToHom (rfl : b=b))
    simp only [tensor_cast,eqToHom_trans]

end OMA.S_mo_82868
end

section
namespace OMA.S_mo_82868

section
variable {G H E : Type*} [Group G] [Group H]
/-- Frames with an H-decoration. Changing its H-frame acts freely on the first coordinate. -/
structure Frame (i : H →* G) (a : H →* Equiv.Perm E) where
  base : G
  value : E

variable (i : H →* G) (a : H →* Equiv.Perm E)

lemma Frame.ext {i : H →* G} {a : H →* Equiv.Perm E} {p q : Frame i a} (h : p.base=q.base) (e : p.value=q.value) : p=q := by
  cases p;cases q;cases h;cases e;rfl

def frameEquiv : Frame i a ≃ G × E where
  toFun p := (p.base,p.value)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance frameFinite [Finite G] [Finite E] : Finite (Frame i a) :=
  Finite.of_equiv (G × E) (frameEquiv i a).symm

instance frameAction : MulAction H (Frame i a) where
  smul h p := ⟨p.base * (i h)⁻¹,a h p.value⟩
  one_smul p := by
    apply Frame.ext
    · change p.base*(i 1)⁻¹ = p.base; simp
    · change a 1 p.value = p.value; simp
  mul_smul h k p := by
    apply Frame.ext
    · change p.base*(i (h*k))⁻¹=(p.base*(i k)⁻¹)*(i h)⁻¹
      simp [mul_assoc]
    · change a (h*k) p.value = a h (a k p.value); rw [map_mul]; rfl

abbrev Induced := MulAction.orbitRel.Quotient H (Frame i a)

def translated (g : G) (p : Frame i a) : Frame i a := ⟨g*p.base,p.value⟩

theorem translate_smul (g : G) (h : H) (p : Frame i a) :
    translated i a g (h • p) = h • translated i a g p := by
  apply Frame.ext
  · exact (mul_assoc _ _ _).symm
  · rfl

def inducedMap (g : G) : Induced i a → Induced i a :=
  Quotient.map (translated i a g) (by
    intro p q h
    obtain ⟨k,hk⟩ := MulAction.mem_orbit_iff.mp ((MulAction.orbitRel_apply).mp h)
    apply MulAction.orbitRel_apply.mpr
    exact ⟨k,(translate_smul i a g k q).symm.trans (congrArg (translated i a g) hk)⟩)

instance inducedAction : MulAction G (Induced i a) where
  smul := inducedMap i a
  one_smul p := by
    induction p using Quotient.inductionOn with
    | _ p =>
      change Quotient.mk _ (translated i a 1 p) = Quotient.mk _ p
      exact congrArg _ (by apply Frame.ext <;> simp [translated] : translated i a 1 p=p)
  mul_smul g h p := by
    induction p using Quotient.inductionOn with
    | _ p =>
      change Quotient.mk _ (translated i a (g*h) p) = Quotient.mk _ (translated i a g (translated i a h p))
      exact congrArg _ (by apply Frame.ext <;> simp [translated,mul_assoc] :
        translated i a (g*h) p=translated i a g (translated i a h p))

noncomputable def orbitFrames (hi : Function.Injective i) (p : Frame i a) :
    H ≃ MulAction.orbit H p := by
  apply Equiv.ofBijective (fun h : H => ⟨h • p,MulAction.mem_orbit p h⟩)
  constructor
  · intro h k he
    have e := congrArg (fun z : MulAction.orbit H p => z.val.base) he
    change p.base*(i h)⁻¹=p.base*(i k)⁻¹ at e
    exact hi (inv_injective (mul_left_cancel e))
  · rintro ⟨q,hq⟩
    obtain ⟨h,he⟩ := MulAction.mem_orbit_iff.mp hq
    exact ⟨h,Subtype.ext he⟩

theorem induced_count (hi : Function.Injective i) :
    Nat.card (Induced i a) * Nat.card H = Nat.card G * Nat.card E := by
  let e := (MulAction.selfEquivSigmaOrbits H (Frame i a)).trans
    (Equiv.sigmaEquivProdOfEquiv (fun q => (orbitFrames i a hi q.out).symm))
  rw [← Nat.card_prod,← Nat.card_congr e,Nat.card_congr (frameEquiv i a),Nat.card_prod]

end
end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u v
noncomputable section
variable {X : Type u} [DecidableEq X]

/-- A (scalar-valued) species uses finite cardinals and their bijections as coefficients. -/
abbrev Species (X : Type u) [DecidableEq X] := Word X ⥤ Size

def nameElements (D : Type v) [Finite D] : D ≃ Fin (Nat.card D) := by
  letI := Fintype.ofFinite D
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

def onFinite (D : Word X → Type v) [∀ w, Finite (D w)]
    (a : ∀ w : Word X, Sym w →* Equiv.Perm (D w)) : Species X :=
  fromAction (fun w => Nat.card (D w)) (fun w => (nameElements (D w)).permCongrHom.toMonoidHom.comp (a w))

theorem joined_cut (w : Word X) (k : Fin (w.letters.length+1)) :
    join (leftWord w k) (rightWord w k) = w := by
  cases w with | mk l => exact congrArg Word.mk (List.take_append_drop k.val l)

def intoWhole {a b w : Word X} (h : join a b = w) : Sym a × Sym b →* Sym w :=
  h ▸ blockHom a b

theorem into_injective {a b w : Word X} (h : join a b = w) : Function.Injective (intoWhole h) := by
  subst w
  exact block_injective a b

abbrev Decorations (F G : Species X) (a b : Word X) := Fin (F.obj a).n × Fin (G.obj b).n

def pairAction (F G : Species X) (a b : Word X) : Sym a × Sym b →* Equiv.Perm (Decorations F G a b) where
  toFun p := Equiv.prodCongr (sizeAction F a p.1) (sizeAction G b p.2)
  map_one' := by change Equiv.prodCongr (sizeAction F a 1) (sizeAction G b 1) = 1; rw [map_one,map_one];rfl
  map_mul' p q := by
    change Equiv.prodCongr (sizeAction F a (p.1*q.1)) (sizeAction G b (p.2*q.2)) = _
    rw [map_mul,map_mul];rfl

abbrev Part (F G : Species X) (w : Word X) (k : Fin (w.letters.length+1)) :=
  Induced (intoWhole (joined_cut w k)) (pairAction F G (leftWord w k) (rightWord w k))

abbrev Structures (F G : Species X) (w : Word X) :=
  (k : Fin (w.letters.length+1)) × Part F G w k

def allCuts (F G : Species X) (w : Word X) : Sym w →* Equiv.Perm (Structures F G w) :=
  (Equiv.Perm.sigmaCongrRightHom (fun k => Part F G w k)).comp
    (MonoidHom.pi (fun k => MulAction.toPermHom (Sym w) (Part F G w k)))

variable [Fintype X]

def cauchy (F G : Species X) : Species X := onFinite (Structures F G) (allCuts F G)

/-- Exponential coefficient at one ordered word, normalized by its automorphism count. -/
def coefficient (F : Species X) (w : Word X) : ℚ := (F.obj w).n / (Nat.card (Sym w) : ℚ)

theorem part_count (F G : Species X) (w : Word X) (k : Fin (w.letters.length+1)) :
    Nat.card (Part F G w k) * (Nat.card (Sym (leftWord w k)) * Nat.card (Sym (rightWord w k))) =
    Nat.card (Sym w) * ((F.obj (leftWord w k)).n * (G.obj (rightWord w k)).n) := by
  have h := induced_count (intoWhole (joined_cut w k)) (pairAction F G (leftWord w k) (rightWord w k))
    (into_injective (joined_cut w k))
  simpa only [Nat.card_prod,Decorations,Nat.card_fin] using h

theorem cauchy_coeff (F G : Species X) (w : Word X) :
    coefficient (cauchy F G) w = ∑ k : Fin (w.letters.length+1),
      coefficient F (leftWord w k) * coefficient G (rightWord w k) := by
  change ((Nat.card (Structures F G w):ℕ):ℚ) / (Nat.card (Sym w):ℚ) = _
  rw [Nat.card_sigma,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro k _
  have hx : (Nat.card (Sym w):ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=Sym w)).ne'
  have hl : (Nat.card (Sym (leftWord w k)):ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=Sym (leftWord w k))).ne'
  have hr : (Nat.card (Sym (rightWord w k)):ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=Sym (rightWord w k))).ne'
  have eq := (Nat.cast_inj (R:=ℚ)).mpr (part_count F G w k)
  push_cast at eq
  unfold coefficient
  field_simp
  linear_combination eq

end
end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u
noncomputable section
variable {X : Type u} [DecidableEq X] [Fintype X]

def addSpecies (F G : Species X) : Species X :=
  onFinite (fun w => Fin (F.obj w).n ⊕ Fin (G.obj w).n)
    (fun w => (Equiv.Perm.sumCongrHom _ _).comp ((sizeAction F w).prod (sizeAction G w)))

theorem add_coeff (F G : Species X) (w : Word X) :
    coefficient (addSpecies F G) w = coefficient F w + coefficient G w := by
  change ((Nat.card (Fin (F.obj w).n ⊕ Fin (G.obj w).n):ℕ):ℚ) / (Nat.card (Sym w):ℚ) = _
  simp only [Nat.card_sum,Nat.card_fin,Nat.cast_add,add_div,coefficient]

def forgetLabels : Word X ⥤ Size :=
  onFinite (fun w => (x : X) × Fin (w.letters.count x)) (fun w => Equiv.Perm.sigmaCongrRightHom _)

lemma label_count (w : Word X) : (forgetLabels.obj w).n = w.letters.length := by
  change Nat.card ((x : X) × Fin (w.letters.count x)) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [← List.sum_toFinset_count_eq_length w.letters]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => List.count_eq_zero_of_not_mem (by simpa using hx))).symm

lemma project_coeff (F : Word X ⥤ Word X) (w : Word X) :
    coefficient (F ⋙ forgetLabels) w = endCoeff F w := by
  simp only [coefficient,endCoeff,Functor.comp_obj,label_count]

lemma embed_coeff (x : X) (F : Species X) (w : Word X) :
    endCoeff (F ⋙ monochrome x) w = coefficient F w := by
  change ((List.replicate (F.obj w).n x).length:ℚ) / _ = _
  simp only [List.length_replicate,coefficient]

def endAdd (x : X) (F G : Word X ⥤ Word X) : Word X ⥤ Word X :=
  addSpecies (F ⋙ forgetLabels) (G ⋙ forgetLabels) ⋙ monochrome x

def endProduct (x : X) (F G : Word X ⥤ Word X) : Word X ⥤ Word X :=
  cauchy (F ⋙ forgetLabels) (G ⋙ forgetLabels) ⋙ monochrome x

theorem end_sum (x : X) (F G : Word X ⥤ Word X) (w : Word X) :
    endCoeff (endAdd x F G) w = endCoeff F w + endCoeff G w := by
  simp only [endAdd,embed_coeff,add_coeff,project_coeff]

theorem end_product (x : X) (F G : Word X ⥤ Word X) (w : Word X) :
    endCoeff (endProduct x F G) w = ∑ k : Fin (w.letters.length+1),
      endCoeff F (leftWord w k) * endCoeff G (rightWord w k) := by
  simp only [endProduct,embed_coeff,cauchy_coeff,project_coeff]

def realize (x : X) (a : List X → ℕ) : Word X ⥤ Word X :=
  (fromAction (fun w => a w.letters * Nat.card (Sym w)) (fun _ => 1)) ⋙ monochrome x

theorem realizes (x : X) (a : List X → ℕ) (w : Word X) :
    endCoeff (realize x a) w = a w.letters := by
  change endCoeff (_ ⋙ monochrome x) _ = _
  rw [embed_coeff]
  change (((a w.letters * Nat.card (Sym w):ℕ):ℚ) / _) = _
  have hn : (Nat.card (Sym w):ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=Sym w)).ne'
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hn]

theorem empty_obstruction {Y : Type*} [IsEmpty Y] [DecidableEq Y] [Fintype Y]
    (F : Word Y ⥤ Word Y) (w : Word Y) : endCoeff F w = 0 := by
  have nil (l : List Y) : l=[] := by cases l with | nil => rfl | cons a _ => exact isEmptyElim a
  simp [endCoeff,nil]

end
end OMA.S_mo_82868
end

section
namespace OMA.S_mo_82868
section
variable {G H E D L : Type*} [Group G] [Group H]
variable (i : H →* G) {a : H →* Equiv.Perm E} {b : H →* Equiv.Perm D} {c : H →* Equiv.Perm L}
def onFrame (e : E → D) (p : Frame i a) : Frame i b := ⟨p.base,e p.value⟩

def onOrbit (e : E → D) (he : ∀ h z, e (a h z)=b h (e z)) : Induced i a → Induced i b :=
  Quotient.map (onFrame i e) (by
    intro p q hr
    obtain ⟨h,eq⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
    apply MulAction.orbitRel_apply.mpr
    refine ⟨h,?_⟩
    rw [← eq]
    exact Frame.ext rfl (he h q.value).symm)

lemma orbit_id (p : Induced i a) : onOrbit i (id : E → E) (fun _ _ => rfl) p=p := by
  induction p using Quotient.inductionOn with | _ p => rfl

lemma orbit_comp (e : E → D) (he : ∀ h z, e (a h z)=b h (e z))
    (f : D → L) (hf : ∀ h z, f (b h z)=c h (f z)) (p : Induced i a) :
    onOrbit i f hf (onOrbit i e he p) =
      onOrbit i (f ∘ e) (fun h z => (congrArg f (he h z)).trans (hf h _)) p := by
  induction p using Quotient.inductionOn with | _ p => rfl

lemma orbit_smul (e : E → D) (he : ∀ h z, e (a h z)=b h (e z)) (g : G) (p : Induced i a) :
    onOrbit i e he (g • p)=g • onOrbit i e he p := by
  induction p using Quotient.inductionOn with | _ p => rfl

def inducedEquiv (e : E ≃ D) (he : ∀ h z, e (a h z)=b h (e z)) : Induced i a ≃ Induced i b where
  toFun := onOrbit i e he
  invFun := onOrbit i e.symm (fun h z => by
    apply e.injective
    simp only [Equiv.apply_symm_apply,he])
  left_inv p := by
    induction p using Quotient.inductionOn with
    | _ p => apply Quotient.sound; apply MulAction.orbitRel_apply.mpr
             exact ⟨1,(one_smul H p).trans (Frame.ext rfl (e.symm_apply_apply _).symm)⟩
  right_inv p := by
    induction p using Quotient.inductionOn with
    | _ p => apply Quotient.sound; apply MulAction.orbitRel_apply.mpr
             exact ⟨1,(one_smul H p).trans (Frame.ext rfl (e.apply_symm_apply _).symm)⟩
end
end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u v
noncomputable section
variable {X : Type u} [DecidableEq X] [Fintype X]

def named {E D : Type v} [Finite E] [Finite D] (e : E ≃ D) : Fin (Nat.card E) ≃ Fin (Nat.card D) :=
  ((nameElements E).symm.trans e).trans (nameElements D)

lemma named_id {E : Type v} [Finite E] : named (Equiv.refl E) = Equiv.refl _ := by
  apply Equiv.ext;intro k
  exact (nameElements E).apply_symm_apply k

lemma named_comp {E D L : Type v} [Finite E] [Finite D] [Finite L] (e : E ≃ D) (f : D ≃ L) :
    named (e.trans f) = (named e).trans (named f) := by
  apply Equiv.ext;intro k
  simp only [named,Equiv.trans_apply,Equiv.symm_apply_apply]

def isoOnFinite {E D : Word X → Type v} [∀ w, Finite (E w)] [∀ w, Finite (D w)]
    {a : ∀ w : Word X, Sym w →* Equiv.Perm (E w)} {b : ∀ w : Word X, Sym w →* Equiv.Perm (D w)}
    (e : ∀ w, E w ≃ D w) (he : ∀ w g z, e w (a w g z) = b w g (e w z)) :
    onFinite E a ⟶ onFinite D b where
  app w := named (e w)
  naturality {w v} f := by
    obtain rfl := eq_of_arrow f
    change (named (a w f.2)).trans (named (e w)) = (named (e w)).trans (named (b w f.2))
    rw [← named_comp,← named_comp]
    apply congrArg named
    exact Equiv.ext (he w f.2)

def sizeEquiv {s t : Size} (f : s ⟶ t) : Fin s.n ≃ Fin t.n := f

lemma size_natural {F F' : Species X} (η : F ⟶ F') (a : Word X) (p : Sym a) (k : Fin (F.obj a).n) :
    (sizeEquiv (η.app a)) (sizeAction F a p k) = sizeAction F' a p ((sizeEquiv (η.app a)) k) :=
  Equiv.congr_fun (η.naturality (loopOf p)) k

def onPair {F G F' G' : Species X} (η : F ⟶ F') (θ : G ⟶ G') (u v : Word X) :
    Decorations F G u v ≃ Decorations F' G' u v := Equiv.prodCongr (η.app u) (θ.app v)

lemma pair_natural {F G F' G' : Species X} (η : F ⟶ F') (θ : G ⟶ G') (u v : Word X)
    (h : Sym u × Sym v) (z : Decorations F G u v) :
    onPair η θ u v (pairAction F G u v h z) = pairAction F' G' u v h (onPair η θ u v z) :=
  Prod.ext (size_natural η _ _ _) (size_natural θ _ _ _)

def onPart {F G F' G' : Species X} (η : F ⟶ F') (θ : G ⟶ G') (w : Word X) (k : Fin (w.letters.length+1)) :
    Part F G w k ≃ Part F' G' w k :=
  inducedEquiv (intoWhole (joined_cut w k)) (onPair η θ _ _) (pair_natural η θ _ _)

def onStructures {F G F' G' : Species X} (η : F ⟶ F') (θ : G ⟶ G') (w : Word X) :
    Structures F G w ≃ Structures F' G' w := Equiv.sigmaCongrRight (onPart η θ w)

def cauchyMap {F G F' G' : Species X} (η : F ⟶ F') (θ : G ⟶ G') : cauchy F G ⟶ cauchy F' G' :=
  isoOnFinite (onStructures η θ) (by
    intro w h z
    rcases z with ⟨k,p⟩
    apply congrArg (Sigma.mk k)
    exact orbit_smul _ _ (pair_natural η θ _ _) h p)

def cauchyBifunctor : (Species X × Species X) ⥤ Species X where
  obj p := cauchy p.1 p.2
  map f := cauchyMap f.1 f.2
  map_id p := by
    apply NatTrans.ext; funext w
    change named (onStructures _ _ w) = Equiv.refl _
    rw [← named_id]
    apply congrArg named;apply Equiv.ext;rintro ⟨k,z⟩
    apply congrArg (Sigma.mk k)
    induction z using Quotient.inductionOn with | _ q => rfl
  map_comp {p q r} f g := by
    apply NatTrans.ext; funext w
    change named (onStructures _ _ w) = (named (onStructures f.1 f.2 w)).trans (named (onStructures g.1 g.2 w))
    rw [← named_comp]
    apply congrArg named;apply Equiv.ext;rintro ⟨k,z⟩
    apply congrArg (Sigma.mk k)
    induction z using Quotient.inductionOn with | _ q => rfl

end
end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u
noncomputable section
variable {X : Type u} [DecidableEq X] [Fintype X]

def addMap {F G F' G' : Species X} (η : F ⟶ F') (θ : G ⟶ G') : addSpecies F G ⟶ addSpecies F' G' :=
  isoOnFinite (fun w => Equiv.sumCongr (sizeEquiv (η.app w)) (sizeEquiv (θ.app w))) (by
    intro w h z
    cases z with
    | inl i => exact congrArg Sum.inl (size_natural η _ h i)
    | inr i => exact congrArg Sum.inr (size_natural θ _ h i))

def plusBifunctor : (Species X × Species X) ⥤ Species X where
  obj p := addSpecies p.1 p.2
  map f := addMap f.1 f.2
  map_id p := by
    apply NatTrans.ext;funext w
    change named (Equiv.sumCongr _ _) = Equiv.refl _
    rw [← named_id]
    apply congrArg named;apply Equiv.ext;intro z;cases z <;> rfl
  map_comp {p q r} f g := by
    apply NatTrans.ext;funext w
    change named (Equiv.sumCongr _ _) = (named (Equiv.sumCongr _ _)).trans (named (Equiv.sumCongr _ _))
    rw [← named_comp]
    apply congrArg named;apply Equiv.ext;intro z;cases z <;> rfl

def onEndofunctors (x : X) (op : (Species X × Species X) ⥤ Species X) :
    (Endofunctors X × Endofunctors X) ⥤ Endofunctors X :=
  let project := (Functor.whiskeringRight (Word X) (Word X) Size).obj forgetLabels
  project.prod project ⋙ op ⋙ (Functor.whiskeringRight (Word X) Size (Word X)).obj (monochrome x)

lemma lifted_sum (x : X) (F G : Endofunctors X) (w : Word X) :
    endCoeff ((onEndofunctors x plusBifunctor).obj (F,G)) w = endCoeff F w + endCoeff G w :=
  end_sum x F G w

lemma lifted_product (x : X) (F G : Endofunctors X) (w : Word X) :
    endCoeff ((onEndofunctors x cauchyBifunctor).obj (F,G)) w = ∑ k : Fin (w.letters.length+1),
      endCoeff F (leftWord w k) * endCoeff G (rightWord w k) :=
  end_product x F G w
end
end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u
variable {X : Type u} [DecidableEq X]

lemma collect_count (d : Family X) (l : List X) (x : X) :
    (l.flatMap (fun y => List.replicate (d.size y) y)).count x = l.count x*d.size x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a=x
    · subst a; simp [List.count_append,ih,List.count_cons,Nat.add_mul,Nat.add_comm]
    · simp [List.count_append,List.count_replicate,List.count_cons,h,Ne.symm h,ih]

theorem onto_family [Fintype X] (d : Family X) : ∃ w : Word X, Nonempty (eraseOrder w ≅ d) := by
  let w : Word X := ⟨(Finset.univ : Finset X).toList.flatMap (fun x => List.replicate (d.size x) x)⟩
  refine ⟨w,?_⟩
  have hc (x : X) : w.letters.count x=d.size x := by
    dsimp [w]
    rw [collect_count,List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp),one_mul]
  exact ⟨asIso (show eraseOrder w ⟶ d from fun x => finCongr (hc x))⟩

theorem recover_univariate (F : Word Unit ⥤ Word Unit) (w : Word Unit) :
    endCoeff F w = ((F.obj w).letters.length : ℚ)/(w.letters.length.factorial:ℚ) := by
  unfold endCoeff
  have h := one_letter_count w
  rw [Nat.card_congr (endEquiv w)] at h
  rw [h]

end OMA.S_mo_82868
end

section
open CategoryTheory
namespace OMA.S_mo_82868
universe u
noncomputable section

lemma ordered_example : ∃ F G : Endofunctors Bool, ∃ w : Word Bool,
    endCoeff ((onEndofunctors false cauchyBifunctor).obj (F,G)) w = 1 ∧
    endCoeff ((onEndofunctors false cauchyBifunctor).obj (G,F)) w = 0 := by
  let a := fun l : List Bool => if l=[false] then 1 else (0:ℕ)
  let b := fun l : List Bool => if l=[true] then 1 else (0:ℕ)
  refine ⟨realize false a,realize false b,⟨[false,true]⟩,?_⟩
  simp only [lifted_product,realizes]
  change (∑ k : Fin 3, (a ([false,true].take k):ℚ) * (b ([false,true].drop k):ℚ)) = 1 ∧
    (∑ k : Fin 3, (b ([false,true].take k):ℚ) * (a ([false,true].drop k):ℚ)) = 0
  norm_num [Fin.sum_univ_succ,a,b]

theorem complete :
    (∀ (X : Type u) [Fintype X] [DecidableEq X],
      (∃ M : MonoidalCategory (Word X), ∀ a b : Word X, M.tensorObj a b = join a b) ∧
      (∀ a b : Word X, Nonempty (a ≅ b) ↔ a.letters=b.letters) ∧
      (∀ a b : Word X, Nonempty (forget.obj a ≅ forget.obj b) ↔ a.letters.Perm b.letters) ∧
      (∀ d : Family X, ∃ w : Word X, Nonempty (forget.obj w ≅ d)) ∧
      (∀ w : Word X, Nat.card (w ⟶ w) = ∏ x : X, (w.letters.count x).factorial) ∧
      (∀ x : X, ∃ J : Size ⥤ Word X, Nonempty J.FullyFaithful ∧
        ∀ n : Size, (J.obj n).letters=List.replicate n.n x) ∧
      (∀ x : X, ∃ plus product : (Endofunctors X × Endofunctors X) ⥤ Endofunctors X,
        (∀ (F G : Endofunctors X) (w : Word X),
          endCoeff (plus.obj (F,G)) w = endCoeff F w + endCoeff G w ∧
          endCoeff (product.obj (F,G)) w = ∑ k : Fin (w.letters.length+1),
            endCoeff F (leftWord w k) * endCoeff G (rightWord w k)) ∧
        ∀ a : List X → ℕ, ∃ F : Endofunctors X, ∀ w : Word X, endCoeff F w = a w.letters)) ∧
    Nonempty (Size ≌ Word Unit) ∧
    (∀ (F : Endofunctors Unit) (w : Word Unit),
      endCoeff F w = ((F.obj w).letters.length:ℚ)/(w.letters.length.factorial:ℚ)) ∧
    (∀ (F : Endofunctors Empty) (w : Word Empty), endCoeff F w = 0) ∧
    (∃ product : (Endofunctors Bool × Endofunctors Bool) ⥤ Endofunctors Bool,
      (∀ (F G : Endofunctors Bool) (w : Word Bool), endCoeff (product.obj (F,G)) w =
        ∑ k : Fin (w.letters.length+1), endCoeff F (leftWord w k) * endCoeff G (rightWord w k)) ∧
      ∃ (F G : Endofunctors Bool) (w : Word Bool),
        endCoeff (product.obj (F,G)) w = 1 ∧ endCoeff (product.obj (G,F)) w = 0) := by
  refine ⟨?_,⟨oneEquivalence⟩,recover_univariate,empty_obstruction,
    ⟨onEndofunctors false cauchyBifunctor,lifted_product false,ordered_example⟩⟩
  intro X _ _
  exact ⟨⟨wordMonoidal,fun _ _ => rfl⟩,iso_iff,erased_iso_iff,onto_family,automorphism_count,
    fun x => ⟨monochrome x,⟨fullyFaithfulMono x⟩,fun _ => rfl⟩,
    fun x => ⟨onEndofunctors x plusBifunctor,onEndofunctors x cauchyBifunctor,
      fun F G w => ⟨lifted_sum x F G w,lifted_product x F G w⟩,fun a => ⟨realize x a,realizes x a⟩⟩⟩

end
end OMA.S_mo_82868
end

theorem OMA.solution : type_of% @OMA.S_mo_82868.main := OMA.S_mo_82868.complete
