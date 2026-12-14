import OMAStatements.S_mo_404256

/-
Crux: for every C : AddCat.{u}, for all Y₁ E₁ X₁ Y₂ E₂ X₂ : C.Obj,
and for all s₁ : ShortExactSeq C Y₁ E₁ X₁ and s₂ : ShortExactSeq C Y₂ E₂ X₂,
there exists a ShortExactSeq C (C.biprodObj Y₁ Y₂) (C.biprodObj E₁ E₂)
  (C.biprodObj X₁ X₂) whose injection is
  C.comp (C.comp (C.fst Y₁ Y₂) s₁.i) (C.inl E₁ E₂) +
  C.comp (C.comp (C.snd Y₁ Y₂) s₂.i) (C.inr E₁ E₂)
and whose projection is
  C.comp (C.comp (C.fst E₁ E₂) s₁.p) (C.inl X₁ X₂) +
  C.comp (C.comp (C.snd E₁ E₂) s₂.p) (C.inr X₁ X₂).
-/

namespace OMA
open S_mo_404256

universe u w
variable {C : AddCat.{u}}

private theorem comp_zero {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (0 : C.Hom Y Z) = 0 := by
  have h := C.comp_add f (0 : C.Hom Y Z) 0
  rw [zero_add] at h
  exact add_left_cancel (show C.comp f 0 + 0 = C.comp f 0 + C.comp f 0 by
    rw [add_zero, ← h]) |>.symm

private theorem zero_comp {X Y Z : C.Obj} (f : C.Hom Y Z) :
    C.comp (0 : C.Hom X Y) f = 0 := by
  have h := C.add_comp (0 : C.Hom X Y) 0 f
  rw [zero_add] at h
  exact add_left_cancel (show C.comp 0 f + 0 = C.comp 0 f + C.comp 0 f by
    rw [add_zero, ← h]) |>.symm

private def pair {A B Z : C.Obj} (f : C.Hom Z A) (g : C.Hom Z B) :
    C.Hom Z (C.biprodObj A B) :=
  C.comp f (C.inl A B) + C.comp g (C.inr A B)

private def copair {A B Z : C.Obj} (f : C.Hom A Z) (g : C.Hom B Z) :
    C.Hom (C.biprodObj A B) Z :=
  C.comp (C.fst A B) f + C.comp (C.snd A B) g

private theorem pair_fst {A B Z : C.Obj} (f : C.Hom Z A) (g : C.Hom Z B) :
    C.comp (pair f g) (C.fst A B) = f := by
  simp only [pair, C.add_comp, C.comp_assoc, C.fst_inl, C.fst_inr, C.comp_id,
    comp_zero, add_zero]

private theorem pair_snd {A B Z : C.Obj} (f : C.Hom Z A) (g : C.Hom Z B) :
    C.comp (pair f g) (C.snd A B) = g := by
  simp only [pair, C.add_comp, C.comp_assoc, C.snd_inl, C.snd_inr, C.comp_id,
    comp_zero, zero_add]

private theorem inl_copair {A B Z : C.Obj} (f : C.Hom A Z) (g : C.Hom B Z) :
    C.comp (C.inl A B) (copair f g) = f := by
  simp only [copair, C.comp_add, ← C.comp_assoc, C.fst_inl, C.snd_inl, C.id_comp,
    zero_comp, add_zero]

private theorem inr_copair {A B Z : C.Obj} (f : C.Hom A Z) (g : C.Hom B Z) :
    C.comp (C.inr A B) (copair f g) = g := by
  simp only [copair, C.comp_add, ← C.comp_assoc, C.fst_inr, C.snd_inr, C.id_comp,
    zero_comp, zero_add]

private theorem pair_eta {A B Z : C.Obj} (f : C.Hom Z (C.biprodObj A B)) :
    pair (C.comp f (C.fst A B)) (C.comp f (C.snd A B)) = f := by
  simp only [pair, C.comp_assoc, ← C.comp_add, C.biprod_total, C.comp_id]

private theorem copair_eta {A B Z : C.Obj} (f : C.Hom (C.biprodObj A B) Z) :
    copair (C.comp (C.inl A B) f) (C.comp (C.inr A B) f) = f := by
  simp only [copair, ← C.comp_assoc, ← C.add_comp, C.biprod_total, C.id_comp]

private theorem pair_ext {A B Z : C.Obj} {f g : C.Hom Z (C.biprodObj A B)}
    (h₁ : C.comp f (C.fst A B) = C.comp g (C.fst A B))
    (h₂ : C.comp f (C.snd A B) = C.comp g (C.snd A B)) : f = g := by
  rw [← pair_eta f, h₁, h₂, pair_eta]

private theorem copair_ext {A B Z : C.Obj} {f g : C.Hom (C.biprodObj A B) Z}
    (h₁ : C.comp (C.inl A B) f = C.comp (C.inl A B) g)
    (h₂ : C.comp (C.inr A B) f = C.comp (C.inr A B) g) : f = g := by
  rw [← copair_eta f, h₁, h₂, copair_eta]

private def block {A B X Y : C.Obj} (f : C.Hom A X) (g : C.Hom B Y) :
    C.Hom (C.biprodObj A B) (C.biprodObj X Y) :=
  pair (C.comp (C.fst A B) f) (C.comp (C.snd A B) g)

private theorem block_fst {A B X Y : C.Obj} (f : C.Hom A X) (g : C.Hom B Y) :
    C.comp (block f g) (C.fst X Y) = C.comp (C.fst A B) f :=
  pair_fst _ _

private theorem block_snd {A B X Y : C.Obj} (f : C.Hom A X) (g : C.Hom B Y) :
    C.comp (block f g) (C.snd X Y) = C.comp (C.snd A B) g :=
  pair_snd _ _

private theorem inl_block {A B X Y : C.Obj} (f : C.Hom A X) (g : C.Hom B Y) :
    C.comp (C.inl A B) (block f g) = C.comp f (C.inl X Y) := by
  unfold block pair
  simp only [C.comp_add, ← C.comp_assoc, C.fst_inl, C.snd_inl, C.id_comp, zero_comp,
    add_zero]

private theorem inr_block {A B X Y : C.Obj} (f : C.Hom A X) (g : C.Hom B Y) :
    C.comp (C.inr A B) (block f g) = C.comp g (C.inr X Y) := by
  unfold block pair
  simp only [C.comp_add, ← C.comp_assoc, C.fst_inr, C.snd_inr, C.id_comp, zero_comp,
    zero_add]

private theorem block_id (A B : C.Obj) :
    block (C.id A) (C.id B) = C.id (C.biprodObj A B) := by
  simp only [block, C.comp_id, pair, C.biprod_total]

private theorem block_comp {A B X Y U V : C.Obj}
    (f : C.Hom A X) (g : C.Hom B Y) (h : C.Hom X U) (k : C.Hom Y V) :
    C.comp (block f g) (block h k) = block (C.comp f h) (C.comp g k) := by
  apply pair_ext
  · rw [C.comp_assoc, block_fst, ← C.comp_assoc, block_fst, C.comp_assoc, block_fst]
  · rw [C.comp_assoc, block_snd, ← C.comp_assoc, block_snd, C.comp_assoc, block_snd]

private theorem block_zero {A B X Y : C.Obj} :
    block (0 : C.Hom A X) (0 : C.Hom B Y) = 0 := by
  simp only [block, comp_zero, pair, zero_comp, add_zero]

private theorem block_add {A B X Y : C.Obj}
    (f f' : C.Hom A X) (g g' : C.Hom B Y) :
    block (f + f') (g + g') = block f g + block f' g' := by
  apply pair_ext
  · simp only [block_fst, C.add_comp, C.comp_add]
  · simp only [block_snd, C.add_comp, C.comp_add]

private def sumSeq {Y₁ E₁ X₁ Y₂ E₂ X₂ : C.Obj}
    (s₁ : ShortExactSeq C Y₁ E₁ X₁) (s₂ : ShortExactSeq C Y₂ E₂ X₂) :
    ShortExactSeq C (C.biprodObj Y₁ Y₂) (C.biprodObj E₁ E₂) (C.biprodObj X₁ X₂) where
  i := block s₁.i s₂.i
  p := block s₁.p s₂.p
  exact := by rw [block_comp, s₁.exact, s₂.exact, block_zero]
  mono_i := by
    intro Z f hf
    have h₁ : C.comp (C.comp f (C.fst E₁ E₂)) s₁.p = 0 := by
      rw [C.comp_assoc, ← block_fst s₁.p s₂.p, ← C.comp_assoc, hf, zero_comp]
    have h₂ : C.comp (C.comp f (C.snd E₁ E₂)) s₂.p = 0 := by
      rw [C.comp_assoc, ← block_snd s₁.p s₂.p, ← C.comp_assoc, hf, zero_comp]
    obtain ⟨g₁, hg₁, hu₁⟩ := s₁.mono_i _ h₁
    obtain ⟨g₂, hg₂, hu₂⟩ := s₂.mono_i _ h₂
    refine ⟨pair g₁ g₂, ?_, ?_⟩
    · apply pair_ext
      · rw [C.comp_assoc, block_fst, ← C.comp_assoc, pair_fst, hg₁]
      · rw [C.comp_assoc, block_snd, ← C.comp_assoc, pair_snd, hg₂]
    · intro g hg
      apply pair_ext
      · rw [pair_fst]
        apply hu₁
        rw [C.comp_assoc, ← block_fst s₁.i s₂.i, ← C.comp_assoc, hg]
      · rw [pair_snd]
        apply hu₂
        rw [C.comp_assoc, ← block_snd s₁.i s₂.i, ← C.comp_assoc, hg]
  epi_p := by
    intro Z f hf
    have h₁ : C.comp s₁.i (C.comp (C.inl E₁ E₂) f) = 0 := by
      rw [← C.comp_assoc, ← inl_block s₁.i s₂.i, C.comp_assoc, hf, comp_zero]
    have h₂ : C.comp s₂.i (C.comp (C.inr E₁ E₂) f) = 0 := by
      rw [← C.comp_assoc, ← inr_block s₁.i s₂.i, C.comp_assoc, hf, comp_zero]
    obtain ⟨g₁, hg₁, hu₁⟩ := s₁.epi_p _ h₁
    obtain ⟨g₂, hg₂, hu₂⟩ := s₂.epi_p _ h₂
    refine ⟨copair g₁ g₂, ?_, ?_⟩
    · apply copair_ext
      · rw [← C.comp_assoc, inl_block, C.comp_assoc, inl_copair, hg₁]
      · rw [← C.comp_assoc, inr_block, C.comp_assoc, inr_copair, hg₂]
    · intro g hg
      apply copair_ext
      · rw [inl_copair]
        apply hu₁
        rw [← C.comp_assoc, ← inl_block s₁.p s₂.p, C.comp_assoc, hg]
      · rw [inr_copair]
        apply hu₂
        rw [← C.comp_assoc, ← inr_block s₁.p s₂.p, C.comp_assoc, hg]

private def isoRefl (X : C.Obj) : CatIso C X X :=
  ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

private def isoSymm {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

private def isoTrans {X Y Z : C.Obj} (e : CatIso C X Y) (d : CatIso C Y Z) :
    CatIso C X Z where
  hom := C.comp e.hom d.hom
  inv := C.comp d.inv e.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc d.hom, d.hom_inv, C.id_comp, e.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e.inv, e.inv_hom, C.id_comp, d.inv_hom]

private def isoBlock {A B X Y : C.Obj} (e : CatIso C A X) (d : CatIso C B Y) :
    CatIso C (C.biprodObj A B) (C.biprodObj X Y) where
  hom := block e.hom d.hom
  inv := block e.inv d.inv
  hom_inv := by rw [block_comp, e.hom_inv, d.hom_inv, block_id]
  inv_hom := by rw [block_comp, e.inv_hom, d.inv_hom, block_id]

private def zeroIso {X : C.Obj} (h : C.id X = 0) : CatIso C X C.zeroObj where
  hom := 0
  inv := 0
  hom_inv := (comp_zero _).trans h.symm
  inv_hom := (C.zero_from _ _).trans (C.zero_from _ _).symm

private theorem zero_id_of_iso {X : C.Obj} (e : CatIso C X C.zeroObj) : C.id X = 0 := by
  rw [← e.hom_inv, C.zero_from X e.inv, comp_zero]

private theorem zero_ids_of_biprod {X Y : C.Obj} (h : C.id (C.biprodObj X Y) = 0) :
    C.id X = 0 ∧ C.id Y = 0 := by
  constructor
  · rw [← C.fst_inl X Y, ← C.comp_id (C.inl X Y), h, comp_zero, zero_comp]
  · rw [← C.snd_inr X Y, ← C.comp_id (C.inr X Y), h, comp_zero, zero_comp]

private def swapIso (X Y : C.Obj) : CatIso C (C.biprodObj X Y) (C.biprodObj Y X) where
  hom := pair (C.snd X Y) (C.fst X Y)
  inv := pair (C.snd Y X) (C.fst Y X)
  hom_inv := by
    apply pair_ext
    · simp only [C.comp_assoc, pair_fst, pair_snd, C.id_comp]
    · simp only [C.comp_assoc, pair_fst, pair_snd, C.id_comp]
  inv_hom := by
    apply pair_ext
    · simp only [C.comp_assoc, pair_fst, pair_snd, C.id_comp]
    · simp only [C.comp_assoc, pair_fst, pair_snd, C.id_comp]

private def leftZeroIso (X : C.Obj) : CatIso C (C.biprodObj C.zeroObj X) X where
  hom := C.snd C.zeroObj X
  inv := C.inr C.zeroObj X
  hom_inv := by
    have h := C.biprod_total C.zeroObj X
    rw [C.zero_to _ (C.fst C.zeroObj X), zero_comp, zero_add] at h
    exact h
  inv_hom := C.snd_inr C.zeroObj X

private def rightZeroIso (X : C.Obj) : CatIso C (C.biprodObj X C.zeroObj) X :=
  isoTrans (swapIso X C.zeroObj) (leftZeroIso X)

private def assocIso (X Y Z : C.Obj) :
    CatIso C (C.biprodObj (C.biprodObj X Y) Z) (C.biprodObj X (C.biprodObj Y Z)) where
  hom := pair
    (C.comp (C.fst (C.biprodObj X Y) Z) (C.fst X Y))
    (pair (C.comp (C.fst (C.biprodObj X Y) Z) (C.snd X Y)) (C.snd (C.biprodObj X Y) Z))
  inv := pair
    (pair (C.fst X (C.biprodObj Y Z)) (C.comp (C.snd X (C.biprodObj Y Z)) (C.fst Y Z)))
    (C.comp (C.snd X (C.biprodObj Y Z)) (C.snd Y Z))
  hom_inv := by
    apply pair_ext
    · rw [C.comp_assoc, pair_fst, C.id_comp]
      apply pair_ext
      · rw [C.comp_assoc, pair_fst, pair_fst]
      · rw [C.comp_assoc, pair_snd, ← C.comp_assoc, pair_snd, pair_fst]
    · rw [C.comp_assoc, pair_snd, ← C.comp_assoc, pair_snd, pair_snd, C.id_comp]
  inv_hom := by
    apply pair_ext
    · rw [C.comp_assoc, pair_fst, ← C.comp_assoc, pair_fst, pair_fst, C.id_comp]
    · rw [C.comp_assoc, pair_snd, C.id_comp]
      apply pair_ext
      · rw [C.comp_assoc, pair_fst, ← C.comp_assoc, pair_fst, pair_snd]
      · rw [C.comp_assoc, pair_snd, pair_snd]

private theorem endo_map_zero (F : AddEndo C) (X Y : C.Obj) :
    F.map (0 : C.Hom X Y) = 0 := by
  have h := F.map_add (0 : C.Hom X Y) 0
  rw [zero_add] at h
  exact add_left_cancel (show F.map (0 : C.Hom X Y) + 0 = F.map 0 + F.map 0 by
    rw [add_zero, ← h]) |>.symm

private def endoIso (F : AddEndo C) {X Y : C.Obj} (e : CatIso C X Y) :
    CatIso C (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

private def endoZeroIso (F : AddEndo C) : CatIso C (F.obj C.zeroObj) C.zeroObj :=
  zeroIso (by rw [← F.map_id, C.zero_from _ (C.id C.zeroObj), endo_map_zero])

private def endoBiprodIso (F : AddEndo C) (X Y : C.Obj) :
    CatIso C (F.obj (C.biprodObj X Y)) (C.biprodObj (F.obj X) (F.obj Y)) where
  hom := pair (F.map (C.fst X Y)) (F.map (C.snd X Y))
  inv := copair (F.map (C.inl X Y)) (F.map (C.inr X Y))
  hom_inv := by
    simp only [pair, C.add_comp, C.comp_assoc, inl_copair, inr_copair, ← F.map_comp,
      ← F.map_add, C.biprod_total, F.map_id]
  inv_hom := by
    apply pair_ext
    · rw [C.comp_assoc, pair_fst, C.id_comp]
      apply copair_ext
      · rw [← C.comp_assoc, inl_copair, ← F.map_comp, C.fst_inl, F.map_id, C.fst_inl]
      · rw [← C.comp_assoc, inr_copair, ← F.map_comp, C.fst_inr, endo_map_zero, C.fst_inr]
    · rw [C.comp_assoc, pair_snd, C.id_comp]
      apply copair_ext
      · rw [← C.comp_assoc, inl_copair, ← F.map_comp, C.snd_inl, endo_map_zero, C.snd_inl]
      · rw [← C.comp_assoc, inr_copair, ← F.map_comp, C.snd_inr, F.map_id, C.snd_inr]

private def zeroEndo (C : AddCat.{u}) : AddEndo C where
  obj _ := C.zeroObj
  map _ := 0
  map_id _ := (C.zero_from _ _).symm
  map_comp _ _ := (comp_zero _).symm
  map_add _ _ := (zero_add _).symm

private theorem zeroEndo_exact (C : AddCat.{u}) : (zeroEndo C).IsExact := by
  intro Y E X s
  refine ⟨{ i := 0, p := 0, exact := comp_zero _, mono_i := ?_, epi_p := ?_ }, rfl, rfl⟩
  · intro Z f _
    exact ⟨0, (comp_zero _).trans (C.zero_to _ f).symm, fun g _ => C.zero_to _ g⟩
  · intro Z f _
    exact ⟨0, (zero_comp _).trans (C.zero_from _ f).symm, fun g _ => C.zero_from _ g⟩

private def idEndo (C : AddCat.{u}) : AddEndo C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

private theorem idEndo_exact (C : AddCat.{u}) : (idEndo C).IsExact :=
  fun s => ⟨s, rfl, rfl⟩

private def sumEndo (F G : AddEndo C) : AddEndo C where
  obj X := C.biprodObj (F.obj X) (G.obj X)
  map f := block (F.map f) (G.map f)
  map_id X := by rw [F.map_id, G.map_id, block_id]
  map_comp f g := by rw [F.map_comp, G.map_comp, block_comp]
  map_add f g := by rw [F.map_add, G.map_add, block_add]

private theorem sumEndo_exact {F G : AddEndo C} (hF : F.IsExact) (hG : G.IsExact) :
    (sumEndo F G).IsExact := by
  intro Y E X s
  obtain ⟨sF, hiF, hpF⟩ := hF s
  obtain ⟨sG, hiG, hpG⟩ := hG s
  refine ⟨sumSeq sF sG, ?_, ?_⟩
  · change block sF.i sG.i = block (F.map s.i) (G.map s.i)
    rw [hiF, hiG]
  · change block sF.p sG.p = block (F.map s.p) (G.map s.p)
    rw [hpF, hpG]

private def repeatEndo (C : AddCat.{u}) : Nat → AddEndo C
  | 0 => zeroEndo C
  | n + 1 => sumEndo (repeatEndo C n) (idEndo C)

private theorem repeatEndo_exact (C : AddCat.{u}) (n : Nat) : (repeatEndo C n).IsExact := by
  induction n with
  | zero => exact zeroEndo_exact C
  | succ n ih => exact sumEndo_exact ih (idEndo_exact C)

private def repeatAddIso (C : AddCat.{u}) (r s : Nat) (X : C.Obj) :
    CatIso C ((repeatEndo C (r + s)).obj X)
      (C.biprodObj ((repeatEndo C r).obj X) ((repeatEndo C s).obj X)) := by
  induction s with
  | zero => exact isoSymm (rightZeroIso _)
  | succ s ih =>
    exact isoTrans (isoBlock ih (isoRefl X))
      (assocIso ((repeatEndo C r).obj X) ((repeatEndo C s).obj X) X)

private def repeatMulIso (C : AddCat.{u}) (r s : Nat) (X : C.Obj) :
    CatIso C ((repeatEndo C (r * s)).obj X) ((repeatEndo C r).obj ((repeatEndo C s).obj X)) := by
  induction s with
  | zero =>
    rw [Nat.mul_zero]
    exact isoSymm (endoZeroIso (repeatEndo C r))
  | succ s ih =>
    rw [Nat.mul_succ]
    exact isoTrans (repeatAddIso C (r * s) r X)
      (isoTrans (isoBlock ih (isoRefl _))
        (isoSymm (endoBiprodIso (repeatEndo C r) ((repeatEndo C s).obj X) X)))

private def natAction (C : AddCat.{u}) : SemiringCatAction Nat C where
  act := repeatEndo C
  act_exact := repeatEndo_exact C
  act_biprod n X Y := ⟨endoBiprodIso (repeatEndo C n) X Y⟩
  add_act r s X := ⟨repeatAddIso C r s X⟩
  mul_act r s X := ⟨repeatMulIso C r s X⟩
  one_act X := ⟨leftZeroIso X⟩
  zero_act _ := ⟨isoRefl C.zeroObj⟩

private theorem zero_of_one_add_zero {S : Type w} [Semiring S]
    (a : SemiringCatAction S C) (s : S) (h : 1 + s = 0) (X : C.Obj) :
    C.id X = 0 := by
  obtain ⟨e⟩ := a.add_act 1 s X
  rw [h] at e
  obtain ⟨d⟩ := a.zero_act X
  obtain ⟨one⟩ := a.one_act X
  let z := isoTrans (isoSymm e) d
  have hz := (zero_ids_of_biprod (zero_id_of_iso z)).1
  exact zero_id_of_iso (isoTrans (isoSymm one) (zeroIso hz))

private theorem finFree_nontrivial (R : Type u) [Ring R] [Nontrivial R] :
    IsNontrivialCat (finFreeCat R) := by
  refine ⟨⟨1⟩, fun h => ?_⟩
  have hentry := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)
  change (if (0 : Fin 1) = 0 then (1 : R) else 0) = 0 at hentry
  rw [if_pos (show (0 : Fin 1) = 0 from rfl)] at hentry
  obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial R).exists_pair_ne
  apply hab
  calc
    a = a * 1 := (mul_one a).symm
    _ = 0 := by rw [hentry, mul_zero]
    _ = b := by rw [← mul_one b, hentry, mul_zero]

private def isoSetoid (C : AddCat.{u}) : Setoid C.Obj where
  r := IsoRel C
  iseqv := ⟨fun X => ⟨isoRefl X⟩, fun ⟨e⟩ => ⟨isoSymm e⟩,
    fun ⟨e⟩ ⟨d⟩ => ⟨isoTrans e d⟩⟩

private def classOf (X : C.Obj) : IsoClass C :=
  Quot.mk (IsoRel C) X

private theorem class_eq {X Y : C.Obj} (e : CatIso C X Y) : classOf X = classOf Y :=
  Quot.sound ⟨e⟩

private def classAdd (C : AddCat.{u}) : IsoClass C → IsoClass C → IsoClass C :=
  Quot.lift
    (fun X => Quot.lift (fun Y => classOf (C.biprodObj X Y))
      (fun _ _ ⟨e⟩ => class_eq (isoBlock (isoRefl X) e)))
    (fun _ _ ⟨e⟩ => funext fun y =>
      Quot.inductionOn y fun Y => class_eq (isoBlock e (isoRefl Y)))

private def classMap (F : AddEndo C) : IsoClass C → IsoClass C :=
  Quot.lift (fun X => classOf (F.obj X)) (fun _ _ ⟨e⟩ => class_eq (endoIso F e))

private def classSemimodule {S : Type w} [Semiring S] (a : SemiringCatAction S C) :
    SemimoduleData S (IsoClass C) where
  zero := classOf C.zeroObj
  add := classAdd C
  smul r := classMap (a.act r)
  add_assoc := by
    intro x y z
    refine Quot.inductionOn x fun X => Quot.inductionOn y fun Y => Quot.inductionOn z fun Z => ?_
    exact class_eq (assocIso X Y Z)
  zero_add x := Quot.inductionOn x fun X => class_eq (leftZeroIso X)
  add_zero x := Quot.inductionOn x fun X => class_eq (rightZeroIso X)
  add_comm := by
    intro x y
    refine Quot.inductionOn x fun X => Quot.inductionOn y fun Y => ?_
    exact class_eq (swapIso X Y)
  smul_add := by
    intro r x y
    refine Quot.inductionOn x fun X => Quot.inductionOn y fun Y => ?_
    obtain ⟨e⟩ := a.act_biprod r X Y
    exact class_eq e
  add_smul := by
    intro r s x
    refine Quot.inductionOn x fun X => ?_
    obtain ⟨e⟩ := a.add_act r s X
    exact class_eq e
  mul_smul := by
    intro r s x
    refine Quot.inductionOn x fun X => ?_
    obtain ⟨e⟩ := a.mul_act r s X
    exact class_eq e
  one_smul := by
    intro x
    refine Quot.inductionOn x fun X => ?_
    obtain ⟨e⟩ := a.one_act X
    exact class_eq e
  zero_smul := by
    intro x
    refine Quot.inductionOn x fun X => ?_
    obtain ⟨e⟩ := a.zero_act X
    exact class_eq e
  zero_sum_free := by
    intro x y
    refine Quot.inductionOn x fun X => Quot.inductionOn y fun Y => ?_
    intro h
    have h' : Quotient.mk (isoSetoid C) (C.biprodObj X Y) =
        Quotient.mk (isoSetoid C) C.zeroObj := h
    have hr : IsoRel C (C.biprodObj X Y) C.zeroObj := Quotient.exact h'
    obtain ⟨e⟩ := hr
    obtain ⟨hx, hy⟩ := zero_ids_of_biprod (zero_id_of_iso e)
    exact ⟨class_eq (zeroIso hx), class_eq (zeroIso hy)⟩

end OMA

open OMA OMA.S_mo_404256 in
theorem OMA.solution : type_of% @OMA.S_mo_404256.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C a X
    have h := zero_of_one_add_zero a (-1) (add_neg_cancel (1 : R)) X
    exact ⟨h, ⟨zeroIso h⟩⟩
  · intro R _ R' _ _ a
    obtain ⟨X, hX⟩ := finFree_nontrivial R'
    exact hX (zero_of_one_add_zero a (-1) (add_neg_cancel (1 : R)) X)
  · intro S _ C hC a s h
    obtain ⟨X, hX⟩ := hC
    exact hX (zero_of_one_add_zero a s h X)
  · intro C
    exact ⟨natAction C⟩
  · intro R' _ _
    exact ⟨finFree_nontrivial R', ⟨natAction (finFreeCat R')⟩⟩
  · intro S _ C a
    exact ⟨classSemimodule a, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
