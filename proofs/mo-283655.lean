import OMAStatements.S_mo_283655
import Mathlib.GroupTheory.PushoutI

open OMA.S_mo_283655

namespace OMA.P_mo_283655

/-! ### Part 1: Amalgamated free product via Mathlib PushoutI -/

def amalgFamily (A B : Type) : Bool → Type
  | false => A
  | true => B

instance amalgFamilyGroup (A B : Type) [Group A] [Group B] (b : Bool) :
    Group (amalgFamily A B b) :=
  match b with
  | false => inferInstanceAs (Group A)
  | true => inferInstanceAs (Group B)

def amalgMap {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : ∀ b : Bool, C →* amalgFamily A B b
  | false => fA
  | true => fB

def amalgInl {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : A →* AmalgProd A B C fA fB where
  toFun a := PresentedGroup.of (.inl a)
  map_one' := by
    have hmul :
        PresentedGroup.of (rels := amalgRels A B C fA fB) (.inl (1 : A)) *
          PresentedGroup.of (.inl (1 : A)) =
        PresentedGroup.of (.inl (1 * 1 : A)) := by
      apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
      refine Or.inl ⟨1, 1, ?_⟩
      simp [mul_assoc]
    rw [one_mul] at hmul
    exact mul_left_cancel (hmul.trans (mul_one _).symm)
  map_mul' a₁ a₂ := by
    symm
    apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
    refine Or.inl ⟨a₁, a₂, ?_⟩
    simp [mul_assoc]

def amalgInr {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : B →* AmalgProd A B C fA fB where
  toFun b := PresentedGroup.of (.inr b)
  map_one' := by
    have hmul :
        PresentedGroup.of (rels := amalgRels A B C fA fB) (.inr (1 : B)) *
          PresentedGroup.of (.inr (1 : B)) =
        PresentedGroup.of (.inr (1 * 1 : B)) := by
      apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
      refine Or.inr (Or.inl ⟨1, 1, ?_⟩)
      simp [mul_assoc]
    rw [one_mul] at hmul
    exact mul_left_cancel (hmul.trans (mul_one _).symm)
  map_mul' b₁ b₂ := by
    symm
    apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
    refine Or.inr (Or.inl ⟨b₁, b₂, ?_⟩)
    simp [mul_assoc]

lemma amalgInl_comp_eq_amalgInr_comp {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) :
    (amalgInl fA fB).comp fA = (amalgInr fA fB).comp fB := by
  ext c
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  exact Or.inr (Or.inr ⟨c, rfl⟩)

def amalgLift {A B C K : Type} [Group A] [Group B] [Group C] [Group K]
    {fA : C →* A} {fB : C →* B}
    (gA : A →* K) (gB : B →* K) (h : gA.comp fA = gB.comp fB) :
    AmalgProd A B C fA fB →* K :=
  PresentedGroup.toGroup (f := Sum.elim gA gB) <| by
    intro r hr
    rcases hr with ⟨a₁, a₂, rfl⟩ | ⟨b₁, b₂, rfl⟩ | ⟨c, rfl⟩
    · simp [map_mul]
    · simp [map_mul]
    · have hc := DFunLike.congr_fun h c
      simp only [MonoidHom.coe_comp, Function.comp_apply] at hc
      simp [hc]

@[simp]
lemma amalgLift_inl {A B C K : Type} [Group A] [Group B] [Group C] [Group K]
    {fA : C →* A} {fB : C →* B}
    (gA : A →* K) (gB : B →* K) (h : gA.comp fA = gB.comp fB) (a : A) :
    amalgLift gA gB h (PresentedGroup.of (.inl a)) = gA a :=
  PresentedGroup.toGroup.of _

@[simp]
lemma amalgLift_inr {A B C K : Type} [Group A] [Group B] [Group C] [Group K]
    {fA : C →* A} {fB : C →* B}
    (gA : A →* K) (gB : B →* K) (h : gA.comp fA = gB.comp fB) (b : B) :
    amalgLift gA gB h (PresentedGroup.of (.inr b)) = gB b :=
  PresentedGroup.toGroup.of _

lemma amalg_hom_ext {A B C K : Type} [Group A] [Group B] [Group C] [Group K]
    {fA : C →* A} {fB : C →* B}
    {φ ψ : AmalgProd A B C fA fB →* K}
    (hl : ∀ a : A, φ (PresentedGroup.of (.inl a)) = ψ (PresentedGroup.of (.inl a)))
    (hr : ∀ b : B, φ (PresentedGroup.of (.inr b)) = ψ (PresentedGroup.of (.inr b))) :
    φ = ψ := by
  apply PresentedGroup.ext
  rintro (a | b)
  · exact hl a
  · exact hr b

def amalgToPushoutA {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : A →* Monoid.PushoutI (amalgMap fA fB) :=
  Monoid.PushoutI.of (φ := amalgMap fA fB) false

def amalgToPushoutB {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : B →* Monoid.PushoutI (amalgMap fA fB) :=
  Monoid.PushoutI.of (φ := amalgMap fA fB) true

noncomputable def amalgEquivPushout {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) :
    AmalgProd A B C fA fB ≃* Monoid.PushoutI (amalgMap fA fB) :=
  MonoidHom.toMulEquiv
    (amalgLift
      (amalgToPushoutA fA fB)
      (amalgToPushoutB fA fB)
      (by
        ext c
        dsimp only [MonoidHom.coe_comp, Function.comp_apply, amalgToPushoutA, amalgToPushoutB]
        change Monoid.PushoutI.of (φ := amalgMap fA fB) false (amalgMap fA fB false c) =
          Monoid.PushoutI.of (φ := amalgMap fA fB) true (amalgMap fA fB true c)
        rw [Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]))
    (Monoid.PushoutI.lift
      (fun b => match b with | false => amalgInl fA fB | true => amalgInr fA fB)
      ((amalgInl fA fB).comp fA)
      (fun b => match b with
        | false => rfl
        | true => (amalgInl_comp_eq_amalgInr_comp fA fB).symm))
    (amalg_hom_ext (fun _ => by simp; rfl) (fun _ => by simp; rfl))
    (Monoid.PushoutI.hom_ext_nonempty fun b => by
      cases b
      · ext a
        dsimp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply]
        rw [Monoid.PushoutI.lift_of]
        exact amalgLift_inl _ _ _ a
      · ext x
        dsimp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply]
        rw [Monoid.PushoutI.lift_of]
        exact amalgLift_inr _ _ _ x)

@[simp]
lemma amalgEquivPushout_inl {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) (a : A) :
    amalgEquivPushout fA fB (PresentedGroup.of (.inl a)) =
      Monoid.PushoutI.of (φ := amalgMap fA fB) false a := by
  dsimp only [amalgEquivPushout]
  rw [MonoidHom.toMulEquiv_apply, amalgLift_inl]
  rfl

@[simp]
lemma amalgEquivPushout_inr {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) (b : B) :
    amalgEquivPushout fA fB (PresentedGroup.of (.inr b)) =
      Monoid.PushoutI.of (φ := amalgMap fA fB) true b := by
  dsimp only [amalgEquivPushout]
  rw [MonoidHom.toMulEquiv_apply, amalgLift_inr]
  rfl

def toSigma {A B : Type} : A ⊕ B → Σ b : Bool, amalgFamily A B b
  | .inl a => ⟨false, a⟩
  | .inr b => ⟨true, b⟩

def ofSigma {A B : Type} : (Σ b : Bool, amalgFamily A B b) → A ⊕ B
  | ⟨false, a⟩ => .inl a
  | ⟨true, b⟩ => .inr b

@[simp]
lemma ofSigma_toSigma {A B : Type} (x : A ⊕ B) : ofSigma (toSigma x) = x := by
  cases x <;> rfl

@[simp]
lemma toSigma_ofSigma {A B : Type} (x : Σ b : Bool, amalgFamily A B b) :
    toSigma (ofSigma x) = x := by
  rcases x with ⟨false | true, x⟩ <;> rfl

lemma alternating_toSigma_props {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) :
    ∀ w : List (A ⊕ B), IsAlternating fA fB w →
      (w.map toSigma).IsChain (fun l l' => l.1 ≠ l'.1) ∧
      (∀ l ∈ w.map toSigma, l.2 ∉ (amalgMap fA fB l.1).range)
  | [], _ => ⟨List.isChain_nil, by simp⟩
  | [.inl a], ha => by
    refine ⟨List.isChain_singleton _, ?_⟩
    intro l hl
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
    subst hl
    rintro ⟨c, hc⟩
    exact ha c hc
  | [.inr b], hb => by
    refine ⟨List.isChain_singleton _, ?_⟩
    intro l hl
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
    subst hl
    rintro ⟨c, hc⟩
    exact hb c hc
  | .inl a :: .inr b :: rest, h => by
    obtain ⟨ha, hrest⟩ := h
    obtain ⟨hc, hr⟩ := alternating_toSigma_props fA fB (.inr b :: rest) hrest
    refine ⟨List.isChain_cons_cons.mpr ⟨by simp [toSigma], hc⟩, ?_⟩
    intro l hl
    simp only [List.map_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · rintro ⟨c, hc'⟩
      exact ha c hc'
    · exact hr l (by simp only [List.map_cons, List.mem_cons]; exact hl)
  | .inr b :: .inl a :: rest, h => by
    obtain ⟨hb, hrest⟩ := h
    obtain ⟨hc, hr⟩ := alternating_toSigma_props fA fB (.inl a :: rest) hrest
    refine ⟨List.isChain_cons_cons.mpr ⟨by simp [toSigma], hc⟩, ?_⟩
    intro l hl
    simp only [List.map_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · rintro ⟨c, hc'⟩
      exact hb c hc'
    · exact hr l (by simp only [List.map_cons, List.mem_cons]; exact hl)
  | .inl _ :: .inl _ :: _, h => False.elim h
  | .inr _ :: .inr _ :: _, h => False.elim h

lemma sigma_chain_to_isAlternating {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) :
    ∀ L : List (Σ b : Bool, amalgFamily A B b),
      L.IsChain (fun l l' => l.1 ≠ l'.1) →
      (∀ l ∈ L, l.2 ∉ (amalgMap fA fB l.1).range) →
      IsAlternating fA fB (L.map ofSigma)
  | [], _, _ => trivial
  | [⟨false, a⟩], _, hr => fun c hc => hr ⟨false, a⟩ List.mem_cons_self ⟨c, hc⟩
  | [⟨true, b⟩], _, hr => fun c hc => hr ⟨true, b⟩ List.mem_cons_self ⟨c, hc⟩
  | ⟨false, _⟩ :: ⟨false, _⟩ :: _, hc, _ => by
    exfalso
    exact (List.isChain_cons_cons.mp hc).1 rfl
  | ⟨true, _⟩ :: ⟨true, _⟩ :: _, hc, _ => by
    exfalso
    exact (List.isChain_cons_cons.mp hc).1 rfl
  | ⟨false, a⟩ :: ⟨true, b⟩ :: rest, hc, hr => by
    refine ⟨fun c hc' => hr ⟨false, a⟩ List.mem_cons_self ⟨c, hc'⟩, ?_⟩
    exact sigma_chain_to_isAlternating fA fB (⟨true, b⟩ :: rest)
      (List.isChain_cons_cons.mp hc).2
      (fun l hl => hr l (List.mem_cons_of_mem _ hl))
  | ⟨true, b⟩ :: ⟨false, a⟩ :: rest, hc, hr => by
    refine ⟨fun c hc' => hr ⟨true, b⟩ List.mem_cons_self ⟨c, hc'⟩, ?_⟩
    exact sigma_chain_to_isAlternating fA fB (⟨false, a⟩ :: rest)
      (List.isChain_cons_cons.mp hc).2
      (fun l hl => hr l (List.mem_cons_of_mem _ hl))

lemma evalAmalgWord_map_eq_pushout {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) (w : List (A ⊕ B)) :
    amalgEquivPushout fA fB (evalAmalgWord fA fB w) =
      (w.map (fun x => Monoid.PushoutI.of (φ := amalgMap fA fB) (toSigma x).1 (toSigma x).2)).prod := by
  induction w with
  | nil => simp [evalAmalgWord]
  | cons x xs ih =>
    simp only [evalAmalgWord, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    rw [ih]
    congr 1
    cases x <;> (simp [toSigma]; try rfl)

lemma amalg_part1 {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B)
    (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    ∃ (ιA : A →* AmalgProd A B C fA fB) (ιB : B →* AmalgProd A B C fA fB),
      (∀ a : A, ιA a = PresentedGroup.of (.inl a)) ∧
      (∀ b : B, ιB b = PresentedGroup.of (.inr b)) ∧
      Function.Injective ιA ∧
      Function.Injective ιB ∧
      (∀ (a : A) (b : B), ιA a = ιB b → ∃ c : C, fA c = a ∧ fB c = b) ∧
      (∀ w : List (A ⊕ B), w ≠ [] → IsAlternating fA fB w →
        evalAmalgWord fA fB w ≠ 1) := by
  let e := amalgEquivPushout fA fB
  have hφ : ∀ b : Bool, Function.Injective (amalgMap fA fB b)
    | false => hfA
    | true => hfB
  refine ⟨amalgInl fA fB, amalgInr fA fB, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · have hcomp : e.toMonoidHom.comp (amalgInl fA fB) =
        Monoid.PushoutI.of (φ := amalgMap fA fB) false := by
      ext a; simp [e, amalgInl]; rfl
    have hinj : Function.Injective (e.toMonoidHom.comp (amalgInl fA fB)) := by
      rw [hcomp]
      exact Monoid.PushoutI.of_injective hφ false
    rw [MonoidHom.coe_comp] at hinj
    exact Function.Injective.of_comp hinj
  · have hcomp : e.toMonoidHom.comp (amalgInr fA fB) =
        Monoid.PushoutI.of (φ := amalgMap fA fB) true := by
      ext b; simp [e, amalgInr]; rfl
    have hinj : Function.Injective (e.toMonoidHom.comp (amalgInr fA fB)) := by
      rw [hcomp]
      exact Monoid.PushoutI.of_injective hφ true
    rw [MonoidHom.coe_comp] at hinj
    exact Function.Injective.of_comp hinj
  · intro a b hab
    have hab' : Monoid.PushoutI.of (φ := amalgMap fA fB) false a =
        Monoid.PushoutI.of (φ := amalgMap fA fB) true b :=
      congr_arg e hab
    have hmem : Monoid.PushoutI.of (φ := amalgMap fA fB) false a ∈
        (Monoid.PushoutI.of (φ := amalgMap fA fB) false).range ⊓
          (Monoid.PushoutI.of (φ := amalgMap fA fB) true).range :=
      ⟨⟨a, rfl⟩, ⟨b, hab'.symm⟩⟩
    rw [Monoid.PushoutI.inf_of_range_eq_base_range hφ Bool.false_ne_true] at hmem
    rcases hmem with ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · apply Monoid.PushoutI.of_injective hφ false
      exact (Monoid.PushoutI.of_apply_eq_base (amalgMap fA fB) false c).trans hc
    · apply Monoid.PushoutI.of_injective hφ true
      exact (Monoid.PushoutI.of_apply_eq_base (amalgMap fA fB) true c).trans (hc.trans hab')
  · intro w hwne hwalt h1
    obtain ⟨hc, hr⟩ := alternating_toSigma_props fA fB w hwalt
    let w' : Monoid.CoprodI.Word (amalgFamily A B) :=
      { toList := w.map toSigma
        ne_one := fun l hl h1l => by
          apply hr l hl
          rw [h1l]
          exact one_mem _
        chain_ne := hc }
    have hred : Monoid.PushoutI.Reduced (amalgMap fA fB) w' := hr
    have hprod :
        Monoid.PushoutI.ofCoprodI (φ := amalgMap fA fB) w'.prod = 1 := by
      have h1' := congr_arg e h1
      rw [map_one, evalAmalgWord_map_eq_pushout] at h1'
      have h0 : Monoid.PushoutI.ofCoprodI (φ := amalgMap fA fB) w'.prod =
          (w.map (fun x => Monoid.PushoutI.of (φ := amalgMap fA fB) (toSigma x).1 (toSigma x).2)).prod := by
        simp only [w', Monoid.CoprodI.Word.prod, map_list_prod, List.map_map]
        rfl
      exact h0.trans h1'
    have hemp := hred.eq_empty_of_mem_range hφ (by rw [hprod]; exact one_mem _)
    have hnil : w.map toSigma = [] := congr_arg Monoid.CoprodI.Word.toList hemp
    exact hwne (List.map_eq_nil_iff.mp hnil)

lemma amalg_element_cases {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B)
    (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (x : AmalgProd A B C fA fB) :
    (∃ c : C, x = PresentedGroup.of (.inl (fA c))) ∨
    (∃ w : List (A ⊕ B), w ≠ [] ∧ IsAlternating fA fB w ∧ x = evalAmalgWord fA fB w) := by
  have hφ : ∀ b : Bool, Function.Injective (amalgMap fA fB b)
    | false => hfA
    | true => hfB
  obtain ⟨d⟩ := Monoid.PushoutI.NormalWord.transversal_nonempty (amalgMap fA fB) hφ
  letI : ∀ i : Bool, DecidableEq (amalgFamily A B i) := fun _ => Classical.decEq _
  let e := amalgEquivPushout fA fB
  let nw : Monoid.PushoutI.NormalWord d := Monoid.PushoutI.NormalWord.equiv (e x)
  have hnw : nw.prod = e x := by
    change ((Monoid.PushoutI.NormalWord.equiv (φ := amalgMap fA fB) (d := d)).symm
      (Monoid.PushoutI.NormalWord.equiv (φ := amalgMap fA fB) (d := d) (e x))) = e x
    exact Equiv.symm_apply_apply _ _
  cases hlist : nw.toWord.toList with
  | nil =>
    left
    refine ⟨nw.head, ?_⟩
    apply e.injective
    rw [← hnw, Monoid.PushoutI.NormalWord.prod]
    have hwp : nw.toWord.prod = 1 := by
      simp [Monoid.CoprodI.Word.prod, hlist]
    rw [hwp, map_one, mul_one, ← Monoid.PushoutI.of_apply_eq_base (amalgMap fA fB) false]
    dsimp only [e, amalgEquivPushout]
    rw [MonoidHom.toMulEquiv_apply, amalgLift_inl]
    rfl
  | cons hd rest =>
    right
    rcases hd with ⟨b₀, g₀⟩
    have hnotmem : ∀ l ∈ nw.toWord.toList, l.2 ∉ (amalgMap fA fB l.1).range := by
      intro ⟨b, g⟩ hl hgmem
      have hset : g ∈ d.set b := nw.normalized b g hl
      have hne1 : g ≠ 1 := nw.toWord.ne_one ⟨b, g⟩ hl
      have huniq := (d.compl b).existsUnique g
      have hpair : (⟨⟨1, one_mem _⟩, ⟨g, hset⟩⟩ : ((amalgMap fA fB b).range : Set _) × d.set b) =
          ⟨⟨g, hgmem⟩, ⟨1, d.one_mem b⟩⟩ :=
        huniq.unique (by simp) (by simp)
      have hfst : (1 : amalgFamily A B b) = g :=
        congr_arg (fun p => p.1.1) hpair
      exact hne1 hfst.symm
    let g₀' : amalgFamily A B b₀ := amalgMap fA fB b₀ nw.head * g₀
    have hg₀' : g₀' ∉ (amalgMap fA fB b₀).range := by
      intro hg'
      apply hnotmem ⟨b₀, g₀⟩ (by rw [hlist]; exact List.mem_cons_self)
      exact (Subgroup.mul_mem_cancel_left ((amalgMap fA fB b₀).range)
        (⟨nw.head, rfl⟩ : amalgMap fA fB b₀ nw.head ∈ (amalgMap fA fB b₀).range)).mp hg'
    let sigmaList : List (Σ b : Bool, amalgFamily A B b) := ⟨b₀, g₀'⟩ :: rest
    have hchain : sigmaList.IsChain (fun l l' => l.1 ≠ l'.1) := by
      have hch := nw.toWord.chain_ne
      rw [hlist] at hch
      cases rest with
      | nil => exact List.isChain_singleton _
      | cons hd2 tl2 =>
        rw [List.isChain_cons_cons] at hch ⊢
        exact ⟨hch.1, hch.2⟩
    have hred : ∀ l ∈ sigmaList, l.2 ∉ (amalgMap fA fB l.1).range := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hg₀'
      · exact hnotmem l (by rw [hlist]; exact List.mem_cons_of_mem _ hl)
    refine ⟨sigmaList.map ofSigma, by simp [sigmaList],
      sigma_chain_to_isAlternating fA fB sigmaList hchain hred, ?_⟩
    apply e.injective
    rw [← hnw, evalAmalgWord_map_eq_pushout]
    have hmap : (sigmaList.map ofSigma).map (fun x =>
        Monoid.PushoutI.of (φ := amalgMap fA fB) (toSigma x).1 (toSigma x).2) =
        sigmaList.map (fun l => Monoid.PushoutI.of (φ := amalgMap fA fB) l.1 l.2) := by
      rw [List.map_map]
      congr 1
      funext l
      rcases l with ⟨false | true, g⟩ <;> rfl
    rw [hmap]
    simp only [sigmaList, List.map_cons, List.prod_cons]
    rw [Monoid.PushoutI.NormalWord.prod, Monoid.CoprodI.Word.prod, hlist]
    simp only [List.map_cons, List.prod_cons, map_mul, Monoid.PushoutI.ofCoprodI_of,
      map_list_prod, List.map_map]
    rw [← mul_assoc]
    congr 1
    simp only [g₀', map_mul, Monoid.PushoutI.of_apply_eq_base]

lemma isAlternating_map {A B C A' B' C' : Type}
    [Group A] [Group B] [Group C] [Group A'] [Group B'] [Group C']
    {fA : C →* A} {fB : C →* B} {fA' : C' →* A'} {fB' : C' →* B'}
    (hA : A → A') (hB : B → B')
    (hAvoidA : ∀ a : A, (∀ c : C, fA c ≠ a) → (∀ c' : C', fA' c' ≠ hA a))
    (hAvoidB : ∀ b : B, (∀ c : C, fB c ≠ b) → (∀ c' : C', fB' c' ≠ hB b)) :
    ∀ w : List (A ⊕ B), IsAlternating fA fB w → IsAlternating fA' fB' (w.map (Sum.map hA hB))
  | [], _ => trivial
  | [.inl a], h => hAvoidA a h
  | [.inr b], h => hAvoidB b h
  | .inl a :: .inr b :: rest, ⟨ha, hrest⟩ =>
    ⟨hAvoidA a ha, isAlternating_map hA hB hAvoidA hAvoidB (.inr b :: rest) hrest⟩
  | .inr b :: .inl a :: rest, ⟨hb, hrest⟩ =>
    ⟨hAvoidB b hb, isAlternating_map hA hB hAvoidA hAvoidB (.inl a :: rest) hrest⟩
  | .inl _ :: .inl _ :: _, h => False.elim h
  | .inr _ :: .inr _ :: _, h => False.elim h

lemma evalAmalgWord_map_hom {A B C K : Type} [Group A] [Group B] [Group C] [Group K]
    {fA : C →* A} {fB : C →* B} (φ : AmalgProd A B C fA fB →* K) (w : List (A ⊕ B)) :
    φ (evalAmalgWord fA fB w) = (w.map (fun x => φ (PresentedGroup.of x))).prod := by
  simp [evalAmalgWord, map_list_prod, List.map_map]
  rfl

lemma amalg_injective_of_maps {A B C A' B' C' : Type}
    [Group A] [Group B] [Group C] [Group A'] [Group B'] [Group C']
    (fA : C →* A) (fB : C →* B) (fA' : C' →* A') (fB' : C' →* B')
    (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (hfA' : Function.Injective fA') (hfB' : Function.Injective fB')
    (φ : AmalgProd A B C fA fB →* AmalgProd A' B' C' fA' fB')
    (hA : A → A') (hB : B → B')
    (hφA : ∀ a : A, φ (PresentedGroup.of (.inl a)) = PresentedGroup.of (.inl (hA a)))
    (hφB : ∀ b : B, φ (PresentedGroup.of (.inr b)) = PresentedGroup.of (.inr (hB b)))
    (hAvoidA : ∀ a : A, (∀ c : C, fA c ≠ a) → (∀ c' : C', fA' c' ≠ hA a))
    (hAvoidB : ∀ b : B, (∀ c : C, fB c ≠ b) → (∀ c' : C', fB' c' ≠ hB b))
    (hBase : Function.Injective (fun c : C => φ (PresentedGroup.of (.inl (fA c))))) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro x hx
  rcases amalg_element_cases fA fB hfA hfB x with ⟨c, rfl⟩ | ⟨w, hwne, hwalt, rfl⟩
  · have hc : c = 1 := hBase (by
      dsimp only
      rw [hx]
      have h1 : (1 : AmalgProd A B C fA fB) = PresentedGroup.of (.inl (fA 1)) := by
        change 1 = (amalgInl fA fB) (fA 1)
        simp
      rw [← h1, map_one])
    subst hc
    change (amalgInl fA fB) (fA 1) = 1
    simp
  · exfalso
    obtain ⟨_, _, _, _, _, _, _, hAltNe⟩ := amalg_part1 fA' fB' hfA' hfB'
    have hwalt' := isAlternating_map hA hB hAvoidA hAvoidB w hwalt
    have hne' : w.map (Sum.map hA hB) ≠ [] := by simp [hwne]
    apply hAltNe (w.map (Sum.map hA hB)) hne' hwalt'
    rw [← hx, evalAmalgWord_map_hom]
    simp only [evalAmalgWord, List.map_map]
    congr 2
    funext x
    cases x with
    | inl a => exact (hφA a).symm
    | inr b => exact (hφB b).symm

/-! ### Part 2: Helpers for Fin shifts, casts, ArcFundGroup, and PolygonFundGroup -/

def castGHom {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] {i₁ i₂ : Fin n} (h : i₁ = i₂) :
    G i₁ →* G i₂ where
  toFun := cast (congrArg G h)
  map_one' := by subst h; rfl
  map_mul' _ _ := by subst h; rfl

@[simp]
lemma castGHom_rfl {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] {i : Fin n} (h : i = i)
    (g : G i) : castGHom h g = g := rfl

lemma castGHom_injective {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] {i₁ i₂ : Fin n}
    (h : i₁ = i₂) : Function.Injective (castGHom (G := G) h) := by
  subst h
  exact Function.injective_id

lemma apply_cast_sigma {α : Type} {G : α → Type} [∀ i, Group (G i)] {K : Type} [Group K]
    {a b : α} (h : a = b) (f : ∀ i, G i →* K) (x : G a) :
    f b (cast (congrArg G h) x) = f a x := by
  subst h
  rfl

lemma equiv_cast_hom_apply {α β K : Type} [Group K] {G : β → Type} [∀ b, Group (G b)]
    (e : α ≃ β) (f : ∀ a : α, G (e a) →* K) (a : α) (g : G (e a)) :
    f (e.symm (e a)) (cast (congrArg G (e.apply_symm_apply (e a)).symm) g) = f a g := by
  have h : ∀ (x : α) (hx : x = a) (hbx : e a = e x), f x (cast (congrArg G hbx) g) = f a g := by
    rintro x rfl hbx
    rfl
  exact h (e.symm (e a)) (e.symm_apply_apply a) (e.apply_symm_apply (e a)).symm

lemma cast_cast_G {n : ℕ} {G : Fin n → Type} {a b c : Fin n}
    (h₁ : a = b) (h₂ : b = c) (x : G a) :
    cast (congrArg G h₂) (cast (congrArg G h₁) x) = cast (congrArg G (h₁.trans h₂)) x := by
  subst h₁; subst h₂; rfl

lemma presented_sigma_eq {α : Type} {F : α → Type} {rels : Set (FreeGroup (Σ i, F i))}
    {i₁ i₂ : α} (hi : i₁ = i₂) {x₁ : F i₁} {x₂ : F i₂} (hx : HEq x₁ x₂) :
    PresentedGroup.of (rels := rels) ⟨i₁, x₁⟩ = PresentedGroup.of ⟨i₂, x₂⟩ := by
  subst hi
  cases eq_of_heq hx
  rfl

lemma heq_Pα {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) {i₁ i₂ : Fin n} (h : i₁ = i₂) (e : E i₁) :
    HEq (P.α i₁ e) (P.α i₂ (cast (congrArg E h) e)) := by
  subst h; rfl

lemma heq_Pβ {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) {i₁ i₂ : Fin n} (h : i₁ = i₂) (e : E i₁) :
    HEq (P.β i₁ e) (P.β i₂ (cast (congrArg E h) e)) := by
  subst h; rfl

lemma heq_Pγ {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) {i₁ i₂ : Fin n} (h : i₁ = i₂) (x : F) :
    HEq (P.γ i₁ x) (P.γ i₂ x) := by
  subst h; rfl

lemma finShift_add {n : ℕ} (p : Fin n) (a b : ℕ) :
    finShift (finShift p a) b = finShift p (a + b) := by
  ext
  simp [finShift, Nat.mod_add_mod, Nat.add_assoc]

lemma finNext_finShift {n : ℕ} (p : Fin n) (k : ℕ) :
    finNext (finShift p k) = finShift p (k + 1) := by
  ext
  simp [finNext, finShift, Nat.mod_add_mod, Nat.add_assoc]

lemma finShift_zero {n : ℕ} (p : Fin n) : finShift p 0 = p := by
  ext
  simp [finShift, Nat.mod_eq_of_lt p.2]

lemma finShift_n {n : ℕ} (p : Fin n) : finShift p n = p := by
  ext
  simp [finShift, Nat.mod_eq_of_lt p.2]

def arcVertexHom {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (j : Fin r) :
    G (finShift p (j.1 + 1)) →* ArcFundGroup P p r where
  toFun g := PresentedGroup.of ⟨j, g⟩
  map_one' := by
    have hmul :
        PresentedGroup.of (rels := arcRels P p r) ⟨j, (1 : G (finShift p (j.1 + 1)))⟩ *
          PresentedGroup.of ⟨j, 1⟩ =
        PresentedGroup.of ⟨j, 1 * 1⟩ := by
      apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
      refine Or.inl ⟨j, 1, 1, ?_⟩
      simp [mul_assoc]
    rw [one_mul] at hmul
    exact mul_left_cancel (hmul.trans (mul_one _).symm)
  map_mul' g₁ g₂ := by
    symm
    apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
    refine Or.inl ⟨j, g₁, g₂, ?_⟩
    simp [mul_assoc]

lemma arcEdgeRel {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ)
    (j : Fin r) (hj : j.1 + 1 < r) (e : E (finShift p (j.1 + 1))) :
    PresentedGroup.of (rels := arcRels P p r) ⟨j, P.α (finShift p (j.1 + 1)) e⟩ =
      PresentedGroup.of ⟨⟨j.1 + 1, hj⟩,
        cast (congrArg G (finNext_finShift p (j.1 + 1)))
          (P.β (finShift p (j.1 + 1)) e)⟩ := by
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  exact Or.inr ⟨j, hj, e, rfl⟩

def arcLift {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ)
    {K : Type} [Group K]
    (f : ∀ j : Fin r, G (finShift p (j.1 + 1)) →* K)
    (hf : ∀ (j : Fin r) (hj : j.1 + 1 < r) (e : E (finShift p (j.1 + 1))),
      f j (P.α (finShift p (j.1 + 1)) e) =
        f ⟨j.1 + 1, hj⟩ (cast (congrArg G (finNext_finShift p (j.1 + 1)))
          (P.β (finShift p (j.1 + 1)) e))) :
    ArcFundGroup P p r →* K :=
  PresentedGroup.toGroup (f := fun s => f s.1 s.2) <| by
    intro w hw
    rcases hw with ⟨j, g₁, g₂, rfl⟩ | ⟨j, hj, e, rfl⟩
    · simp [map_mul]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hf j hj e, mul_inv_cancel]

@[simp]
lemma arcLift_of {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ)
    {K : Type} [Group K]
    (f : ∀ j : Fin r, G (finShift p (j.1 + 1)) →* K)
    (hf : ∀ (j : Fin r) (hj : j.1 + 1 < r) (e : E (finShift p (j.1 + 1))),
      f j (P.α (finShift p (j.1 + 1)) e) =
        f ⟨j.1 + 1, hj⟩ (cast (congrArg G (finNext_finShift p (j.1 + 1)))
          (P.β (finShift p (j.1 + 1)) e)))
    (j : Fin r) (g : G (finShift p (j.1 + 1))) :
    arcLift P p r f hf (PresentedGroup.of ⟨j, g⟩) = f j g :=
  PresentedGroup.toGroup.of _

def arcLeftEdge {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (hr : 0 < r) :
    E p →* ArcFundGroup P p r :=
  (arcVertexHom P p r ⟨0, hr⟩).comp (P.β p)

def arcRightEdge {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (hr : 0 < r) :
    E (finShift p r) →* ArcFundGroup P p r :=
  (arcVertexHom P p r ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).comp
    ((castGHom (congrArg (finShift p) (Nat.sub_add_cancel hr).symm)).comp
      (P.α (finShift p r)))

lemma arc_face_step {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (hr : 0 < r) (x : F) :
    ∀ k : ℕ, ∀ hk : k < r,
      PresentedGroup.of (rels := arcRels P p r) ⟨⟨0, hr⟩, P.β p (P.γ p x)⟩ =
        PresentedGroup.of ⟨⟨k, hk⟩, P.α (finShift p (k + 1)) (P.γ (finShift p (k + 1)) x)⟩
  | 0, hk => by
    change PresentedGroup.of (rels := arcRels P p r) ⟨⟨0, hr⟩, P.β p (P.γ p x)⟩ =
      PresentedGroup.of (rels := arcRels P p r) ⟨⟨0, hk⟩, P.α (finNext p) (P.γ (finNext p) x)⟩
    rw [P.comm p x]
  | k + 1, hk => by
    have hk' : k < r := Nat.lt_of_succ_lt hk
    rw [arc_face_step P p r hr x k hk', arcEdgeRel P p r ⟨k, hk'⟩ hk (P.γ (finShift p (k + 1)) x)]
    have hcomm := P.comm (finShift p (k + 1)) x
    have hidx : finNext (finShift p (k + 1)) = finShift p (k + 1 + 1) := finNext_finShift p (k + 1)
    apply presented_sigma_eq rfl
    refine (cast_heq _ _).trans ?_
    rw [hcomm]
    exact (heq_Pα P hidx _).trans (by
      rw [eq_of_heq ((cast_heq _ _).trans (heq_Pγ P hidx x))])

lemma arc_face_comm {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (hr : 0 < r) :
    (arcLeftEdge P p r hr).comp (P.γ p) = (arcRightEdge P p r hr).comp (P.γ (finShift p r)) := by
  ext x
  change arcLeftEdge P p r hr (P.γ p x) = arcRightEdge P p r hr (P.γ (finShift p r) x)
  have hL : arcLeftEdge P p r hr (P.γ p x) =
      PresentedGroup.of (rels := arcRels P p r) ⟨⟨0, hr⟩, P.β p (P.γ p x)⟩ := rfl
  have hR : arcRightEdge P p r hr (P.γ (finShift p r) x) =
      PresentedGroup.of (rels := arcRels P p r) ⟨⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩,
        cast (congrArg G (congrArg (finShift p) (Nat.sub_add_cancel hr).symm))
          (P.α (finShift p r) (P.γ (finShift p r) x))⟩ := rfl
  rw [hL, hR, arc_face_step P p r hr x (r - 1) (Nat.sub_lt hr Nat.one_pos)]
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  apply presented_sigma_eq rfl
  refine (heq_Pα P (congrArg (finShift p) hr1) _).trans ?_
  rw [eq_of_heq ((cast_heq (congrArg E (congrArg (finShift p) hr1)) _).trans
    (heq_Pγ P (congrArg (finShift p) hr1) x))]
  exact (cast_heq _ _).symm

def ιArc {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) (hr : 0 < r) :
    AmalgProd (E p) (E (finShift p r)) F (P.γ p) (P.γ (finShift p r)) →* ArcFundGroup P p r :=
  amalgLift (arcLeftEdge P p r hr) (arcRightEdge P p r hr) (arc_face_comm P p r hr)

def arcEquivOne {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) :
    ArcFundGroup P p 1 ≃* G (finShift p 1) :=
  MonoidHom.toMulEquiv
    (arcLift P p 1
      (fun j => castGHom (congrArg (fun k : Fin 1 => finShift p (k.1 + 1)) (Fin.eq_zero j)))
      (fun j hj => absurd hj (by omega)))
    (arcVertexHom P p 1 0)
    (PresentedGroup.ext fun ⟨j, g⟩ => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      simp [arcVertexHom, castGHom])
    (MonoidHom.ext fun g => by simp [arcVertexHom, castGHom])

def arcEquivSucc {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (hm : 0 < m) :
    ArcFundGroup P p (m + 1) ≃*
      AmalgProd (ArcFundGroup P p m) (G (finShift p (m + 1))) (E (finShift p m))
        (arcRightEdge P p m hm)
        ((castGHom (finNext_finShift p m)).comp (P.β (finShift p m))) := by
  let αLast := arcRightEdge P p m hm
  let βLast := (castGHom (finNext_finShift p m)).comp (P.β (finShift p m))
  let toFun : ArcFundGroup P p (m + 1) →*
      AmalgProd (ArcFundGroup P p m) (G (finShift p (m + 1))) (E (finShift p m)) αLast βLast :=
    arcLift P p (m + 1)
      (fun j =>
        if hjm : j.1 < m then
          (amalgInl αLast βLast).comp (arcVertexHom P p m ⟨j.1, hjm⟩)
        else
          (amalgInr αLast βLast).comp (castGHom (congrArg (finShift p) (by omega : j.1 + 1 = m + 1))))
      (fun j hj e => by
        by_cases hjm1 : j.1 + 1 < m
        · have hjm : j.1 < m := Nat.lt_of_succ_lt hjm1
          simp only [dif_pos hjm, dif_pos hjm1, MonoidHom.coe_comp, Function.comp_apply]
          exact congrArg (amalgInl αLast βLast) (arcEdgeRel P p m ⟨j.1, hjm⟩ hjm1 e)
        · have hjm : j.1 < m := by omega
          have heqm : j.1 + 1 = m := by omega
          have hnot : ¬ (j.1 + 1 < m) := hjm1
          simp only [dif_pos hjm, dif_neg hnot, MonoidHom.coe_comp, Function.comp_apply]
          have h1 :
              arcVertexHom P p m ⟨j.1, hjm⟩ (P.α (finShift p (j.1 + 1)) e) =
                αLast (cast (congrArg E (congrArg (finShift p) heqm)) e) := by
            simp only [αLast, arcRightEdge, MonoidHom.coe_comp, Function.comp_apply,
              arcVertexHom, MonoidHom.coe_mk, OneHom.coe_mk, castGHom]
            apply presented_sigma_eq (Fin.ext (by dsimp; omega))
            exact (heq_Pα P (congrArg (finShift p) heqm) e).trans (cast_heq _ _).symm
          have h2 :
              castGHom (congrArg (finShift p) (by omega : j.1 + 1 + 1 = m + 1))
                (cast (congrArg G (finNext_finShift p (j.1 + 1))) (P.β (finShift p (j.1 + 1)) e)) =
                βLast (cast (congrArg E (congrArg (finShift p) heqm)) e) := by
            simp only [βLast, MonoidHom.coe_comp, Function.comp_apply, castGHom]
            apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq _ _).trans
              ((heq_Pβ P (congrArg (finShift p) heqm) e).trans (cast_heq _ _).symm))
          rw [h1, h2]
          exact DFunLike.congr_fun (amalgInl_comp_eq_amalgInr_comp αLast βLast) _)
  let fInv : ∀ j : Fin m, G (finShift p (j.1 + 1)) →* ArcFundGroup P p (m + 1) :=
    fun j => arcVertexHom P p (m + 1) ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  let hfInv : ∀ (j : Fin m) (hj : j.1 + 1 < m) (e : E (finShift p (j.1 + 1))),
      fInv j (P.α (finShift p (j.1 + 1)) e) =
        fInv ⟨j.1 + 1, hj⟩ (cast (congrArg G (finNext_finShift p (j.1 + 1)))
          (P.β (finShift p (j.1 + 1)) e)) :=
    fun j hj e => arcEdgeRel P p (m + 1) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ (Nat.lt_succ_of_lt hj) e
  let invFun : AmalgProd (ArcFundGroup P p m) (G (finShift p (m + 1))) (E (finShift p m)) αLast βLast →*
      ArcFundGroup P p (m + 1) :=
    amalgLift
      (arcLift P p m fInv hfInv)
      (arcVertexHom P p (m + 1) ⟨m, Nat.lt_succ_self m⟩)
      (by
        ext e
        rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp, Function.comp_apply]
        have hα : αLast e =
            PresentedGroup.of ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩,
              cast (congrArg G (congrArg (finShift p) (Nat.sub_add_cancel hm).symm))
                (P.α (finShift p m) e)⟩ := rfl
        have hβ : βLast e =
            cast (congrArg G (finNext_finShift p m)) (P.β (finShift p m) e) := rfl
        rw [hα, arcLift_of P p m fInv hfInv, hβ]
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        have hL :
            arcVertexHom P p (m + 1) ⟨m - 1, by omega⟩
              (cast (congrArg G (congrArg (finShift p) hm1.symm)) (P.α (finShift p m) e)) =
              arcVertexHom P p (m + 1) ⟨m - 1, by omega⟩
                (P.α (finShift p (m - 1 + 1)) (cast (congrArg E (congrArg (finShift p) hm1.symm)) e)) := by
          congr 1
          apply eq_of_heq
          exact (cast_heq _ _).trans (heq_Pα P (congrArg (finShift p) hm1.symm) e)
        rw [hL]
        change PresentedGroup.of (rels := arcRels P p (m + 1)) ⟨⟨m - 1, by omega⟩, _⟩ =
          PresentedGroup.of (rels := arcRels P p (m + 1)) ⟨⟨m, by omega⟩, _⟩
        rw [arcEdgeRel P p (m + 1) ⟨m - 1, by omega⟩ (by change m - 1 + 1 < m + 1; omega)
          (cast (congrArg E (congrArg (finShift p) hm1.symm)) e)]
        apply presented_sigma_eq (Fin.ext hm1)
        exact (cast_heq _ _).trans
          ((heq_Pβ P (congrArg (finShift p) hm1.symm) e).symm.trans (cast_heq _ _).symm))
  refine MonoidHom.toMulEquiv toFun invFun ?_ ?_
  · apply PresentedGroup.ext
    rintro ⟨j, g⟩
    by_cases hjm : j.1 < m
    · change invFun (toFun (PresentedGroup.of ⟨j, g⟩)) = PresentedGroup.of ⟨j, g⟩
      dsimp only [toFun]
      rw [arcLift_of, dif_pos hjm, MonoidHom.coe_comp, Function.comp_apply]
      change invFun (PresentedGroup.of (.inl _)) = PresentedGroup.of ⟨j, g⟩
      dsimp only [invFun]
      rw [amalgLift_inl]
      change (arcLift P p m fInv hfInv) (PresentedGroup.of ⟨⟨j.1, hjm⟩, g⟩) = PresentedGroup.of ⟨j, g⟩
      rw [arcLift_of P p m fInv hfInv]
      rfl
    · have hj : j.1 = m := by omega
      change invFun (toFun (PresentedGroup.of ⟨j, g⟩)) = PresentedGroup.of ⟨j, g⟩
      dsimp only [toFun]
      rw [arcLift_of, dif_neg hjm, MonoidHom.coe_comp, Function.comp_apply]
      change invFun (PresentedGroup.of (.inr _)) = PresentedGroup.of ⟨j, g⟩
      dsimp only [invFun]
      rw [amalgLift_inr]
      dsimp only [castGHom, arcVertexHom, MonoidHom.coe_mk, OneHom.coe_mk]
      exact presented_sigma_eq (Fin.ext hj.symm) (cast_heq _ _)
  · apply amalg_hom_ext
    · intro x
      change toFun (invFun (amalgInl αLast βLast x)) = amalgInl αLast βLast x
      refine DFunLike.congr_fun
        (f := (toFun.comp invFun).comp (amalgInl αLast βLast))
        (g := amalgInl αLast βLast) ?_ x
      apply PresentedGroup.ext
      rintro ⟨j, g⟩
      change toFun (invFun (PresentedGroup.of (.inl (PresentedGroup.of ⟨j, g⟩)))) =
        PresentedGroup.of (.inl (PresentedGroup.of ⟨j, g⟩))
      dsimp only [invFun]
      rw [amalgLift_inl, arcLift_of P p m fInv hfInv]
      change toFun (PresentedGroup.of ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, g⟩) =
        PresentedGroup.of (.inl (PresentedGroup.of ⟨j, g⟩))
      dsimp only [toFun]
      rw [arcLift_of, dif_pos j.2]
      rfl
    · intro g
      change toFun (invFun (PresentedGroup.of (.inr g))) = PresentedGroup.of (.inr g)
      dsimp only [invFun]
      rw [amalgLift_inr]
      change toFun (PresentedGroup.of ⟨⟨m, Nat.lt_succ_self m⟩, g⟩) = PresentedGroup.of (.inr g)
      dsimp only [toFun]
      rw [arcLift_of, dif_neg (Nat.lt_irrefl m)]
      have hc : ∀ h : finShift p (m + 1) = finShift p (m + 1),
          ((amalgInr αLast βLast).comp (castGHom h)) g = PresentedGroup.of (.inr g) := fun h =>
        congrArg (amalgInr αLast βLast) (cast_eq (congrArg G h) g)
      exact hc _

lemma arcEquivOne_of {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (g : G (finShift p 1)) :
    arcEquivOne P p (PresentedGroup.of ⟨0, g⟩) = g := by
  simp [arcEquivOne]

lemma arcEquivSucc_of_lt {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (hm : 0 < m)
    (j : Fin (m + 1)) (hjm : j.1 < m) (g : G (finShift p (j.1 + 1))) :
    arcEquivSucc P p m hm (PresentedGroup.of ⟨j, g⟩) =
      PresentedGroup.of (.inl (PresentedGroup.of ⟨⟨j.1, hjm⟩, g⟩)) := by
  simp [arcEquivSucc, dif_pos hjm, amalgInl, arcVertexHom]

lemma arcEquivSucc_of_eq {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (m : ℕ) (hm : 0 < m)
    (j : Fin (m + 1)) (hjm : ¬ j.1 < m) (g : G (finShift p (j.1 + 1))) :
    arcEquivSucc P p m hm (PresentedGroup.of ⟨j, g⟩) =
      PresentedGroup.of (.inr (cast (congrArg G (congrArg (finShift p) (by omega : j.1 + 1 = m + 1))) g)) := by
  simp only [arcEquivSucc, MonoidHom.toMulEquiv_apply, arcLift_of, dif_neg hjm]
  rfl

lemma arcVertex_injective {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) :
    ∀ r : ℕ, 0 < r → ∀ j : Fin r, Function.Injective (arcVertexHom P p r j)
  | 0, hr, _ => absurd hr (Nat.lt_irrefl 0)
  | 1, _, j => by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hcomp : ⇑(arcEquivOne P p).toMonoidHom ∘ ⇑(arcVertexHom P p 1 0) = id := by
      funext g
      simp [arcEquivOne, arcVertexHom]
    exact Function.Injective.of_comp (f := (arcEquivOne P p).toMonoidHom) (by
      rw [hcomp]; exact Function.injective_id)
  | m + 2, _, j => by
    have hm0 : 0 < m + 1 := Nat.succ_pos m
    have ih := arcVertex_injective P p (m + 1) hm0
    let αLast := arcRightEdge P p (m + 1) hm0
    let βLast := (castGHom (finNext_finShift p (m + 1))).comp (P.β (finShift p (m + 1)))
    have hα : Function.Injective αLast := by
      dsimp only [αLast, arcRightEdge]
      rw [MonoidHom.coe_comp, MonoidHom.coe_comp]
      exact Function.Injective.comp (ih ⟨m, Nat.lt_succ_self m⟩)
        (Function.Injective.comp (castGHom_injective _) (P.α_inj _))
    have hβ : Function.Injective βLast := by
      dsimp only [βLast]
      rw [MonoidHom.coe_comp]
      exact Function.Injective.comp (castGHom_injective _) (P.β_inj _)
    obtain ⟨ιA, ιB, hιA, hιB, hιA_inj, hιB_inj, _, _⟩ := amalg_part1 αLast βLast hα hβ
    let e := arcEquivSucc P p (m + 1) hm0
    by_cases hjm : j.1 < m + 1
    · have hcomp : ⇑e.toMonoidHom ∘ ⇑(arcVertexHom P p (m + 2) j) =
          ⇑ιA ∘ ⇑(arcVertexHom P p (m + 1) ⟨j.1, hjm⟩) := by
        funext g
        simp [e, arcEquivSucc, arcVertexHom, hιA, amalgInl]
        rw [dif_pos (Nat.lt_succ_iff.mp hjm)]
        rfl
      have hinj : Function.Injective (⇑e.toMonoidHom ∘ ⇑(arcVertexHom P p (m + 2) j)) := by
        rw [hcomp]
        exact Function.Injective.comp hιA_inj (ih ⟨j.1, hjm⟩)
      exact Function.Injective.of_comp hinj
    · have hcomp : ⇑e.toMonoidHom ∘ ⇑(arcVertexHom P p (m + 2) j) =
          ⇑ιB ∘ ⇑(castGHom (congrArg (finShift p) (by omega : j.1 + 1 = m + 2))) := by
        funext g
        simp [e, arcEquivSucc, arcVertexHom, hιB, amalgInr]
        rw [dif_neg (mt Nat.lt_succ_iff.mpr hjm)]
        rfl
      have hinj : Function.Injective (⇑e.toMonoidHom ∘ ⇑(arcVertexHom P p (m + 2) j)) := by
        rw [hcomp]
        exact Function.Injective.comp hιB_inj (castGHom_injective _)
      exact Function.Injective.of_comp hinj

lemma ιArc_injective {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) :
    ∀ r : ℕ, (hr : 2 ≤ r) → Function.Injective (ιArc P p r (by omega))
  | 0, hr => absurd hr (by omega)
  | 1, hr => absurd hr (by omega)
  | 2, _ => by
    let v₁ := finShift p 1
    let v₂ := finShift p 2
    let eSucc := arcEquivSucc P p 1 one_pos
    let eOne := arcEquivOne P p
    let β₁ := (castGHom (finNext_finShift p 1)).comp (P.β v₁)
    let twoFwd :
        AmalgProd (ArcFundGroup P p 1) (G v₂) (E v₁) (arcRightEdge P p 1 one_pos) β₁ →*
          AmalgProd (G v₁) (G v₂) (E v₁) (P.α v₁) β₁ :=
      amalgLift
        ((amalgInl (P.α v₁) β₁).comp eOne.toMonoidHom)
        (amalgInr (P.α v₁) β₁)
        (by
          ext e
          have hL1 : ((amalgInl (P.α v₁) β₁).comp eOne.toMonoidHom)
              (arcRightEdge P p 1 one_pos e) = PresentedGroup.of (.inl (P.α v₁ e)) := by
            rw [MonoidHom.coe_comp, Function.comp_apply]
            have h0 : eOne (arcRightEdge P p 1 one_pos e) = P.α v₁ e := by
              simp [eOne, arcEquivOne, arcRightEdge, castGHom, arcVertexHom]; rfl
            rw [MulEquiv.coe_toMonoidHom, h0]
            rfl
          have hR1 : amalgInr (P.α v₁) β₁ (β₁ e) = PresentedGroup.of (.inr (β₁ e)) := rfl
          have hc := DFunLike.congr_fun (amalgInl_comp_eq_amalgInr_comp (P.α v₁) β₁) e
          rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp,
            Function.comp_apply] at hc ⊢
          exact hL1.trans (hc.trans hR1.symm))
    let twoBwd :
        AmalgProd (G v₁) (G v₂) (E v₁) (P.α v₁) β₁ →*
          AmalgProd (ArcFundGroup P p 1) (G v₂) (E v₁) (arcRightEdge P p 1 one_pos) β₁ :=
      amalgLift
        ((amalgInl (arcRightEdge P p 1 one_pos) β₁).comp eOne.symm.toMonoidHom)
        (amalgInr (arcRightEdge P p 1 one_pos) β₁)
        (by
          ext e
          have hL1 : ((amalgInl (arcRightEdge P p 1 one_pos) β₁).comp eOne.symm.toMonoidHom)
              (P.α v₁ e) = PresentedGroup.of (.inl (arcRightEdge P p 1 one_pos e)) := by
            dsimp only [eOne, arcEquivOne, arcRightEdge, arcVertexHom, castGHom]
            rfl
          have hR1 : amalgInr (arcRightEdge P p 1 one_pos) β₁ (β₁ e) =
              PresentedGroup.of (.inr (β₁ e)) := rfl
          have hc := DFunLike.congr_fun
            (amalgInl_comp_eq_amalgInr_comp (arcRightEdge P p 1 one_pos) β₁) e
          rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp,
            Function.comp_apply] at hc ⊢
          exact hL1.trans (hc.trans hR1.symm))
    let eTwo : ArcFundGroup P p 2 ≃* AmalgProd (G v₁) (G v₂) (E v₁) (P.α v₁) β₁ :=
      eSucc.trans (MonoidHom.toMulEquiv twoFwd twoBwd
        (amalg_hom_ext
          (fun x => by
            refine DFunLike.congr_fun
              (f := (twoBwd.comp twoFwd).comp (amalgInl (arcRightEdge P p 1 one_pos) β₁))
              (g := amalgInl (arcRightEdge P p 1 one_pos) β₁) ?_ x
            apply PresentedGroup.ext
            rintro ⟨j, g⟩
            have hj : j = 0 := Fin.eq_zero j
            subst hj
            have h0 : eOne (PresentedGroup.of ⟨0, g⟩) = g := by
              simp [eOne, arcEquivOne]
            have h1 : twoFwd (PresentedGroup.of (.inl (PresentedGroup.of ⟨0, g⟩))) =
                PresentedGroup.of (.inl g) := by
              dsimp only [twoFwd]
              rw [amalgLift_inl, MonoidHom.coe_comp, Function.comp_apply,
                MulEquiv.coe_toMonoidHom, h0]
              rfl
            have h2 : twoBwd (PresentedGroup.of (.inl g)) =
                PresentedGroup.of (.inl (PresentedGroup.of ⟨0, g⟩)) := by
              dsimp only [twoBwd]
              rw [amalgLift_inl]
              rfl
            rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp, Function.comp_apply]
            change twoBwd (twoFwd (PresentedGroup.of (.inl (PresentedGroup.of ⟨0, g⟩)))) = _
            rw [h1, h2]
            rfl)
          (fun g => by
            change twoBwd (twoFwd (PresentedGroup.of (.inr g))) = _
            dsimp only [twoFwd, twoBwd]
            rw [amalgLift_inr]
            exact amalgLift_inr _ _ _ g))
        (amalg_hom_ext
          (fun g => by
            change twoFwd (twoBwd (PresentedGroup.of (.inl g))) = PresentedGroup.of (.inl g)
            have h1 : twoBwd (PresentedGroup.of (.inl g)) =
                PresentedGroup.of (.inl (eOne.symm g)) := by
              dsimp only [twoBwd]
              rw [amalgLift_inl]
              rfl
            have h2 : twoFwd (PresentedGroup.of (.inl (eOne.symm g))) =
                PresentedGroup.of (.inl g) := by
              dsimp only [twoFwd]
              rw [amalgLift_inl, MonoidHom.coe_comp, Function.comp_apply,
                MulEquiv.coe_toMonoidHom, eOne.apply_symm_apply]
              rfl
            rw [h1, h2])
          (fun g => by
            change twoFwd (twoBwd (PresentedGroup.of (.inr g))) = _
            dsimp only [twoFwd, twoBwd]
            rw [amalgLift_inr]
            exact amalgLift_inr _ _ _ g)))
    have hβ₁_inj : Function.Injective β₁ := by
      dsimp only [β₁]
      rw [MonoidHom.coe_comp]
      exact Function.Injective.comp (castGHom_injective _) (P.β_inj v₁)
    have hmap2 : ∀ a : E p,
        eTwo.toMonoidHom (ιArc P p 2 (by omega) (PresentedGroup.of (.inl a))) =
          PresentedGroup.of (.inl (P.β p a)) := by
      intro a
      dsimp only [ιArc]
      rw [amalgLift_inl]
      change twoFwd (eSucc (PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩)) = _
      have hs : eSucc (PresentedGroup.of (rels := arcRels P p 2) ⟨⟨0, by omega⟩, P.β p a⟩) =
          PresentedGroup.of (.inl (PresentedGroup.of ⟨0, P.β p a⟩)) :=
        arcEquivSucc_of_lt P p 1 one_pos ⟨0, by omega⟩ Nat.zero_lt_one (P.β p a)
      rw [hs]
      dsimp only [twoFwd]
      rw [amalgLift_inl, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
      have h0 : eOne (PresentedGroup.of ⟨0, P.β p a⟩) = P.β p a :=
        arcEquivOne_of P p (P.β p a)
      rw [h0]
      rfl
    refine Function.Injective.of_comp (f := eTwo.toMonoidHom) ?_
    apply amalg_injective_of_maps (P.γ p) (P.γ v₂) (P.α v₁) β₁
      (P.γ_inj p) (P.γ_inj v₂) (P.α_inj v₁) hβ₁_inj
      (eTwo.toMonoidHom.comp (ιArc P p 2 (by omega)))
      (P.β p) (P.α v₂)
    · intro a
      rw [MonoidHom.coe_comp, Function.comp_apply, hmap2 a]
    · intro b
      rw [MonoidHom.coe_comp, Function.comp_apply]
      dsimp only [ιArc]
      rw [amalgLift_inr]
      change twoFwd (eSucc (PresentedGroup.of ⟨⟨2 - 1, by omega⟩,
        cast (congrArg G (congrArg (finShift p) (rfl : 2 = 2 - 1 + 1))) (P.α v₂ b)⟩)) = _
      have hs : eSucc (PresentedGroup.of (rels := arcRels P p 2) ⟨⟨2 - 1, by omega⟩,
          cast (congrArg G (congrArg (finShift p) (rfl : 2 = 2 - 1 + 1))) (P.α v₂ b)⟩) =
          PresentedGroup.of (.inr (P.α v₂ b)) := by
        rw [arcEquivSucc_of_eq P p 1 one_pos ⟨2 - 1, by omega⟩ (by decide)]
        rw [cast_cast_G
          (congrArg (finShift p) (rfl : 2 = 2 - 1 + 1))
          (congrArg (finShift p) (rfl : 2 - 1 + 1 = 2)), cast_eq]
      rw [hs]
      dsimp only [twoFwd]
      exact amalgLift_inr _ _ _ _
    · intro a ha b hb
      have hv₁ : finNext p = v₁ := by
        rw [← finShift_zero p, finNext_finShift]
      have h' : P.β p a = P.α (finNext p) (cast (congrArg E hv₁.symm) b) := by
        rw [← hb]
        exact eq_of_heq (heq_Pα P hv₁.symm b)
      obtain ⟨x, hx, _⟩ := P.inter p a _ h'
      exact ha x hx
    · intro b hb a ha
      have ha' : P.β v₁ a = P.α (finNext v₁) (cast (congrArg E (finNext_finShift p 1).symm) b) := by
        have h1 := congr_arg (cast (congrArg G (finNext_finShift p 1).symm)) ha.symm
        change cast (congrArg G (finNext_finShift p 1).symm) (P.α v₂ b) =
          cast (congrArg G (finNext_finShift p 1).symm)
            (cast (congrArg G (finNext_finShift p 1)) (P.β v₁ a)) at h1
        rw [cast_cast_G (finNext_finShift p 1) (finNext_finShift p 1).symm, cast_eq] at h1
        rw [← h1]
        exact eq_of_heq ((cast_heq _ _).trans (heq_Pα P (finNext_finShift p 1).symm b))
      obtain ⟨x, _, hx⟩ := P.inter v₁ a _ ha'
      apply hb x
      exact eq_of_heq ((heq_Pγ P (finNext_finShift p 1) x).symm.trans
        ((heq_of_eq hx).trans (cast_heq _ _)))
    · intro c₁ c₂ hceq
      have hL := hmap2 (P.γ p c₁)
      have hR := hmap2 (P.γ p c₂)
      dsimp only [MonoidHom.coe_comp, Function.comp_apply] at hceq
      rw [hL, hR] at hceq
      obtain ⟨ιA, _, hιA, _, hιA_inj, _, _, _⟩ := amalg_part1 (P.α v₁) β₁ (P.α_inj v₁) hβ₁_inj
      have h1 : ιA (P.β p (P.γ p c₁)) = ιA (P.β p (P.γ p c₂)) :=
        (hιA _).trans (hceq.trans (hιA _).symm)
      exact P.γ_inj p (P.β_inj p (hιA_inj h1))
  | k + 3, _ => by
    let m := k + 2
    have hm2 : 2 ≤ m := by omega
    have ih : Function.Injective (ιArc P p m (by omega)) := ιArc_injective P p m hm2
    have hm0 : 0 < m := by omega
    let αLast := arcRightEdge P p m hm0
    let βLast := (castGHom (finNext_finShift p m)).comp (P.β (finShift p m))
    have hα : Function.Injective αLast := by
      dsimp only [αLast, arcRightEdge]
      rw [MonoidHom.coe_comp, MonoidHom.coe_comp]
      exact Function.Injective.comp (arcVertex_injective P p m hm0 ⟨m - 1, by omega⟩)
        (Function.Injective.comp (castGHom_injective _) (P.α_inj _))
    have hβ : Function.Injective βLast := by
      dsimp only [βLast]
      rw [MonoidHom.coe_comp]
      exact Function.Injective.comp (castGHom_injective _) (P.β_inj _)
    let eSucc := arcEquivSucc P p m hm0
    have hmap : ∀ a : E p,
        eSucc.toMonoidHom (ιArc P p (m + 1) (by omega) (PresentedGroup.of (.inl a))) =
          PresentedGroup.of (.inl (ιArc P p m hm0 (PresentedGroup.of (.inl a)))) := by
      intro a
      dsimp only [ιArc]
      rw [amalgLift_inl, amalgLift_inl]
      rw [MulEquiv.coe_toMonoidHom]
      exact arcEquivSucc_of_lt P p m hm0 ⟨0, by omega⟩ (by omega) (P.β p a)
    refine Function.Injective.of_comp (f := eSucc.toMonoidHom) ?_
    apply amalg_injective_of_maps (P.γ p) (P.γ (finShift p (m + 1))) αLast βLast
      (P.γ_inj p) (P.γ_inj _) hα hβ
      (eSucc.toMonoidHom.comp (ιArc P p (m + 1) (by omega)))
      (arcLeftEdge P p m hm0) (P.α (finShift p (m + 1)))
    · intro a
      rw [MonoidHom.coe_comp, Function.comp_apply, hmap a]
      dsimp only [ιArc]
      rw [amalgLift_inl]
    · intro b
      rw [MonoidHom.coe_comp, Function.comp_apply]
      dsimp only [ιArc]
      rw [amalgLift_inr, MulEquiv.coe_toMonoidHom]
      have harg :
          arcRightEdge P p (m + 1) (by omega) b =
            PresentedGroup.of ⟨⟨m + 1 - 1, by omega⟩,
              cast (congrArg G (congrArg (finShift p)
                (Nat.sub_add_cancel (by omega : 0 < m + 1)).symm))
                (P.α (finShift p (m + 1)) b)⟩ := rfl
      have hs : eSucc (PresentedGroup.of (rels := arcRels P p (m + 1)) ⟨⟨m + 1 - 1, by omega⟩,
          cast (congrArg G (congrArg (finShift p)
            (Nat.sub_add_cancel (by omega : 0 < m + 1)).symm))
            (P.α (finShift p (m + 1)) b)⟩) =
          PresentedGroup.of (.inr (P.α (finShift p (m + 1)) b)) := by
        rw [arcEquivSucc_of_eq P p m hm0 ⟨m + 1 - 1, by omega⟩ (by change ¬ m + 1 - 1 < m; omega)]
        rw [cast_cast_G
          (congrArg (finShift p) (Nat.sub_add_cancel (by omega : 0 < m + 1)).symm)
          (congrArg (finShift p) (by omega : m + 1 - 1 + 1 = m + 1)), cast_eq]
      rw [harg, hs]
    · intro a ha e he
      have heq : ιArc P p m hm0 (PresentedGroup.of (.inl a)) =
          ιArc P p m hm0 (PresentedGroup.of (.inr e)) := by
        simp only [ιArc, amalgLift_inl, amalgLift_inr]
        exact he.symm
      have heq' := ih heq
      obtain ⟨ιA, ιB, hιA, hιB, _, _, hinter, _⟩ :=
        amalg_part1 (P.γ p) (P.γ (finShift p m)) (P.γ_inj p) (P.γ_inj _)
      rw [← hιA, ← hιB] at heq'
      obtain ⟨x, hx, _⟩ := hinter a e heq'
      exact ha x hx
    · intro b hb e he
      have he' : P.β (finShift p m) e =
          P.α (finNext (finShift p m))
            (cast (congrArg E (finNext_finShift p m).symm) b) := by
        have h1 := congr_arg (cast (congrArg G (finNext_finShift p m).symm)) he.symm
        change cast (congrArg G (finNext_finShift p m).symm) (P.α (finShift p (m + 1)) b) =
          cast (congrArg G (finNext_finShift p m).symm)
            (cast (congrArg G (finNext_finShift p m)) (P.β (finShift p m) e)) at h1
        rw [cast_cast_G (finNext_finShift p m) (finNext_finShift p m).symm, cast_eq] at h1
        rw [← h1]
        exact eq_of_heq ((cast_heq _ _).trans (heq_Pα P (finNext_finShift p m).symm b))
      obtain ⟨x, _, hx⟩ := P.inter (finShift p m) e _ he'
      apply hb x
      exact eq_of_heq ((heq_Pγ P (finNext_finShift p m) x).symm.trans
        ((heq_of_eq hx).trans (cast_heq _ _)))
    · intro c₁ c₂ hceq
      have hL := hmap (P.γ p c₁)
      have hR := hmap (P.γ p c₂)
      change eSucc.toMonoidHom (ιArc P p (m + 1) (by omega) _) =
        eSucc.toMonoidHom (ιArc P p (m + 1) (by omega) _) at hceq
      rw [hL, hR] at hceq
      obtain ⟨ιA, _, hιA, _, hιA_inj, _, _, _⟩ := amalg_part1 αLast βLast hα hβ
      rw [← hιA, ← hιA] at hceq
      have h1 := ih (hιA_inj hceq)
      obtain ⟨ιA0, _, hιA0, _, hιA0_inj, _, _, _⟩ :=
        amalg_part1 (P.γ p) (P.γ (finShift p m)) (P.γ_inj p) (P.γ_inj _)
      rw [← hιA0, ← hιA0] at h1
      exact P.γ_inj p (hιA0_inj h1)

/-! ### Part 2: Splitting the PolygonFundGroup -/

def splitEquiv {n : ℕ} (p : Fin n) (r : ℕ) (hr : r < n) (hn : 0 < n) :
    Fin r ⊕ Fin (n - r) ≃ Fin n where
  toFun
    | .inl j => finShift p (j.1 + 1)
    | .inr k => finShift (finShift p r) (k.1 + 1)
  invFun i :=
    let d := (i.1 + n - p.1) % n
    let d' := if d = 0 then n else d
    if hd : d' ≤ r then
      .inl ⟨d' - 1, by
        have : 0 < d' := by dsimp [d']; split_ifs <;> omega
        omega⟩
    else
      .inr ⟨d' - r - 1, by
        have : d' ≤ n := by
          dsimp [d']; split_ifs
          · exact le_refl n
          · exact Nat.le_of_lt (Nat.mod_lt _ hn)
        omega⟩
  left_inv s := by
    cases s with
    | inl j =>
      have hd : ((p.1 + (j.1 + 1)) % n + n - p.1) % n = j.1 + 1 := by
        have hlt : j.1 + 1 < n := by omega
        by_cases hsum : p.1 + (j.1 + 1) < n
        · rw [Nat.mod_eq_of_lt hsum]
          have : p.1 + (j.1 + 1) + n - p.1 = n + (j.1 + 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        · have hge : n ≤ p.1 + (j.1 + 1) := by omega
          have hsub : p.1 + (j.1 + 1) - n < n := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
          have : p.1 + (j.1 + 1) - n + n - p.1 = j.1 + 1 := by omega
          rw [this, Nat.mod_eq_of_lt hlt]
      dsimp only [finShift]
      split_ifs with h0 hle <;> try (exfalso; omega)
      congr 1; exact Fin.ext (by dsimp; omega)
    | inr k =>
      have hd : (((p.1 + r) % n + (k.1 + 1)) % n + n - p.1) % n = (r + (k.1 + 1)) % n := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
        by_cases h1 : p.1 + (r + (k.1 + 1)) < n
        · rw [Nat.mod_eq_of_lt h1]
          have : p.1 + (r + (k.1 + 1)) + n - p.1 = n + (r + (k.1 + 1)) := by omega
          rw [this, Nat.add_mod_left]
        · have hge1 : n ≤ p.1 + (r + (k.1 + 1)) := by omega
          by_cases h2 : p.1 + (r + (k.1 + 1)) < 2 * n
          · have hsub : p.1 + (r + (k.1 + 1)) - n < n := by omega
            rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub]
            have : p.1 + (r + (k.1 + 1)) - n + n - p.1 = r + (k.1 + 1) := by omega
            rw [this]
          · have hge2 : n ≤ p.1 + (r + (k.1 + 1)) - n := by omega
            have hsub2 : p.1 + (r + (k.1 + 1)) - n - n < n := by omega
            rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub2]
            have : p.1 + (r + (k.1 + 1)) - n - n + n - p.1 = r + (k.1 + 1) - n := by omega
            rw [this, ← Nat.mod_eq_sub_mod (by omega)]
      dsimp only [finShift]
      by_cases hkn : r + (k.1 + 1) = n
      · have hd0 : (((p.1 + r) % n + (k.1 + 1)) % n + n - p.1) % n = 0 := by
          rw [hd, hkn, Nat.mod_self]
        split_ifs with h0 <;> try (exfalso; omega)
        congr 1; exact Fin.ext (by dsimp; omega)
      · have hlt : r + (k.1 + 1) < n := by omega
        have hdval : (((p.1 + r) % n + (k.1 + 1)) % n + n - p.1) % n = r + (k.1 + 1) := by
          rw [hd, Nat.mod_eq_of_lt hlt]
        split_ifs with h0 <;> try (exfalso; omega)
        congr 1; exact Fin.ext (by dsimp; omega)
  right_inv i := by
    dsimp only
    set d := (i.1 + n - p.1) % n
    have hmod : (p.1 + d) % n = i.1 := by
      have hd_eq : d = (i.1 + n - p.1) % n := rfl
      rw [hd_eq, Nat.add_mod_mod]
      have : p.1 + (i.1 + n - p.1) = n + i.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
    split_ifs with h0 hd
    · exfalso; omega
    · ext; dsimp only [finShift]
      rw [Nat.mod_add_mod, Nat.add_assoc, show r + (n - r - 1 + 1) = n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt p.2]
      have h0' : d = 0 := h0
      rw [h0', add_zero, Nat.mod_eq_of_lt p.2] at hmod
      exact hmod
    · ext; dsimp only [finShift]
      have hdpos : 0 < d := Nat.pos_of_ne_zero h0
      rw [show d - 1 + 1 = d by omega]
      exact hmod
    · ext; dsimp only [finShift]
      rw [Nat.mod_add_mod, Nat.add_assoc, show r + (d - r - 1 + 1) = d by omega]
      exact hmod

lemma polyEdgeRel {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (i : Fin n) (e : E i) :
    PresentedGroup.of (rels := polygonRels P) ⟨i, P.α i e⟩ =
      PresentedGroup.of ⟨finNext i, P.β i e⟩ := by
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  exact Or.inr ⟨i, e, rfl⟩

def toPolyL {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) :
    ArcFundGroup P p r →* PolygonFundGroup P :=
  arcLift P p r
    (fun j =>
      { toFun := fun g => PresentedGroup.of ⟨finShift p (j.1 + 1), g⟩
        map_one' := by
          have hmul :
              PresentedGroup.of (rels := polygonRels P) ⟨finShift p (j.1 + 1), (1 : G _)⟩ *
                PresentedGroup.of ⟨finShift p (j.1 + 1), 1⟩ =
              PresentedGroup.of ⟨finShift p (j.1 + 1), 1 * 1⟩ := by
            apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
            refine Or.inl ⟨finShift p (j.1 + 1), 1, 1, ?_⟩
            simp [mul_assoc]
          rw [one_mul] at hmul
          exact mul_left_cancel (hmul.trans (mul_one _).symm)
        map_mul' := fun g₁ g₂ => by
          symm
          apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
          refine Or.inl ⟨finShift p (j.1 + 1), g₁, g₂, ?_⟩
          simp [mul_assoc] })
    (fun j hj e => by
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      exact (polyEdgeRel P (finShift p (j.1 + 1)) e).trans
        (presented_sigma_eq (finNext_finShift p (j.1 + 1)).symm (cast_heq _ _)).symm)

@[simp]
lemma toPolyL_of {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ)
    (j : Fin r) (g : G (finShift p (j.1 + 1))) :
    toPolyL P p r (PresentedGroup.of ⟨j, g⟩) =
      PresentedGroup.of ⟨finShift p (j.1 + 1), g⟩ :=
  arcLift_of _ _ _ _ _ j g

def polyLift {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) {K : Type} [Group K]
    (f : ∀ i : Fin n, G i →* K)
    (hf : ∀ (i : Fin n) (e : E i), f i (P.α i e) = f (finNext i) (P.β i e)) :
    PolygonFundGroup P →* K :=
  PresentedGroup.toGroup (f := fun s => f s.1 s.2) <| by
    intro r hr
    rcases hr with ⟨i, g₁, g₂, rfl⟩ | ⟨i, e, rfl⟩
    · simp [map_mul]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hf i e, mul_inv_cancel]

@[simp]
lemma polyLift_of {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) {K : Type} [Group K]
    (f : ∀ i : Fin n, G i →* K)
    (hf : ∀ (i : Fin n) (e : E i), f i (P.α i e) = f (finNext i) (P.β i e))
    (i : Fin n) (g : G i) :
    polyLift P f hf (PresentedGroup.of ⟨i, g⟩) = f i g :=
  PresentedGroup.toGroup.of _

lemma poly_part2 {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ)
    (hn : 4 ≤ n) (hr1 : 2 ≤ r) (hr2 : r + 2 ≤ n) :
    let q := finShift p r
    let C := AmalgProd (E p) (E q) F (P.γ p) (P.γ q)
    let L := ArcFundGroup P p r
    let R := ArcFundGroup P q (n - r)
    ∃ (ιL : C →* L) (ιR : C →* R)
      (toPolyL_hom : L →* PolygonFundGroup P) (toPolyR_hom : R →* PolygonFundGroup P)
      (e : PolygonFundGroup P ≃* AmalgProd L R C ιL ιR),
      (∀ a : E p,
        ιL (PresentedGroup.of (.inl a)) =
          PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩) ∧
      (∀ b : E q,
        ιL (PresentedGroup.of (.inr b)) =
          PresentedGroup.of ⟨⟨r - 1, by omega⟩,
            cast (congrArg G (by
              ext
              simp only [q, finShift]
              have : r - 1 + 1 = r := by omega
              rw [this])) (P.α q b)⟩) ∧
      (∀ a : E p,
        ιR (PresentedGroup.of (.inl a)) =
          PresentedGroup.of ⟨⟨n - r - 1, by omega⟩,
            cast (congrArg G (by
              ext
              simp only [q, finShift]
              rw [Nat.mod_add_mod, Nat.add_assoc]
              have : r + (n - r - 1 + 1) = n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2])) (P.α p a)⟩) ∧
      (∀ b : E q,
        ιR (PresentedGroup.of (.inr b)) =
          PresentedGroup.of ⟨⟨0, by omega⟩, P.β q b⟩) ∧
      Function.Injective ιL ∧
      Function.Injective ιR ∧
      Function.Injective toPolyL_hom ∧
      Function.Injective toPolyR_hom ∧
      (∀ x : L, e (toPolyL_hom x) = PresentedGroup.of (.inl x)) ∧
      (∀ y : R, e (toPolyR_hom y) = PresentedGroup.of (.inr y)) ∧
      (∀ (i : Fin n),
        Function.Injective (fun g : G i =>
          PresentedGroup.of (rels := polygonRels P) ⟨i, g⟩)) := by
  intro q C L R
  let ιL : C →* L := ιArc P p r (by omega)
  have hqp : finShift q (n - r) = p := by
    rw [finShift_add]
    have : r + (n - r) = n := by omega
    rw [this, finShift_n]
  let swapFwd : C →* AmalgProd (E q) (E (finShift q (n - r))) F (P.γ q) (P.γ (finShift q (n - r))) :=
    amalgLift
      ((amalgInr (P.γ q) (P.γ (finShift q (n - r)))).comp (castGHom hqp.symm))
      (amalgInl (P.γ q) (P.γ (finShift q (n - r))))
      (by
        ext x
        simp only [MonoidHom.coe_comp, Function.comp_apply]
        dsimp only [amalgInr, amalgInl, castGHom, MonoidHom.coe_mk, OneHom.coe_mk]
        have heq : P.γ (finShift q (n - r)) x = cast (congrArg E hqp.symm) (P.γ p x) := by
          apply eq_of_heq
          exact (heq_Pγ P hqp.symm x).symm.trans (cast_heq _ _).symm
        rw [← heq]
        have hc := DFunLike.congr_fun
          (amalgInl_comp_eq_amalgInr_comp (P.γ q) (P.γ (finShift q (n - r)))) x
        simp only [MonoidHom.coe_comp, Function.comp_apply, amalgInl, amalgInr,
          MonoidHom.coe_mk, OneHom.coe_mk] at hc
        exact hc.symm)
  let swapBwd : AmalgProd (E q) (E (finShift q (n - r))) F (P.γ q) (P.γ (finShift q (n - r))) →* C :=
    amalgLift
      (amalgInr (P.γ p) (P.γ q))
      ((amalgInl (P.γ p) (P.γ q)).comp (castGHom hqp))
      (by
        ext x
        simp only [MonoidHom.coe_comp, Function.comp_apply]
        dsimp only [amalgInr, amalgInl, castGHom, MonoidHom.coe_mk, OneHom.coe_mk]
        have heq : P.γ p x = cast (congrArg E hqp) (P.γ (finShift q (n - r)) x) := by
          apply eq_of_heq
          exact (heq_Pγ P hqp x).symm.trans (cast_heq _ _).symm
        rw [← heq]
        have hc := DFunLike.congr_fun (amalgInl_comp_eq_amalgInr_comp (P.γ p) (P.γ q)) x
        simp only [MonoidHom.coe_comp, Function.comp_apply, amalgInl, amalgInr,
          MonoidHom.coe_mk, OneHom.coe_mk] at hc
        exact hc.symm)
  let swapC : C ≃* AmalgProd (E q) (E (finShift q (n - r))) F (P.γ q) (P.γ (finShift q (n - r))) :=
    MonoidHom.toMulEquiv swapFwd swapBwd
      (amalg_hom_ext
        (fun a => by
          change swapBwd (swapFwd (PresentedGroup.of (.inl a))) = _
          have h1 : swapFwd (PresentedGroup.of (.inl a)) =
              PresentedGroup.of (.inr (cast (congrArg E hqp.symm) a)) :=
            amalgLift_inl _ _ _ a
          have h2 : swapBwd (PresentedGroup.of (.inr (cast (congrArg E hqp.symm) a))) =
              PresentedGroup.of (.inl (cast (congrArg E hqp) (cast (congrArg E hqp.symm) a))) :=
            amalgLift_inr _ _ _ _
          rw [h1, h2, cast_cast_G hqp.symm hqp]
          rfl)
        (fun b => by
          change swapBwd (swapFwd (PresentedGroup.of (.inr b))) = _
          have h1 : swapFwd (PresentedGroup.of (.inr b)) = PresentedGroup.of (.inl b) :=
            amalgLift_inr _ _ _ b
          have h2 : swapBwd (PresentedGroup.of (.inl b)) = PresentedGroup.of (.inr b) :=
            amalgLift_inl _ _ _ b
          exact (congr_arg swapBwd h1).trans h2))
      (amalg_hom_ext
        (fun b => by
          change swapFwd (swapBwd (PresentedGroup.of (.inl b))) = _
          have h1 : swapBwd (PresentedGroup.of (.inl b)) = PresentedGroup.of (.inr b) :=
            amalgLift_inl _ _ _ b
          have h2 : swapFwd (PresentedGroup.of (.inr b)) = PresentedGroup.of (.inl b) :=
            amalgLift_inr _ _ _ b
          exact (congr_arg swapFwd h1).trans h2)
        (fun a => by
          change swapFwd (swapBwd (PresentedGroup.of (.inr a))) = _
          have h1 : swapBwd (PresentedGroup.of (.inr a)) =
              PresentedGroup.of (.inl (cast (congrArg E hqp) a)) :=
            amalgLift_inr _ _ _ a
          have h2 : swapFwd (PresentedGroup.of (.inl (cast (congrArg E hqp) a))) =
              PresentedGroup.of (.inr (cast (congrArg E hqp.symm) (cast (congrArg E hqp) a))) :=
            amalgLift_inl _ _ _ _
          rw [h1, h2, cast_cast_G hqp hqp.symm]
          rfl))
  let ιR : C →* R := (ιArc P q (n - r) (by omega)).comp swapC.toMonoidHom
  have hιL_inl : ∀ a : E p,
      ιL (PresentedGroup.of (.inl a)) =
        PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩ := by
    intro a
    dsimp only [ιL, ιArc]
    rw [amalgLift_inl]
    rfl
  have hιL_inr : ∀ b : E q,
      ιL (PresentedGroup.of (.inr b)) =
        PresentedGroup.of ⟨⟨r - 1, by omega⟩,
          cast (congrArg G (by
            ext
            simp only [q, finShift]
            have : r - 1 + 1 = r := by omega
            rw [this])) (P.α q b)⟩ := by
    intro b
    dsimp only [ιL, ιArc]
    rw [amalgLift_inr]
    rfl
  have hιR_inl : ∀ a : E p,
      ιR (PresentedGroup.of (.inl a)) =
        PresentedGroup.of ⟨⟨n - r - 1, by omega⟩,
          cast (congrArg G (by
            ext
            simp only [q, finShift]
            rw [Nat.mod_add_mod, Nat.add_assoc]
            have : r + (n - r - 1 + 1) = n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2])) (P.α p a)⟩ := by
    intro a
    have h1 : swapC (PresentedGroup.of (.inl a)) =
        PresentedGroup.of (.inr (cast (congrArg E hqp.symm) a)) := by
      change swapFwd (PresentedGroup.of (.inl a)) = _
      dsimp only [swapFwd]
      exact amalgLift_inl _ _ _ a
    change ιArc P q (n - r) (by omega) (swapC (PresentedGroup.of (.inl a))) = _
    rw [h1]
    dsimp only [ιArc]
    rw [amalgLift_inr]
    change PresentedGroup.of (rels := arcRels P q (n - r)) ⟨⟨n - r - 1, by omega⟩,
        cast (congrArg G (congrArg (finShift q) (Nat.sub_add_cancel (by omega : 0 < n - r)).symm))
          (P.α (finShift q (n - r)) (cast (congrArg E hqp.symm) a))⟩ = _
    apply presented_sigma_eq rfl
    exact (cast_heq _ _).trans ((heq_Pα P hqp.symm a).symm.trans (cast_heq _ _).symm)
  have hιR_inr : ∀ b : E q,
      ιR (PresentedGroup.of (.inr b)) =
        PresentedGroup.of ⟨⟨0, by omega⟩, P.β q b⟩ := by
    intro b
    have h1 : swapC (PresentedGroup.of (.inr b)) = PresentedGroup.of (.inl b) := by
      change swapFwd (PresentedGroup.of (.inr b)) = _
      dsimp only [swapFwd]
      exact amalgLift_inr _ _ _ b
    change ιArc P q (n - r) (by omega) (swapC (PresentedGroup.of (.inr b))) = _
    rw [h1]
    dsimp only [ιArc]
    rw [amalgLift_inl]
    rfl
  have hιL_inj : Function.Injective ιL := ιArc_injective P p r hr1
  have hιR_inj : Function.Injective ιR := by
    dsimp only [ιR]
    rw [MonoidHom.coe_comp]
    exact Function.Injective.comp (ιArc_injective P q (n - r) (by omega)) swapC.injective
  let toPolyL_hom : L →* PolygonFundGroup P := toPolyL P p r
  let toPolyR_hom : R →* PolygonFundGroup P := toPolyL P q (n - r)
  let eqv := splitEquiv p r (by omega) (by omega)
  let fSplit : ∀ s : Fin r ⊕ Fin (n - r), G (eqv s) →* AmalgProd L R C ιL ιR
    | .inl j => (amalgInl ιL ιR).comp (arcVertexHom P p r j)
    | .inr k => (amalgInr ιL ιR).comp (arcVertexHom P q (n - r) k)
  let fPoly : ∀ i : Fin n, G i →* AmalgProd L R C ιL ιR :=
    fun i => (fSplit (eqv.symm i)).comp (castGHom (eqv.apply_symm_apply i).symm)
  have hfSplit_at : ∀ (s : Fin r ⊕ Fin (n - r)) (g : G (eqv s)),
      fPoly (eqv s) g = fSplit s g := by
    intro s g
    exact equiv_cast_hom_apply eqv fSplit s g
  have hfPoly_edge : ∀ (i : Fin n) (e : E i),
      fPoly i (P.α i e) = fPoly (finNext i) (P.β i e) := by
    intro i e
    obtain ⟨s, rfl⟩ : ∃ s, eqv s = i := ⟨eqv.symm i, eqv.apply_symm_apply i⟩
    rw [hfSplit_at s (P.α (eqv s) e)]
    cases s with
    | inl j =>
      by_cases hj : j.1 + 1 < r
      · have hnext : finNext (eqv (.inl j)) = eqv (.inl ⟨j.1 + 1, hj⟩) :=
          finNext_finShift p (j.1 + 1)
        have hcast :
            fPoly (finNext (eqv (.inl j))) (P.β (eqv (.inl j)) e) =
              fSplit (.inl ⟨j.1 + 1, hj⟩)
                (cast (congrArg G hnext) (P.β (eqv (.inl j)) e)) := by
          rw [← hfSplit_at (.inl ⟨j.1 + 1, hj⟩)]
          exact (apply_cast_sigma hnext (fun i => fPoly i) (P.β (eqv (.inl j)) e)).symm
        rw [hcast]
        change PresentedGroup.of (rels := amalgRels L R C ιL ιR)
            (Sum.inl (PresentedGroup.of (rels := arcRels P p r) ⟨j, P.α (finShift p (j.1 + 1)) e⟩)) =
          PresentedGroup.of (rels := amalgRels L R C ιL ιR)
            (Sum.inl (PresentedGroup.of (rels := arcRels P p r) ⟨⟨j.1 + 1, hj⟩,
              cast (congrArg G (finNext_finShift p (j.1 + 1))) (P.β (finShift p (j.1 + 1)) e)⟩))
        rw [arcEdgeRel P p r j hj e]
      · have hjr : j.1 + 1 = r := by omega
        have heqvq : eqv (.inl j) = q := by
          simp only [eqv, splitEquiv, Equiv.coe_fn_mk, q, hjr]
        have hnext : finNext (eqv (.inl j)) = eqv (.inr ⟨0, by omega⟩) := by
          rw [heqvq, ← finShift_zero q]
          exact finNext_finShift q 0
        have hcast :
            fPoly (finNext (eqv (.inl j))) (P.β (eqv (.inl j)) e) =
              fSplit (.inr ⟨0, by omega⟩)
                (cast (congrArg G hnext) (P.β (eqv (.inl j)) e)) := by
          rw [← hfSplit_at (.inr ⟨0, by omega⟩)]
          exact (apply_cast_sigma hnext (fun i => fPoly i) _).symm
        rw [hcast]
        have hL :
            fSplit (.inl j) (P.α (eqv (.inl j)) e) =
              PresentedGroup.of (.inl (ιL (PresentedGroup.of (.inr (cast (congrArg E heqvq) e))))) := by
          rw [hιL_inr]
          apply congrArg (fun x => PresentedGroup.of (rels := amalgRels L R C ιL ιR) (.inl x))
          apply presented_sigma_eq (Fin.ext (by dsimp; omega))
          exact (heq_Pα P heqvq e).trans (cast_heq _ _).symm
        have hR :
            fSplit (.inr ⟨0, by omega⟩)
                (cast (congrArg G hnext) (P.β (eqv (.inl j)) e)) =
              PresentedGroup.of (.inr (ιR (PresentedGroup.of (.inr (cast (congrArg E heqvq) e))))) := by
          rw [hιR_inr]
          apply congrArg (fun x => PresentedGroup.of (rels := amalgRels L R C ιL ιR) (.inr x))
          apply presented_sigma_eq rfl
          exact (cast_heq _ _).trans (heq_Pβ P heqvq e)
        rw [hL, hR]
        exact DFunLike.congr_fun (amalgInl_comp_eq_amalgInr_comp ιL ιR) _
    | inr k =>
      by_cases hk : k.1 + 1 < n - r
      · have hnext : finNext (eqv (.inr k)) = eqv (.inr ⟨k.1 + 1, hk⟩) :=
          finNext_finShift q (k.1 + 1)
        have hcast :
            fPoly (finNext (eqv (.inr k))) (P.β (eqv (.inr k)) e) =
              fSplit (.inr ⟨k.1 + 1, hk⟩)
                (cast (congrArg G hnext) (P.β (eqv (.inr k)) e)) := by
          rw [← hfSplit_at (.inr ⟨k.1 + 1, hk⟩)]
          exact (apply_cast_sigma hnext (fun i => fPoly i) _).symm
        rw [hcast]
        change PresentedGroup.of (rels := amalgRels L R C ιL ιR)
            (Sum.inr (PresentedGroup.of (rels := arcRels P q (n - r)) ⟨k, P.α (finShift q (k.1 + 1)) e⟩)) =
          PresentedGroup.of (rels := amalgRels L R C ιL ιR)
            (Sum.inr (PresentedGroup.of (rels := arcRels P q (n - r)) ⟨⟨k.1 + 1, hk⟩,
              cast (congrArg G (finNext_finShift q (k.1 + 1))) (P.β (finShift q (k.1 + 1)) e)⟩))
        rw [arcEdgeRel P q (n - r) k hk e]
      · have hknr : k.1 + 1 = n - r := by omega
        have heqvp : eqv (.inr k) = p := by
          simp only [eqv, splitEquiv, Equiv.coe_fn_mk, hknr]
          exact hqp
        have hnext : finNext (eqv (.inr k)) = eqv (.inl ⟨0, by omega⟩) := by
          rw [heqvp, ← finShift_zero p]
          exact finNext_finShift p 0
        have hcast :
            fPoly (finNext (eqv (.inr k))) (P.β (eqv (.inr k)) e) =
              fSplit (.inl ⟨0, by omega⟩)
                (cast (congrArg G hnext) (P.β (eqv (.inr k)) e)) := by
          rw [← hfSplit_at (.inl ⟨0, by omega⟩)]
          exact (apply_cast_sigma hnext (fun i => fPoly i) _).symm
        rw [hcast]
        have hL :
            fSplit (.inr k) (P.α (eqv (.inr k)) e) =
              PresentedGroup.of (.inr (ιR (PresentedGroup.of (.inl (cast (congrArg E heqvp) e))))) := by
          rw [hιR_inl]
          apply congrArg (fun x => PresentedGroup.of (rels := amalgRels L R C ιL ιR) (.inr x))
          apply presented_sigma_eq (Fin.ext (by dsimp; omega))
          exact (heq_Pα P heqvp e).trans (cast_heq _ _).symm
        have hR :
            fSplit (.inl ⟨0, by omega⟩)
                (cast (congrArg G hnext) (P.β (eqv (.inr k)) e)) =
              PresentedGroup.of (.inl (ιL (PresentedGroup.of (.inl (cast (congrArg E heqvp) e))))) := by
          rw [hιL_inl]
          apply congrArg (fun x => PresentedGroup.of (rels := amalgRels L R C ιL ιR) (.inl x))
          apply presented_sigma_eq rfl
          exact (cast_heq _ _).trans (heq_Pβ P heqvp e)
        rw [hL, hR]
        exact (DFunLike.congr_fun (amalgInl_comp_eq_amalgInr_comp ιL ιR) _).symm
  let toAmalg : PolygonFundGroup P →* AmalgProd L R C ιL ιR := polyLift P fPoly hfPoly_edge
  let fromAmalg : AmalgProd L R C ιL ιR →* PolygonFundGroup P :=
    amalgLift toPolyL_hom toPolyR_hom <| by
      apply amalg_hom_ext
      · intro a
        rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
          hιL_inl, hιR_inl]
        dsimp only [toPolyL_hom, toPolyR_hom]
        have hL0 := toPolyL_of P p r ⟨0, by omega⟩ (P.β p a)
        have hR0 := toPolyL_of P q (n - r) ⟨n - r - 1, by omega⟩
          (cast (congrArg G (by
            ext
            simp only [q, finShift]
            rw [Nat.mod_add_mod, Nat.add_assoc]
            have : r + (n - r - 1 + 1) = n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2])) (P.α p a))
        refine hL0.trans (Eq.trans ?_ hR0.symm)
        have h1 : finShift p ((⟨0, by omega⟩ : Fin r).1 + 1) = finNext p := by
          dsimp
          rw [← finShift_zero p, finNext_finShift]
          exact finShift_add p 0 1
        have hL1 : PresentedGroup.of (rels := polygonRels P)
              ⟨finShift p ((⟨0, by omega⟩ : Fin r).1 + 1), P.β p a⟩ =
            PresentedGroup.of ⟨finNext p, P.β p a⟩ :=
          presented_sigma_eq h1 HEq.rfl
        have hidx : finShift q ((⟨n - r - 1, by omega⟩ : Fin (n - r)).1 + 1) = p := by
          dsimp
          rw [show n - r - 1 + 1 = n - r by omega, hqp]
        have hR1 :
            PresentedGroup.of (rels := polygonRels P)
                ⟨finShift q ((⟨n - r - 1, by omega⟩ : Fin (n - r)).1 + 1),
                  cast (congrArg G (by
                    ext
                    simp only [q, finShift]
                    rw [Nat.mod_add_mod, Nat.add_assoc]
                    have : r + (n - r - 1 + 1) = n := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2])) (P.α p a)⟩ =
              PresentedGroup.of ⟨p, P.α p a⟩ :=
          presented_sigma_eq hidx (cast_heq _ _)
        rw [hL1, hR1, polyEdgeRel P p a]
      · intro b
        rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
          hιL_inr, hιR_inr]
        dsimp only [toPolyL_hom, toPolyR_hom]
        have hL0 := toPolyL_of P p r ⟨r - 1, by omega⟩
          (cast (congrArg G (by
            ext
            simp only [q, finShift]
            have : r - 1 + 1 = r := by omega
            rw [this])) (P.α q b))
        have hR0 := toPolyL_of P q (n - r) ⟨0, by omega⟩ (P.β q b)
        refine hL0.trans (Eq.trans ?_ hR0.symm)
        have hL1 :
            PresentedGroup.of (rels := polygonRels P)
                ⟨finShift p ((⟨r - 1, by omega⟩ : Fin r).1 + 1),
                  cast (congrArg G (by
                    ext
                    simp only [q, finShift]
                    have : r - 1 + 1 = r := by omega
                    rw [this])) (P.α q b)⟩ =
              PresentedGroup.of ⟨q, P.α q b⟩ :=
          presented_sigma_eq (congrArg (finShift p) (by dsimp; omega)) (cast_heq _ _)
        have h1 : finShift q ((⟨0, by omega⟩ : Fin (n - r)).1 + 1) = finNext q := by
          dsimp
          rw [← finShift_zero q, finNext_finShift]
          exact finShift_add q 0 1
        have hR1 : PresentedGroup.of (rels := polygonRels P)
              ⟨finShift q ((⟨0, by omega⟩ : Fin (n - r)).1 + 1), P.β q b⟩ =
            PresentedGroup.of ⟨finNext q, P.β q b⟩ :=
          presented_sigma_eq h1 HEq.rfl
        rw [hL1, hR1, polyEdgeRel P q b]
  have hL_comp : toAmalg.comp toPolyL_hom = amalgInl ιL ιR := by
    apply PresentedGroup.ext
    rintro ⟨j, g⟩
    rw [MonoidHom.coe_comp, Function.comp_apply]
    change toAmalg (toPolyL P p r (PresentedGroup.of ⟨j, g⟩)) = _
    rw [toPolyL, arcLift_of]
    change polyLift P fPoly hfPoly_edge (PresentedGroup.of ⟨finShift p (j.1 + 1), g⟩) = _
    rw [polyLift_of]
    change fPoly (eqv (.inl j)) g = fSplit (.inl j) g
    exact hfSplit_at (.inl j) g
  have hR_comp : toAmalg.comp toPolyR_hom = amalgInr ιL ιR := by
    apply PresentedGroup.ext
    rintro ⟨k, g⟩
    rw [MonoidHom.coe_comp, Function.comp_apply]
    change toAmalg (toPolyL P q (n - r) (PresentedGroup.of ⟨k, g⟩)) = _
    rw [toPolyL, arcLift_of]
    change polyLift P fPoly hfPoly_edge (PresentedGroup.of ⟨finShift q (k.1 + 1), g⟩) = _
    rw [polyLift_of]
    change fPoly (eqv (.inr k)) g = fSplit (.inr k) g
    exact hfSplit_at (.inr k) g
  have hL_id : ∀ x : L, toAmalg (toPolyL_hom x) = PresentedGroup.of (.inl x) :=
    fun x => DFunLike.congr_fun hL_comp x
  have hR_id : ∀ y : R, toAmalg (toPolyR_hom y) = PresentedGroup.of (.inr y) :=
    fun y => DFunLike.congr_fun hR_comp y
  let e : PolygonFundGroup P ≃* AmalgProd L R C ιL ιR :=
    MonoidHom.toMulEquiv toAmalg fromAmalg
      (PresentedGroup.ext fun ⟨i, g⟩ => by
        obtain ⟨s, rfl⟩ : ∃ s, eqv s = i := ⟨eqv.symm i, eqv.apply_symm_apply i⟩
        rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply]
        change fromAmalg (polyLift P fPoly hfPoly_edge (PresentedGroup.of ⟨eqv s, g⟩)) = _
        rw [polyLift_of, hfSplit_at]
        cases s with
        | inl j =>
          change fromAmalg (PresentedGroup.of (.inl (PresentedGroup.of ⟨j, g⟩))) = _
          dsimp only [fromAmalg]
          exact (amalgLift_inl _ _ _ _).trans (toPolyL_of P p r j g)
        | inr k =>
          change fromAmalg (PresentedGroup.of (.inr (PresentedGroup.of ⟨k, g⟩))) = _
          dsimp only [fromAmalg]
          exact (amalgLift_inr _ _ _ _).trans (toPolyL_of P q (n - r) k g))
      (amalg_hom_ext
        (fun x => by
          rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply]
          dsimp only [fromAmalg]
          rw [amalgLift_inl, hL_id])
        (fun y => by
          rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply]
          dsimp only [fromAmalg]
          rw [amalgLift_inr, hR_id]))
  obtain ⟨ιALR, ιBLR, hιALR, hιBLR, hιALR_inj, hιBLR_inj, _, _⟩ :=
    amalg_part1 ιL ιR hιL_inj hιR_inj
  have htoPolyL_inj : Function.Injective toPolyL_hom :=
    Function.Injective.of_comp (f := e.toMonoidHom) <| by
      have hcomp : ⇑e.toMonoidHom ∘ ⇑toPolyL_hom = ⇑ιALR :=
        funext fun x => (hL_id x).trans (hιALR x).symm
      rw [hcomp]
      exact hιALR_inj
  have htoPolyR_inj : Function.Injective toPolyR_hom :=
    Function.Injective.of_comp (f := e.toMonoidHom) <| by
      have hcomp : ⇑e.toMonoidHom ∘ ⇑toPolyR_hom = ⇑ιBLR :=
        funext fun y => (hR_id y).trans (hιBLR y).symm
      rw [hcomp]
      exact hιBLR_inj
  refine ⟨ιL, ιR, toPolyL_hom, toPolyR_hom, e, hιL_inl, hιL_inr, hιR_inl, hιR_inr,
    hιL_inj, hιR_inj, htoPolyL_inj, htoPolyR_inj, hL_id, hR_id, ?_⟩
  · intro i
    obtain ⟨s, rfl⟩ : ∃ s, eqv s = i := ⟨eqv.symm i, eqv.apply_symm_apply i⟩
    cases s with
    | inl j =>
      have hinj := Function.Injective.comp htoPolyL_inj
        (arcVertex_injective P p r (by omega) j)
      have hfun : (⇑toPolyL_hom ∘ ⇑(arcVertexHom P p r j)) =
          fun g : G (eqv (.inl j)) => PresentedGroup.of (rels := polygonRels P) ⟨eqv (.inl j), g⟩ :=
        funext fun g => toPolyL_of P p r j g
      rwa [hfun] at hinj
    | inr k =>
      have hinj := Function.Injective.comp htoPolyR_inj
        (arcVertex_injective P q (n - r) (by omega) k)
      have hfun : (⇑toPolyR_hom ∘ ⇑(arcVertexHom P q (n - r) k)) =
          fun g : G (eqv (.inr k)) => PresentedGroup.of (rels := polygonRels P) ⟨eqv (.inr k), g⟩ :=
        funext fun g => toPolyL_of P q (n - r) k g
      rwa [hfun] at hinj

/-! ### Part 3: Sharpness at r = 1 -/

lemma part3_counterexample :
    ∃ (G₀ EL ER F : Type) (_ : Group G₀) (_ : Group EL) (_ : Group ER) (_ : Group F)
      (γL : F →* EL) (γR : F →* ER) (βL : EL →* G₀) (αR : ER →* G₀)
      (ψ : AmalgProd EL ER F γL γR →* G₀),
      Function.Injective γL ∧ Function.Injective γR ∧
      Function.Injective βL ∧ Function.Injective αR ∧
      (∀ x : F, βL (γL x) = αR (γR x)) ∧
      (∀ (a : EL) (b : ER), βL a = αR b → ∃ x : F, γL x = a ∧ γR x = b) ∧
      (∀ a : EL, ψ (PresentedGroup.of (.inl a)) = βL a) ∧
      (∀ b : ER, ψ (PresentedGroup.of (.inr b)) = αR b) ∧
      ¬ Function.Injective ψ := by
  let G₀ := Multiplicative ℤ × Multiplicative ℤ
  let EL := Multiplicative ℤ
  let ER := Multiplicative ℤ
  let F := Unit
  let γL : F →* EL := 1
  let γR : F →* ER := 1
  let βL : EL →* G₀ :=
    { toFun := fun a => (a, 1)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext rfl (mul_one 1).symm }
  let αR : ER →* G₀ :=
    { toFun := fun b => (1, b)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext (mul_one 1).symm rfl }
  let ψ : AmalgProd EL ER F γL γR →* G₀ :=
    amalgLift βL αR (MonoidHom.ext fun x => by simp [γL, γR, βL, αR])
  refine ⟨G₀, EL, ER, F, inferInstance, inferInstance, inferInstance, inferInstance,
    γL, γR, βL, αR, ψ, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => amalgLift_inl _ _ _ _, fun _ => amalgLift_inr _ _ _ _, ?_⟩
  · intro x y _; exact Subsingleton.elim x y
  · intro x y _; exact Subsingleton.elim x y
  · intro a₁ a₂ h; exact (Prod.ext_iff.mp h).1
  · intro b₁ b₂ h; exact (Prod.ext_iff.mp h).2
  · intro x; simp [γL, γR, βL, αR]
  · intro a b hab
    obtain ⟨ha, hb⟩ := Prod.ext_iff.mp hab
    exact ⟨(), ha.symm, hb⟩
  · intro hψ
    let s : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    have hs : s ≠ 1 := by
      intro h
      have h0 : (1 : ℤ) = 0 := congr_arg Multiplicative.toAdd h
      omega
    have hsi : s⁻¹ ≠ 1 := inv_ne_one.mpr hs
    let w : List (EL ⊕ ER) := [.inl s, .inr s, .inl s⁻¹, .inr s⁻¹]
    have hwalt : IsAlternating γL γR w := by
      refine ⟨fun _ => hs.symm, fun _ => hs.symm, fun _ => hsi.symm, fun _ => hsi.symm⟩
    obtain ⟨_, _, _, _, _, _, _, hAltNe⟩ :=
      amalg_part1 γL γR
        (fun x y _ => Subsingleton.elim x y)
        (fun x y _ => Subsingleton.elim x y)
    have hxne : evalAmalgWord γL γR w ≠ 1 := hAltNe w (by simp [w]) hwalt
    have hψx : ψ (evalAmalgWord γL γR w) = 1 := by
      rw [evalAmalgWord_map_hom]
      simp only [w, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ψ, amalgLift_inl, amalgLift_inr, βL, αR, MonoidHom.coe_mk, OneHom.coe_mk]
      exact Prod.ext (by change s * (1 * (s⁻¹ * 1)) = 1; simp)
        (by change 1 * (s * (1 * s⁻¹)) = 1; simp)
    exact hxne (hψ (hψx.trans (map_one ψ).symm))

end OMA.P_mo_283655

theorem OMA.solution : type_of% @OMA.S_mo_283655.main :=
  ⟨fun _ _ _ _ _ _ fA fB hfA hfB => OMA.P_mo_283655.amalg_part1 fA fB hfA hfB,
   fun _ _ _ _ _ _ _ P p r hn hr1 hr2 => OMA.P_mo_283655.poly_part2 P p r hn hr1 hr2,
   OMA.P_mo_283655.part3_counterexample⟩
