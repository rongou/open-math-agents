import OMAStatements.S_mo_414787

open FirstOrder Language BoundedFormula
open OMA.S_mo_414787

namespace OMA.P_mo_414787

def proj {L : Language} {I : Type} [Preorder I] (S : DirectedInverseSystem L I) (i : I) :
    (InvLimit S) →[L] (S.obj i) where
  toFun x := x.val i
  map_fun' _ _ := rfl
  map_rel' _ _ h := h i

lemma eventual {I : Type} [Preorder I] [Nonempty I] (p : I → Prop)
    (hd : ∀ i j, i ≤ j → p j → p i) :
    ∃ i, ∀ j, i ≤ j → ((∀ k, p k) ↔ p j) := by
  classical
  by_cases h : ∀ k, p k
  · exact ⟨Classical.choice inferInstance, fun j _ => ⟨fun h => h j, fun _ => h⟩⟩
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hj => ⟨fun h => h j, fun hp => (hi (hd i j hj hp)).elim⟩⟩

lemma atom_eventual {L : Language} {I : Type} [Preorder I] [Nonempty I]
    (S : DirectedInverseSystem L I) {α : Type} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsAtomic) (v : α → InvLimit S) (xs : Fin n → InvLimit S) :
    ∃ i, ∀ j, i ≤ j →
      (φ.Realize v xs ↔ φ.Realize (proj S j ∘ v) (proj S j ∘ xs)) := by
  cases h with
  | equal t₁ t₂ =>
    simp only [realize_bdEqual, ← Sum.comp_elim, HomClass.realize_term]
    let a := t₁.realize (Sum.elim v xs)
    let b := t₂.realize (Sum.elim v xs)
    change ∃ i, ∀ j, i ≤ j → (a = b ↔ a.val j = b.val j)
    have he : (a = b) ↔ ∀ k, a.val k = b.val k := by
      constructor
      · intro hab k
        rw [hab]
      · intro h
        exact Subtype.ext (funext h)
    rw [he]
    apply eventual
    intro i j hij h
    rw [← a.property hij, ← b.property hij, h]
  | rel R ts =>
    simp only [realize_rel, ← Sum.comp_elim, HomClass.realize_term]
    let a := fun k => (ts k).realize (Sum.elim v xs)
    change ∃ i, ∀ j, i ≤ j →
      ((∀ k, Structure.RelMap R (fun l => (a l).val k)) ↔
       Structure.RelMap R (fun l => (a l).val j))
    apply eventual
    intro i j hij h
    have hh := (S.map hij).map_rel R (fun l => (a l).val j) h
    have eq : (S.map hij) ∘ (fun l => (a l).val j) = fun l => (a l).val i :=
      funext fun l => (a l).property hij
    rwa [eq] at hh

lemma qf_eventual {L : Language} {I : Type} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (S : DirectedInverseSystem L I)
    {α : Type} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsQF) (v : α → InvLimit S) (xs : Fin n → InvLimit S) :
    ∃ i, ∀ j, i ≤ j →
      (φ.Realize v xs ↔ φ.Realize (proj S j ∘ v) (proj S j ∘ xs)) := by
  induction h with
  | falsum => exact ⟨Classical.choice inferInstance, fun _ _ => Iff.rfl⟩
  | of_isAtomic h => exact atom_eventual S h v xs
  | imp h₁ h₂ ih₁ ih₂ =>
    obtain ⟨i, hi⟩ := ih₁
    obtain ⟨j, hj⟩ := ih₂
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k, fun l hkl => by
      simp only [realize_imp, hi l (hik.trans hkl), hj l (hjk.trans hkl)]⟩

lemma univ_pres {L : Language} {I : Type} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (S : DirectedInverseSystem L I)
    {α : Type} {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    ∀ (v : α → InvLimit S) (xs : Fin n → InvLimit S),
      (∀ i, φ.Realize (proj S i ∘ v) (proj S i ∘ xs)) → φ.Realize v xs := by
  induction h with
  | of_isQF h =>
    intro v xs hv
    obtain ⟨i, hi⟩ := qf_eventual S h v xs
    exact (hi i le_rfl).mpr (hv i)
  | all h ih =>
    intro v xs hv
    rw [realize_all]
    intro a
    apply ih
    intro i
    rw [Fin.comp_snoc]
    exact (realize_all.mp (hv i)) (proj S i a)

universe u v

def voidLang : Language.{u,v} := ⟨fun _ => PEmpty, fun _ => PEmpty⟩

instance : (voidLang.{u,v}).Structure ℕ where
  funMap f := PEmpty.elim f
  RelMap r := PEmpty.elim r

def collapse : DirectedInverseSystem (voidLang.{u,v}) ℕ where
  obj _ := ℕ
  instStruct _ := inferInstance
  map := fun {i j} _ => {
    toFun := fun x => if i = j then x else 0
    map_fun' := fun f _ => PEmpty.elim f
    map_rel' := fun r _ _ => PEmpty.elim r }
  map_id i := by
    apply Hom.ext
    intro x
    change (if i = i then x else 0) = x
    simp
  map_comp := by
    intro i j k hij hjk
    apply Hom.ext
    intro x
    change (if i = k then x else 0) = (if i = j then (if j = k then x else 0) else 0)
    split_ifs <;> omega

lemma collapse_zero (x : InvLimit (collapse.{u,v})) (i : ℕ) : x.val i = (0 : ℕ) := by
  have h := x.property (Nat.le_succ i)
  change (if i = i + 1 then x.val (i + 1) else (0 : ℕ)) = x.val i at h
  change @Eq ℕ (x.val i) 0
  change @Eq ℕ (if i = i + 1 then x.val (i + 1) else 0) (x.val i) at h
  simpa using h.symm

def neqFormula : (voidLang.{u,v}).BoundedFormula Empty 2 :=
  ((Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))).not

end OMA.P_mo_414787

open OMA.P_mo_414787

theorem OMA.solution : type_of% @OMA.S_mo_414787.main := by
  constructor
  · intro L I _ _ _ S φ h hf
    change BoundedFormula.Realize φ (default : Empty → InvLimit S) (default : Fin 0 → InvLimit S)
    apply univ_pres S h
    intro i
    have hv := hf i
    change BoundedFormula.Realize φ (default : Empty → S.obj i) (default : Fin 0 → S.obj i) at hv
    convert hv using 2 <;> funext x <;> exact isEmptyElim x
  · refine ⟨voidLang, ℕ, inferInstance, inferInstance, inferInstance, collapse,
      neqFormula.ex.ex, ?_, ?_, ?_, ?_⟩
    · exact .ex (.ex ((IsAtomic.equal _ _).isQF.not.isExistential))
    · refine ⟨⟨fun _ => (0 : ℕ), ?_⟩⟩
      intro i j hij
      change (if i = j then (0 : ℕ) else 0) = 0
      split <;> rfl
    · intro i
      change BoundedFormula.Realize (neqFormula.ex.ex) _ _ 
      rw [realize_ex]
      refine ⟨(0 : ℕ), ?_⟩
      rw [realize_ex]
      refine ⟨(1 : ℕ), ?_⟩
      change (0 : ℕ) ≠ 1
      decide
    · intro h
      change BoundedFormula.Realize (neqFormula.ex.ex) _ _ at h
      rw [realize_ex] at h
      obtain ⟨a, h⟩ := h
      rw [realize_ex] at h
      obtain ⟨b, h⟩ := h
      have eq : a = b := Subtype.ext (funext fun i => (collapse_zero a i).trans (collapse_zero b i).symm)
      subst b
      change a ≠ a at h
      exact h rfl
