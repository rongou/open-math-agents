import OMAStatements.S_mo_426149

/- Crux. For all infinite nondegenerate alternating F₂-spaces M, N, X,
all elementary embeddings f : M → N and g : N → X such that f realizes
types over M, all n : ℕ, and all a : Fin n → X invariant over M along f and g,
for every m : ℕ and b : Fin m → N there exists a₀ : Fin n → M such that
(a, g ∘ b) and (f ∘ a₀, b) have the same linear diagram. That is, for
every coefficient vector in F₂^(n+m), its linear combination vanishes on
the first tuple exactly when it vanishes on the second, and for every two
coefficient vectors the pairings of the corresponding combinations agree. -/

open FirstOrder FirstOrder.Language OMA.S_mo_426149
open scoped BigOperators
universe u w

namespace SymplecticExample

private abbrev K := ZMod 2

private theorem zero_or_one (c : K) : c = 0 ∨ c = 1 := by
  exact Fin.eq_zero_or_eq_succ c |>.elim Or.inl (fun ⟨i, hi⟩ => Or.inr (by fin_cases i; exact hi))

private theorem two_add (c : K) : c + c = 0 := by
  fin_cases c <;> decide

private inductive Fn : ℕ → Type u
  | zero : Fn 0
  | add : Fn 2

private inductive Rel : ℕ → Type u
  | pair : Rel 2

private abbrev Lang : FirstOrder.Language.{u,u} := ⟨Fn.{u}, Rel.{u}⟩

private def zeroV {V : Type w} [Lang.Structure V] : V :=
  Structure.funMap (L := Lang) Fn.zero Fin.elim0

private def addV {V : Type w} [Lang.Structure V] (x y : V) : V :=
  Structure.funMap (L := Lang) Fn.add ![x,y]

private def pairV {V : Type w} [Lang.Structure V] (x y : V) : Prop :=
  Structure.RelMap (L := Lang) Rel.pair ![x,y]

private def structureOf {V : Type w} [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) : Lang.Structure V where
  funMap f xs := match f with
    | .zero => 0
    | .add => xs 0 + xs 1
  RelMap r xs := match r with
    | .pair => B (xs 0) (xs 1) = 1

private def zt {α : Type w} : Lang.Term α := .func Fn.zero Fin.elim0
private def addT {α : Type w} (x y : Lang.Term α) : Lang.Term α := .func Fn.add ![x,y]
private def pt {α : Type w} {n : ℕ} (x y : Lang.Term (α ⊕ Fin n)) :
    Lang.BoundedFormula α n := .rel Rel.pair ![x,y]
private def vt {n : ℕ} (i : Fin n) : Lang.Term (Empty ⊕ Fin n) := .var (.inr i)

@[simp] private theorem realize_zt {V : Type w} [Lang.Structure V] {α : Type*}
    (v : α → V) : (zt (α := α)).realize v = zeroV := by
  simp only [zt, Term.realize, zeroV]
  congr 1
  funext i
  exact i.elim0

@[simp] private theorem realize_addT {V : Type w} [Lang.Structure V] {α : Type*}
    (v : α → V) (s t : Lang.Term α) : (addT s t).realize v = addV (s.realize v) (t.realize v) := by
  simp only [addT, addV, Term.realize]
  congr 1
  funext i
  fin_cases i <;> rfl

@[simp] private theorem realize_pt {V : Type w} [Lang.Structure V] {α : Type*} {n : ℕ}
    (v : α → V) (b : Fin n → V) (s t : Lang.Term (α ⊕ Fin n)) :
    (pt s t).Realize v b ↔ pairV (s.realize (Sum.elim v b)) (t.realize (Sum.elim v b)) := by
  simp only [pt, pairV, BoundedFormula.Realize]
  have he : (fun i => (![s,t] i).realize (Sum.elim v b)) =
      ![s.realize (Sum.elim v b), t.realize (Sum.elim v b)] := by
    funext i; fin_cases i <;> rfl
  rw [he]

@[simp] private theorem realize_vt {V : Type w} [Lang.Structure V] {n : ℕ}
    (v : Empty → V) (b : Fin n → V) (i : Fin n) :
    (vt i).realize (Sum.elim v b) = b i := rfl

private class Laws (V : Type w) [Lang.Structure V] : Prop where
  assoc : ∀ x y z : V, addV (addV x y) z = addV x (addV y z)
  comm : ∀ x y : V, addV x y = addV y x
  zero_left : ∀ x : V, addV zeroV x = x
  self : ∀ x : V, addV x x = zeroV
  symm : ∀ x y : V, pairV x y ↔ pairV y x
  alt : ∀ x : V, ¬ pairV x x
  distrib : ∀ x y z : V, pairV (addV x y) z ↔ (pairV x z ↔ ¬ pairV y z)
  nondeg : ∀ x : V, x ≠ zeroV → ∃ y, pairV x y

private theorem lawsOf {V : Type w} [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K)
    (hB : ∀ x y, B x y = B y x) (hA : ∀ x, B x x = 0)
    (hD : ∀ x ≠ 0, ∃ y, B x y = 1) :
    @Laws V (structureOf B) := by
  letI : Lang.Structure V := structureOf B
  constructor
  · exact add_assoc
  · exact add_comm
  · exact zero_add
  · intro x
    change x + x = 0
    rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]
  · intro x y
    change B x y = 1 ↔ B y x = 1
    rw [hB]
  · intro x
    change B x x ≠ 1
    rw [hA]
    decide
  · intro x y z
    change B (x + y) z = 1 ↔ (B x z = 1 ↔ ¬ B y z = 1)
    rw [map_add, LinearMap.add_apply]
    generalize B x z = a, B y z = b
    rcases zero_or_one a with rfl | rfl <;> rcases zero_or_one b with rfl | rfl <;> decide
  · exact hD

private abbrev D := ULift.{u} ℕ →₀ K
private abbrev V₀ := D.{u} × D.{u}

private def dot (x y : D.{u}) : K := x.sum fun i c => c * y i

private theorem dot_comm (x y : D.{u}) : dot x y = dot y x := by
  classical
  rw [dot, dot, Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := y.support)),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := x.support))]
  · simp [mul_comm]
  · simp
  · simp

private noncomputable def dotMap : D.{u} →ₗ[K] D.{u} →ₗ[K] K where
  toFun x := Finsupp.linearCombination K (fun i => Finsupp.lapply i) x
  map_add' := fun _ _ => map_add _ _ _
  map_smul' := fun _ _ => map_smul _ _ _

private theorem dotMap_apply (x y : D.{u}) : dotMap x y = dot x y := by
  classical
  simp [dotMap, dot, Finsupp.linearCombination_apply, Finsupp.sum]

private noncomputable def B₀ : V₀.{u} →ₗ[K] V₀.{u} →ₗ[K] K where
  toFun x := (dotMap x.1).comp (LinearMap.snd K D D) +
    (dotMap x.2).comp (LinearMap.fst K D D)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp [add_add_add_comm]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    simp [smul_add]

private theorem B₀_apply (x y : V₀.{u}) : B₀ x y = dot x.1 y.2 + dot x.2 y.1 := by
  simp [B₀, dotMap_apply]

private theorem B₀_symm (x y : V₀.{u}) : B₀ x y = B₀ y x := by
  simp only [B₀_apply]
  rw [dot_comm x.1 y.2, dot_comm x.2 y.1, add_comm]

private theorem B₀_alt (x : V₀.{u}) : B₀ x x = 0 := by
  rw [B₀_apply, dot_comm x.2 x.1, two_add]

private theorem B₀_nondeg (x : V₀.{u}) (hx : x ≠ 0) : ∃ y, B₀ x y = 1 := by
  classical
  rcases x with ⟨x,y⟩
  by_cases h : x = 0
  · have hy : y ≠ 0 := fun hy => hx (by simp [h, hy])
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra! H
      exact hy (Finsupp.ext H)
    refine ⟨(Finsupp.single i 1, 0), ?_⟩
    have hi' : y i = 1 := (zero_or_one (y i)).resolve_left hi
    rw [B₀_apply, dot_comm y (Finsupp.single i 1)]
    simp [h, dot, hi']
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! H
      exact h (Finsupp.ext H)
    refine ⟨(0, Finsupp.single i 1), ?_⟩
    have hi' : x i = 1 := (zero_or_one (x i)).resolve_left hi
    rw [B₀_apply, dot_comm x (Finsupp.single i 1)]
    simp [dot, hi']

private noncomputable instance canonicalStructure : Lang.Structure V₀.{u} := structureOf B₀

private def T : Lang.{u}.Theory := Lang.{u}.completeTheory V₀.{u}

private instance canonicalLaws : Laws V₀.{u} := lawsOf B₀ B₀_symm B₀_alt B₀_nondeg

private theorem transfer {V : Type u} [Lang.{u}.Structure V] [V ⊨ T.{u}]
    {n : ℕ} (φ : Lang.{u}.BoundedFormula Empty n)
    (h : ∀ b : Fin n → V₀.{u}, φ.Realize Empty.elim b) :
    ∀ b : Fin n → V, φ.Realize Empty.elim b := by
  have hc : V₀.{u} ⊨ φ.alls := by
    show Sentence.Realize V₀.{u} φ.alls
    rw [Sentence.Realize]
    exact BoundedFormula.realize_alls.mpr (fun b => by
      convert h b using 1)
  have hv : V ⊨ φ.alls := Theory.realize_sentence_of_mem T (mem_completeTheory.mpr hc)
  have hv' : Sentence.Realize V φ.alls := hv
  rw [Sentence.Realize] at hv'
  have he : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  rw [he] at hv'
  exact BoundedFormula.realize_alls.mp hv'

private theorem modelLaws {V : Type u} [Lang.{u}.Structure V] [V ⊨ T.{u}] : Laws V := by
  constructor
  · have h := transfer (V := V) ((addT (addT (vt 0) (vt 1)) (vt (2 : Fin 3))).bdEqual
        (addT (vt 0) (addT (vt 1) (vt 2)))) (by simp [Laws.assoc])
    intro x y z
    simpa using h ![x,y,z]
  · have h := transfer (V := V) ((addT (vt (0 : Fin 2)) (vt 1)).bdEqual
        (addT (vt 1) (vt 0))) (by simp [Laws.comm])
    intro x y
    simpa using h ![x,y]
  · have h := transfer (V := V) ((addT zt (vt (0 : Fin 1))).bdEqual (vt 0))
        (by simp [Laws.zero_left])
    intro x
    simpa using h ![x]
  · have h := transfer (V := V) ((addT (vt (0 : Fin 1)) (vt 0)).bdEqual zt)
        (by simp [Laws.self])
    intro x
    simpa using h ![x]
  · have h := transfer (V := V) ((pt (vt (0 : Fin 2)) (vt 1)).iff (pt (vt 1) (vt 0)))
        (by simp [Laws.symm])
    intro x y
    simpa using h ![x,y]
  · have h := transfer (V := V) (pt (vt (0 : Fin 1)) (vt 0)).not (by simp [Laws.alt])
    intro x
    simpa using h ![x]
  · have h := transfer (V := V) ((pt (addT (vt 0) (vt 1)) (vt (2 : Fin 3))).iff
        ((pt (vt 0) (vt 2)).iff (pt (vt 1) (vt 2)).not)) (by simp [Laws.distrib])
    intro x y z
    simpa using h ![x,y,z]
  · have h := transfer (V := V) (((vt (0 : Fin 1)).bdEqual zt).not.imp
        (pt (vt (0 : Fin 2)) (vt 1)).ex) (by
          simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not,
            BoundedFormula.realize_bdEqual, realize_vt, realize_zt,
            BoundedFormula.realize_ex, realize_pt, Fin.snoc_zero]
          intro b hb
          obtain ⟨y, hy⟩ := Laws.nondeg (b 0) hb
          exact ⟨y, by change pairV (b 0) ((Fin.snoc b y : Fin 2 → V₀.{u}) (Fin.last 1)); simpa⟩)
    intro x hx
    have hh := h ![x]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_vt, realize_zt,
      BoundedFormula.realize_ex, realize_pt, Fin.snoc_zero, Matrix.cons_val_zero] at hh
    obtain ⟨y, hy⟩ := hh hx
    refine ⟨y, ?_⟩
    change pairV x ((Fin.snoc ![x] y : Fin 2 → V) (Fin.last 1)) at hy
    simpa using hy

private theorem addV_cancel {V : Type w} [Lang.Structure V] [Laws V] (x y : V) :
    addV x (addV x y) = y := by
  rw [← Laws.assoc, Laws.self, Laws.zero_left]

private def natMulV {V : Type w} [Lang.Structure V] : ℕ → V → V
  | 0, _ => zeroV
  | n+1, x => addV (natMulV n x) x

local instance modelGroup {V : Type w} [Lang.Structure V] [Laws V] :
    AddCommGroup V where
  add := addV
  zero := zeroV
  neg := id
  add_assoc := Laws.assoc
  add_comm := Laws.comm
  zero_add := Laws.zero_left
  add_zero x := by change addV x zeroV = x; rw [Laws.comm, Laws.zero_left]
  neg_add_cancel := Laws.self
  sub := addV
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := natMulV
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z x => match z with
    | .ofNat n => natMulV n x
    | .negSucc n => natMulV (n+1) x
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

private local instance modelModule {V : Type w} [Lang.Structure V] [Laws V] :
    Module K V :=
  AddCommGroup.zmodModule (fun x => by rw [two_nsmul]; exact Laws.self x)

private theorem modelAdd {V : Type w} [Lang.Structure V] [Laws V] (x y : V) :
    x + y = addV x y := rfl

private noncomputable def pairVal {V : Type w} [Lang.Structure V] (x y : V) : K := by
  classical
  exact if pairV x y then 1 else 0

private theorem pairVal_one {V : Type w} [Lang.Structure V] (x y : V) :
    pairVal x y = 1 ↔ pairV x y := by
  classical
  by_cases h : pairV x y <;> simp [pairVal, h]

private theorem K_eq_of_one (a b : K) (h : a = 1 ↔ b = 1) : a = b := by
  rcases zero_or_one a with ha | ha <;> rcases zero_or_one b with hb | hb <;>
    simp_all

private theorem pairVal_symm {V : Type w} [Lang.Structure V] [Laws V] (x y : V) :
    pairVal x y = pairVal y x :=
  K_eq_of_one _ _ ((pairVal_one x y).trans ((Laws.symm x y).trans (pairVal_one y x).symm))

private theorem pairVal_add {V : Type w} [Lang.Structure V] [Laws V] (x y z : V) :
    pairVal (x + y) z = pairVal x z + pairVal y z := by
  classical
  have h := Laws.distrib x y z
  by_cases hx : pairV x z <;> by_cases hy : pairV y z <;>
    simp [hx, hy] at h <;> simp [pairVal, modelAdd, hx, hy, h, two_add]

private theorem pairVal_zero {V : Type w} [Lang.Structure V] [Laws V] (x : V) :
    pairVal (0 : V) x = 0 := by
  have h := pairVal_add (0 : V) 0 x
  rw [zero_add, two_add] at h
  exact h

private noncomputable def pairLinear {V : Type w} [Lang.Structure V] [Laws V] (x : V) :
    V →ₗ[K] K where
  toFun := pairVal x
  map_add' y z := by
    change pairVal x (y + z) = pairVal x y + pairVal x z
    rw [pairVal_symm x (y + z), pairVal_add, pairVal_symm y x, pairVal_symm z x]
  map_smul' c y := by
    change pairVal x (c • y) = c * pairVal x y
    rcases zero_or_one c with rfl | rfl
    · rw [zero_smul, zero_mul, pairVal_symm, pairVal_zero]
    · rw [one_smul, one_mul]

private noncomputable def modelB {V : Type w} [Lang.Structure V] [Laws V] :
    V →ₗ[K] V →ₗ[K] K where
  toFun := pairLinear
  map_add' x y := LinearMap.ext (pairVal_add x y)
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change pairVal (c • x) y = c * pairVal x y
    rcases zero_or_one c with rfl | rfl
    · rw [zero_smul, zero_mul, pairVal_zero]
    · rw [one_smul, one_mul]

private structure Form (V : Type w) [AddCommGroup V] [Module K V] where
  B : V →ₗ[K] V →ₗ[K] K
  symm : ∀ x y, B x y = B y x
  alt : ∀ x, B x x = 0

private def Form.NonDeg {V : Type w} [AddCommGroup V] [Module K V] (F : Form V) : Prop :=
  Function.Injective F.B

private theorem Form.nd_of_exists {V : Type w} [AddCommGroup V] [Module K V] (F : Form V)
    (h : ∀ x ≠ 0, ∃ y, F.B x y = 1) : F.NonDeg := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hn
  obtain ⟨y, hy⟩ := h x hn
  have hh := congrArg (fun l : V →ₗ[K] K => l y) (LinearMap.mem_ker.mp hx)
  exact one_ne_zero (hy.symm.trans hh)

private noncomputable def modelForm {V : Type w} [Lang.Structure V] [Laws V] : Form V :=
  ⟨modelB, pairVal_symm, fun x => by classical exact if_neg (Laws.alt x)⟩

private theorem modelND {V : Type w} [Lang.Structure V] [Laws V] :
    (modelForm (V := V)).NonDeg :=
  Form.nd_of_exists _ (fun x hx => (Laws.nondeg x hx).imp (fun y hy => (pairVal_one x y).mpr hy))

private class Presentation (V : Type w) [AddCommGroup V] [Module K V]
    [Lang.Structure V] (F : Form V) : Prop where
  zero_eq : zeroV (V := V) = 0
  add_eq : ∀ x y : V, addV x y = x + y
  pair_iff : ∀ x y, pairV x y ↔ F.B x y = 1

private local instance modelPresentation {V : Type w} [Lang.Structure V] [Laws V] :
    Presentation V modelForm :=
  ⟨rfl, fun _ _ => rfl, fun x y => (pairVal_one x y).symm⟩

private theorem presentationOf {V : Type w} [AddCommGroup V] [Module K V] (F : Form V) :
    @Presentation V _ _ (structureOf F.B) F := by
  letI : Lang.Structure V := structureOf F.B
  exact ⟨rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

private noncomputable def canonicalForm : Form V₀.{u} := ⟨B₀, B₀_symm, B₀_alt⟩
private theorem canonicalND : (canonicalForm.{u}).NonDeg := Form.nd_of_exists _ B₀_nondeg

private instance : Infinite V₀.{u} := by
  classical
  apply Infinite.of_injective (fun n : ℕ => ((Finsupp.single (ULift.up n) 1, 0) : V₀.{u}))
  intro i j h
  have h' := congrArg (fun z : V₀.{u} => z.1 (ULift.up i)) h
  by_contra hn
  have hn' : (ULift.up j : ULift.{u} ℕ) ≠ ULift.up i := fun e => hn (congrArg ULift.down e).symm
  change Finsupp.single (ULift.up i) (1 : K) (ULift.up i : ULift.{u} ℕ) =
    Finsupp.single (ULift.up j) (1 : K) (ULift.up i) at h'
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hn')] at h'
  exact one_ne_zero h'

private theorem modelInfinite {V : Type u} [Lang.{u}.Structure V] [V ⊨ T.{u}] : Infinite V :=
  (model_infiniteTheory_iff Lang.{u}).mp (Theory.model_iff_subset_completeTheory.mpr
    (fun _ h => Theory.realize_sentence_of_mem T (Theory.realize_sentence_of_mem (M := V₀.{u})
      (Lang.{u}.infiniteTheory) h : _)))

private def inclForm {V W : Type w} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : Form V) (G : Form W) : Form (V × W) where
  B := {
    toFun := fun x => (F.B x.1).comp (LinearMap.fst K V W) +
      (G.B x.2).comp (LinearMap.snd K V W)
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      simp [add_add_add_comm]
    map_smul' := by
      intro a x
      apply LinearMap.ext
      intro z
      simp [smul_add] }
  symm x y := by
    change F.B x.1 y.1 + G.B x.2 y.2 = F.B y.1 x.1 + G.B y.2 x.2
    rw [F.symm x.1 y.1, G.symm x.2 y.2]
  alt x := by
    change F.B x.1 x.1 + G.B x.2 x.2 = 0
    rw [F.alt, G.alt, add_zero]

private theorem inclForm_apply {V W : Type w} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (F : Form V) (G : Form W) (x y : V × W) :
    (inclForm F G).B x y = F.B x.1 y.1 + G.B x.2 y.2 := rfl

private theorem inclND {V W : Type w} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {F : Form V} {G : Form W} (hf : F.NonDeg) (hg : G.NonDeg) : (inclForm F G).NonDeg := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h := LinearMap.mem_ker.mp hx
  apply Prod.ext
  · apply hf
    apply LinearMap.ext
    intro y
    have hh := congrArg (fun f : V × W →ₗ[K] K => f (y, 0)) h
    simpa [inclForm_apply] using hh
  · apply hg
    apply LinearMap.ext
    intro y
    have hh := congrArg (fun f : V × W →ₗ[K] K => f (0, y)) h
    simpa [inclForm_apply] using hh

private theorem dual_image {P X : Type u} [AddCommGroup P] [Module K P] [Finite P]
    [AddCommGroup X] [Module K X] (f : X →ₗ[K] Module.Dual K P) (l : Module.Dual K P)
    (h : ∀ p : P, (∀ x, f x p = 0) → l p = 0) : ∃ x, f x = l := by
  letI : Module.Finite K P := Module.Finite.of_finite
  by_contra! hn
  have hl : l ∉ f.range := fun ⟨x, hx⟩ => hn x hx
  obtain ⟨q, hq, hz⟩ := Submodule.exists_le_ker_of_notMem hl
  obtain ⟨p, hp⟩ := (Module.bijective_dual_eval K P).2 q
  apply hq
  rw [← hp]
  exact h p (fun x => by
    have hh := LinearMap.mem_ker.mp (hz (LinearMap.mem_range_self f x))
    rwa [← hp] at hh)

private theorem dual_image_avoid {P X : Type u} [AddCommGroup P] [Module K P] [Finite P]
    [AddCommGroup X] [Module K X] [Infinite X]
    (f : X →ₗ[K] Module.Dual K P) (l : Module.Dual K P) (s : Set X) (hs : s.Finite)
    (h : ∀ p : P, (∀ x, f x p = 0) → l p = 0) : ∃ x ∉ s, f x = l := by
  classical
  obtain ⟨x, hx⟩ := dual_image f l h
  letI : Finite (Module.Dual K P) := Finite.of_injective (fun t : Module.Dual K P => (t : P → K))
    (fun _ _ h => LinearMap.ext (congrFun h))
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  letI := hc
  obtain ⟨y⟩ := (inferInstance : Nonempty ↑(f ⁻¹' {c}))
  let g : ↑(f ⁻¹' {c}) → X := fun z => x + (z.val - y.val)
  have hg : Function.Injective g := fun z z' h => Subtype.ext (by simpa [g] using h)
  by_contra! hh
  have hsub : Set.range g ⊆ s := by
    rintro _ ⟨z, rfl⟩
    by_contra hn
    apply hh (g z) hn
    change f (x + (z.val - y.val)) = l
    have hz : f z.val = c := z.property
    have hy : f y.val = c := y.property
    rw [map_add, map_sub, hz, hy, sub_self, add_zero, hx]
  exact (hs.subset hsub).not_infinite (Set.infinite_range_of_injective hg)

private structure Agree {P V W : Type u} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : Form V) (G : Form W) (i : P →ₗ[K] V) (j : P →ₗ[K] W) : Prop where
  inj_left : Function.Injective i
  inj_right : Function.Injective j
  pair_eq : ∀ x y, F.B (i x) (i y) = G.B (j x) (j y)

private def appendL {P V : Type u} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] (i : P →ₗ[K] V) (x : V) : (P × K) →ₗ[K] V :=
  i.coprod (LinearMap.toSpanSingleton K V x)

@[simp] private theorem appendL_apply {P V : Type u} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] (i : P →ₗ[K] V) (x : V) (p : P × K) :
    appendL i x p = i p.1 + p.2 • x := rfl

private theorem appendL_inj {P V : Type u} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] (i : P →ₗ[K] V) (x : V)
    (hi : Function.Injective i) (hx : x ∉ i.range) : Function.Injective (appendL i x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨p,k⟩ h
  simp only [appendL_apply] at h
  rcases zero_or_one k with rfl | rfl
  · simp only [zero_smul, add_zero] at h
    exact Prod.ext (hi (h.trans (map_zero i).symm)) rfl
  · simp only [one_smul] at h
    exfalso
    apply hx
    exact ⟨-p, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right h).symm⟩

private theorem append_agree {P V W : Type u} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {F : Form V} {G : Form W} {i : P →ₗ[K] V} {j : P →ₗ[K] W}
    (h : Agree F G i j) {x : V} {y : W} (hx : x ∉ i.range) (hy : y ∉ j.range)
    (hp : ∀ p, F.B x (i p) = G.B y (j p)) :
    Agree F G (appendL i x) (appendL j y) := by
  refine ⟨appendL_inj i x h.inj_left hx, appendL_inj j y h.inj_right hy, ?_⟩
  rintro ⟨p,c⟩ ⟨q,d⟩
  have hp' : F.B (i p) x = G.B (j p) y := by rw [F.symm (i p) x, G.symm (j p) y, hp]
  simp [map_add, map_smul, LinearMap.add_apply, h.pair_eq, hp, hp', F.alt, G.alt]

private theorem exists_match {P V W : Type u} [AddCommGroup P] [Module K P] [Finite P]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Infinite W]
    {F : Form V} {G : Form W} {i : P →ₗ[K] V} {j : P →ₗ[K] W}
    (h : Agree F G i j) (hg : G.NonDeg) {x : V} (hx : x ∉ i.range) :
    ∃ y, Agree F G (appendL i x) (appendL j y) := by
  classical
  obtain ⟨y, hy, hval⟩ := dual_image_avoid
    ((LinearMap.dualMap j).comp G.B) (i.dualMap (F.B x)) (Set.range j) (Set.finite_range j) (by
      intro p hp
      have he : G.B (j p) = 0 := by
        apply LinearMap.ext
        intro w
        simpa [LinearMap.dualMap_apply, G.symm (j p) w] using hp w
      have hj : j p = 0 := hg (he.trans (map_zero G.B).symm)
      have hp0 : p = 0 := h.inj_right (hj.trans (map_zero j).symm)
      simp [hp0])
  have heq (p : P) : F.B x (i p) = G.B y (j p) :=
    (congrArg (fun l : Module.Dual K P => l p) hval).symm
  exact ⟨y, append_agree h hx hy heq⟩

private theorem Agree.symm {P V W : Type u} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {F : Form V} {G : Form W} {i : P →ₗ[K] V} {j : P →ₗ[K] W}
    (h : Agree F G i j) : Agree G F j i :=
  ⟨h.inj_right, h.inj_left, fun p q => (h.pair_eq p q).symm⟩

private theorem term_linear {P V : Type u} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] [Lang.{u}.Structure V] {F : Form V}
    [Presentation V F] {α : Type*} (i : P →ₗ[K] V) (v : α → P)
    (t : Lang.{u}.Term α) :
    letI : Lang.{u}.Structure P := structureOf (0 : P →ₗ[K] P →ₗ[K] K)
    t.realize (i ∘ v) = i (t.realize v) := by
  letI : Lang.{u}.Structure P := structureOf (0 : P →ₗ[K] P →ₗ[K] K)
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f with
    | zero =>
      have he : ts = Fin.elim0 := funext fun i => i.elim0
      rw [he]
      change zt.realize (i ∘ v) = i (zt.realize v)
      rw [realize_zt, realize_zt, Presentation.zero_eq (F := F)]
      exact (map_zero i).symm
    | add =>
      have hts : ts = ![ts 0, ts 1] := by funext a; fin_cases a <;> rfl
      rw [hts]
      change (addT (ts 0) (ts 1)).realize (i ∘ v) = i ((addT (ts 0) (ts 1)).realize v)
      simp only [realize_addT, Presentation.add_eq (F := F), ih]
      exact (map_add i _ _).symm

private theorem diagram_realize {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Infinite V] [Infinite W] [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    {F : Form V} {G : Form W} [Presentation V F] [Presentation W G]
    (hf : F.NonDeg) (hg : G.NonDeg) {α : Type*} {n : ℕ} (φ : Lang.{u}.BoundedFormula α n) :
    ∀ {P : Type u} [AddCommGroup P] [Module K P] [Finite P] {i : P →ₗ[K] V} {j : P →ₗ[K] W},
      Agree F G i j → ∀ (v : α → P) (b : Fin n → P),
        φ.Realize (i ∘ v) (i ∘ b) ↔ φ.Realize (j ∘ v) (j ∘ b) := by
  induction φ with
  | falsum => intros; rfl
  | equal s t =>
    intro P _ _ _ i j h v b
    have hi : Sum.elim (i ∘ v) (i ∘ b) = i ∘ Sum.elim v b := by
      funext a; cases a <;> rfl
    have hj : Sum.elim (j ∘ v) (j ∘ b) = j ∘ Sum.elim v b := by
      funext a; cases a <;> rfl
    simp only [BoundedFormula.Realize, hi, hj, term_linear (F := F), term_linear (F := G),
      h.inj_left.eq_iff, h.inj_right.eq_iff]
  | rel r ts =>
    cases r with
    | pair =>
      intro P _ _ _ i j h v b
      have ht : ts = ![ts 0, ts 1] := by funext a; fin_cases a <;> rfl
      have hi : Sum.elim (i ∘ v) (i ∘ b) = i ∘ Sum.elim v b := by
        funext a; cases a <;> rfl
      have hj : Sum.elim (j ∘ v) (j ∘ b) = j ∘ Sum.elim v b := by
        funext a; cases a <;> rfl
      rw [ht]
      change (pt (ts 0) (ts 1)).Realize _ _ ↔ (pt (ts 0) (ts 1)).Realize _ _
      simp only [realize_pt, hi, hj, term_linear (F := F), term_linear (F := G), Presentation.pair_iff (F := F),
        Presentation.pair_iff (F := G), h.pair_eq]
  | imp φ ψ hφ hψ =>
    intro P _ _ _ i j h v b
    simp only [BoundedFormula.realize_imp, hφ h v b, hψ h v b]
  | all φ ih =>
    intro P _ _ _ i j h v b
    simp only [BoundedFormula.realize_all]
    constructor
    · intro H y
      by_cases hy : y ∈ j.range
      · obtain ⟨p, rfl⟩ := hy
        have hh := ih h v (Fin.snoc b p)
        rw [Fin.comp_snoc, Fin.comp_snoc] at hh
        exact hh.mp (H (i p))
      · obtain ⟨x, ha⟩ := exists_match h.symm hf hy
        let lift (p : P) : P × K := (p,0)
        have hh := ih ha.symm (lift ∘ v) (Fin.snoc (lift ∘ b) (0,1))
        simp only [Fin.comp_snoc] at hh
        simpa [Function.comp_def, lift] using hh.mp (by
          simpa [Function.comp_def, lift] using H x)
    · intro H x
      by_cases hx : x ∈ i.range
      · obtain ⟨p, rfl⟩ := hx
        have hh := ih h v (Fin.snoc b p)
        rw [Fin.comp_snoc, Fin.comp_snoc] at hh
        exact hh.mpr (H (j p))
      · obtain ⟨y, ha⟩ := exists_match h hg hx
        let lift (p : P) : P × K := (p,0)
        have hh := ih ha (lift ∘ v) (Fin.snoc (lift ∘ b) (0,1))
        simp only [Fin.comp_snoc] at hh
        simpa [Function.comp_def, lift] using hh.mpr (by
          simpa [Function.comp_def, lift] using H y)

private theorem diagram_formula {P V W : Type u} [AddCommGroup P] [Module K P] [Finite P]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Infinite V] [Infinite W]
    [Lang.{u}.Structure V] [Lang.{u}.Structure W] {F : Form V} {G : Form W}
    [Presentation V F] [Presentation W G] (hf : F.NonDeg) (hg : G.NonDeg)
    {i : P →ₗ[K] V} {j : P →ₗ[K] W} (h : Agree F G i j)
    {α : Type*} (φ : Lang.{u}.Formula α) (v : α → P) :
    φ.Realize (i ∘ v) ↔ φ.Realize (j ∘ v) := by
  have hh := diagram_realize hf hg φ h v Fin.elim0
  have hi : (i ∘ Fin.elim0 : Fin 0 → V) = default := Subsingleton.elim _ _
  have hj : (j ∘ Fin.elim0 : Fin 0 → W) = default := Subsingleton.elim _ _
  rwa [hi, hj] at hh

private theorem preserve {P V W : Type u} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Infinite V] [Infinite W]
    [Lang.{u}.Structure V] [Lang.{u}.Structure W] {F : Form V} {G : Form W}
    [Presentation V F] [Presentation W G] (hf : F.NonDeg) (hg : G.NonDeg)
    {i : P →ₗ[K] V} {j : P →ₗ[K] W} (h : Agree F G i j)
    {α : Type*} [Finite α] (φ : Lang.{u}.Formula α) (v : α → P) :
    φ.Realize (i ∘ v) ↔ φ.Realize (j ∘ v) := by
  let S := Submodule.span K (Set.range v)
  letI : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range v)
  letI : Finite S := Module.finite_of_finite K
  let vv (a : α) : S := ⟨v a, Submodule.subset_span (Set.mem_range_self a)⟩
  exact diagram_formula hf hg
    (i := i.comp S.subtype) (j := j.comp S.subtype)
    ⟨h.inj_left.comp Subtype.val_injective, h.inj_right.comp Subtype.val_injective,
      fun p q => h.pair_eq p q⟩ φ vv

private theorem vec2_comp {α β : Type*} (f : α → β) (x y : α) :
    f ∘ ![x,y] = ![f x, f y] := by
  funext i
  fin_cases i <;> rfl

private noncomputable def embLin {V W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    {F : Form V} {G : Form W} [Presentation V F] [Presentation W G]
    (f : V ↪ₑ[Lang.{u}] W) : V →ₗ[K] W where
  toFun := f
  map_add' x y := by
    have h := f.map_fun Fn.add ![x,y]
    rw [vec2_comp] at h
    change f (addV x y) = addV (f x) (f y) at h
    simpa only [Presentation.add_eq (F := F), Presentation.add_eq (F := G)] using h
  map_smul' c x := by
    have h0 : f 0 = 0 := by
      have h := f.map_fun Fn.zero (Fin.elim0 : Fin 0 → V)
      have hz : (f ∘ Fin.elim0 : Fin 0 → W) = Fin.elim0 := funext fun i => i.elim0
      rw [hz] at h
      change f zeroV = zeroV at h
      simpa only [Presentation.zero_eq (F := F), Presentation.zero_eq (F := G)] using h
    change f (c • x) = c • f x
    rcases zero_or_one c with rfl | rfl
    · simp [h0]
    · simp

private theorem emb_pair {V W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    {F : Form V} {G : Form W} [Presentation V F] [Presentation W G]
    (f : V ↪ₑ[Lang.{u}] W) (x y : V) : G.B (f x) (f y) = F.B x y := by
  apply K_eq_of_one
  have h := f.map_rel Rel.pair ![x,y]
  rw [vec2_comp] at h
  change pairV (f x) (f y) ↔ pairV x y at h
  simpa only [Presentation.pair_iff (F := F), Presentation.pair_iff (F := G)] using h

private noncomputable def enlarge {V : Type u} [AddCommGroup V] [Module K V]
    [Infinite V] [Lang.{u}.Structure V] {F : Form V} [Presentation V F] (hf : F.NonDeg) :
    letI : Lang.{u}.Structure (V × V₀.{u}) := structureOf (inclForm F canonicalForm).B
    V ↪ₑ[Lang.{u}] (V × V₀.{u}) := by
  let G := inclForm F (canonicalForm.{u})
  letI : Lang.{u}.Structure (V × V₀.{u}) := structureOf G.B
  letI : Presentation (V × V₀.{u}) G := presentationOf G
  let j := LinearMap.inl K V V₀.{u}
  letI : Infinite (V × V₀.{u}) := Infinite.of_injective j (fun x y h => congrArg Prod.fst h)
  refine ⟨j, fun _ φ v => (preserve hf (inclND hf canonicalND) (i := LinearMap.id) (j := j)
    ⟨fun _ _ h => h, fun _ _ h => congrArg Prod.fst h, ?_⟩ φ v).symm⟩
  intro x y
  simp [j, G, inclForm_apply]

private def pairFormula {α : Type*} (i j : α) : Lang.{u}.Formula α :=
  pt (.var (.inl i)) (.var (.inl j))

@[simp] private theorem realize_pairFormula {V : Type u} [Lang.{u}.Structure V] {α : Type*}
    (v : α → V) (i j : α) : (pairFormula i j).Realize v ↔ pairV (v i) (v j) := by
  exact realize_pt v default _ _

private theorem unstable : Unstable T.{u} := by
  classical
  let a (i : ℕ) (_ : Fin 1) : V₀.{u} := (Finsupp.single (ULift.up i) 1, 0)
  let b (j : ℕ) (_ : Fin 1) : V₀.{u} :=
    (0, ∑ k ∈ Finset.range j, Finsupp.single (ULift.up k) 1)
  refine ⟨1, 1, pairFormula (.inl 0) (.inr 0), V₀.{u}, inferInstance, (by unfold T; infer_instance), a, b, ?_⟩
  intro i j
  rw [realize_pairFormula]
  change B₀ (a i 0) (b j 0) = 1 ↔ _
  rw [B₀_apply]
  have hu (k : ℕ) : (ULift.up i : ULift.{u} ℕ) = ULift.up k ↔ i = k := ULift.up_inj
  by_cases h : i < j <;>
    simp [a, b, dot, Finsupp.finset_sum_apply, Finsupp.single_apply, hu, Finset.sum_ite_eq', h]

private theorem same_relabel {M V W : Type u}
    [Lang.{u}.Structure V] [Lang.{u}.Structure W] {f : M → V} {g : M → W} {n m : ℕ}
    {a : Fin n → V} {b : Fin n → W} (h : SameTypeOver (L := Lang.{u}) f g a b) (k : Fin m → Fin n) :
    SameTypeOver (L := Lang.{u}) f g (a ∘ k) (b ∘ k) := by
  intro l φ c
  have H := h l (φ.relabel (Sum.map k id)) c
  rw [Formula.realize_relabel, Formula.realize_relabel] at H
  have side {X : Type u} (x : Fin n → X) (y : Fin l → X) :
      Sum.elim x y ∘ Sum.map k id = Sum.elim (x ∘ k) y := by
    funext i; cases i <;> rfl
  rwa [side, side] at H

private theorem same_single {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Infinite N] [Lang.{u}.Structure N]
    {G : Form N} [Presentation N G] (hg : G.NonDeg)
    (f : M →ₗ[K] N) (hf : Function.Injective f) {x y : N}
    (hx : x ∉ f.range) (hy : y ∉ f.range)
    (h : ∀ m, G.B x (f m) = G.B y (f m)) :
    SameTypeOver (L := Lang.{u}) f f (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) := by
  intro k φ c
  have hh : Agree G G f f := ⟨hf, hf, fun _ _ => rfl⟩
  let v : Fin 1 ⊕ Fin k → M × K := Sum.elim (fun _ => (0,1)) (fun i => (c i,0))
  have H := preserve hg hg (append_agree hh hx hy h) φ v
  have side (z : N) :
      (appendL f z : (M × K) → N) ∘ v = Sum.elim (fun _ => z) (f ∘ c) := by
    funext i
    cases i <;> simp [v, Function.comp_def]
  rwa [side x, side y] at H

private abbrev PointType {M V W : Type u} [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    (f : M → V) (g : M → W) (x : V) (y : W) :=
  SameTypeOver (L := Lang.{u}) f g (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)

private theorem pt_trans {M V W X : Type u} [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    [Lang.{u}.Structure X] {f : M → V} {g : M → W} {h : M → X}
    {x : V} {y : W} {z : X} (H : PointType f g x y) (H' : PointType g h y z) :
    PointType f h x z :=
  fun k φ c => (H k φ c).trans (H' k φ c)

private theorem pt_symm {M V W : Type u} [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    {f : M → V} {g : M → W} {x : V} {y : W} (H : PointType f g x y) :
    PointType g f y x := fun k φ c => (H k φ c).symm

private theorem pt_pair {M V W : Type u} [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    {f : M → V} {g : M → W} {x : V} {y : W} (H : PointType f g x y) (m : M) :
    pairV x (f m) ↔ pairV y (g m) := by
  simpa using H 1 (pairFormula (.inl 0) (.inr 0)) (fun _ => m)

private def eqFormula {α : Type*} (i j : α) : Lang.{u}.Formula α :=
  (Term.var i).equal (Term.var j)

@[simp] private theorem realize_eqFormula {V : Type u} [Lang.{u}.Structure V] {α : Type*}
    (v : α → V) (i j : α) : (eqFormula i j).Realize v ↔ v i = v j := by
  exact Formula.realize_equal

private theorem pt_eq {M V W : Type u} [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    {f : M → V} {g : M → W} {x : V} {y : W} (H : PointType f g x y) (m : M) :
    x = f m ↔ y = g m := by
  simpa using H 1 (eqFormula (.inl 0) (.inr 0)) (fun _ => m)

private theorem pt_map {M V W : Type u} [Lang.{u}.Structure V] [Lang.{u}.Structure W]
    (e : V ↪ₑ[Lang.{u}] W) (f : M → V) (x : V) : PointType f (e ∘ f) x (e x) := by
  intro k φ c
  have H := e.map_formula φ (Sum.elim (fun _ : Fin 1 => x) (f ∘ c))
  have he : e ∘ Sum.elim (fun _ : Fin 1 => x) (f ∘ c) =
      Sum.elim (fun _ : Fin 1 => e x) ((e ∘ f) ∘ c) := by
    funext t; cases t <;> rfl
  rw [he] at H
  exact H.symm

private theorem realize_pair_type {M N X : Type u} [Lang.{u}.Structure M]
    [Lang.{u}.Structure N] [Lang.{u}.Structure X] {f : M ↪ₑ[Lang.{u}] N}
    (r : RealizesTypesOver f) (e : N ↪ₑ[Lang.{u}] X) {x y : X} (hxy : x ≠ y) :
    ∃ p q : N, p ≠ q ∧ PointType (e ∘ f) f x p ∧ PointType (e ∘ f) f y q := by
  obtain ⟨v,hv⟩ := r X inferInstance e 2 ![x,y]
  refine ⟨v 0, v 1, ?_, ?_, ?_⟩
  · have H := hv 0 (eqFormula (.inl 0) (.inl 1)) Fin.elim0
    exact fun h => hxy (by simpa using H.mpr (by simpa using h))
  · exact same_relabel hv (fun _ : Fin 1 => 0)
  · exact same_relabel hv (fun _ : Fin 1 => 1)

private theorem enlarged_points {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Infinite N] [Lang.{u}.Structure M]
    [Lang.{u}.Structure N] {G : Form N} [Presentation N G]
    (hg : G.NonDeg) {f : M ↪ₑ[Lang.{u}] N} (r : RealizesTypesOver f)
    (x y : N × V₀.{u}) (hxy : x ≠ y) :
    letI : Lang.{u}.Structure (N × V₀.{u}) := structureOf (inclForm G canonicalForm).B
    ∃ p q : N, p ≠ q ∧ PointType (enlarge hg ∘ f) f x p ∧
      PointType (enlarge hg ∘ f) f y q := by
  letI : Lang.{u}.Structure (N × V₀.{u}) := structureOf (inclForm G canonicalForm).B
  exact realize_pair_type r (enlarge hg) hxy

private noncomputable def unitV : V₀.{u} := (Finsupp.single (ULift.up 0) 1, 0)
private theorem unitV_ne : unitV.{u} ≠ 0 := by
  intro h
  have hh := congrArg (fun z : V₀.{u} => z.1 (ULift.up 0)) h
  have hh' : (1 : K) = 0 := by simpa [unitV] using hh
  exact one_ne_zero hh'

private theorem freshCopies {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Infinite N] [Lang.{u}.Structure M]
    [Lang.{u}.Structure N] {F : Form M} {G : Form N} [Presentation M F] [Presentation N G]
    (hg : G.NonDeg) {f : M ↪ₑ[Lang.{u}] N} (r : RealizesTypesOver f)
    {x : N} (hx : x ∉ (embLin (F := F) (G := G) f).range) :
    ∃ p q : N, p ≠ q ∧ PointType f f x p ∧ PointType f f x q := by
  let H := inclForm G (canonicalForm.{u})
  letI : Lang.{u}.Structure (N × V₀.{u}) := structureOf H.B
  letI : Presentation (N × V₀.{u}) H := presentationOf H
  let e := enlarge hg
  let fe : M →ₗ[K] N × V₀.{u} :=
    (LinearMap.inl K N V₀.{u}).comp (embLin (F := F) (G := G) f)
  have hp : PointType (e ∘ f) (e ∘ f) (x,0) (x,unitV.{u}) :=
    same_single (G := H) (inclND hg canonicalND) fe
      (fun _ _ hh => f.injective (congrArg Prod.fst hh))
      (fun ⟨m,hm⟩ => hx ⟨m,congrArg Prod.fst hm⟩)
      (fun ⟨m,hm⟩ => unitV_ne (congrArg Prod.snd hm).symm)
      (by intro m; simp [inclForm_apply, H, fe])
  obtain ⟨p,q,hne,hp',hq'⟩ :=
    enlarged_points hg r (x,0) (x,unitV.{u}) (fun h => unitV_ne (congrArg Prod.snd h).symm)
  exact ⟨p,q,hne,pt_trans (pt_map e f x) hp', pt_trans (pt_map e f x) (pt_trans hp hq')⟩

private theorem orthogonal_ne {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Infinite N] [Lang.{u}.Structure M]
    [Lang.{u}.Structure N] {F : Form M} {G : Form N} [Presentation M F] [Presentation N G]
    (hg : G.NonDeg) {f : M ↪ₑ[Lang.{u}] N} (r : RealizesTypesOver f) :
    ∃ p q : N, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧ (∀ m, G.B p (f m) = 0) ∧
      (∀ m, G.B q (f m) = 0) := by
  let H := inclForm G (canonicalForm.{u})
  letI : Lang.{u}.Structure (N × V₀.{u}) := structureOf H.B
  letI : Presentation (N × V₀.{u}) H := presentationOf H
  let u₁ : V₀.{u} := (0,unitV.{u}.1)
  have h₁ : u₁ ≠ 0 := by
    intro h
    apply (show unitV.{u} ≠ 0 from unitV_ne)
    exact Prod.ext (congrArg Prod.snd h) rfl
  have hd : unitV.{u} ≠ u₁ := by
    intro h
    apply (show unitV.{u} ≠ 0 from unitV_ne)
    exact Prod.ext (show unitV.{u}.1 = 0 from congrArg Prod.fst h) rfl
  obtain ⟨p,q,hne,hp,hq⟩ := enlarged_points hg r (0,unitV.{u}) (0,u₁)
    (fun h => hd (congrArg Prod.snd h))
  have hf0 : f 0 = 0 := (embLin (F := F) (G := G) f).map_zero
  have core (z : V₀.{u}) (hz : z ≠ 0) (v : N)
      (hv : PointType (enlarge hg ∘ f) f (0,z) v) : v ≠ 0 ∧ ∀ m, G.B v (f m) = 0 := by
    refine ⟨fun h => hz (congrArg Prod.snd ((pt_eq hv (0 : M)).mpr (h.trans hf0.symm))), ?_⟩
    intro m
    apply (zero_or_one _).resolve_right
    intro h
    have hh := (pt_pair hv m).mpr ((Presentation.pair_iff (F := G) _ _).mpr h)
    have hh' := (Presentation.pair_iff (F := H) _ _).mp hh
    change H.B (0,z) (f m,0) = 1 at hh'
    simp [H, inclForm_apply] at hh'
  have hp' := core _ unitV_ne p hp
  have hq' := core _ h₁ q hq
  exact ⟨p,q,hp'.1,hq'.1,hne,hp'.2,hq'.2⟩

private noncomputable def lcTerm {α : Type*} : ∀ {n : ℕ},
    (Fin n → K) → (Fin n → α) → Lang.{u}.Term α
  | 0, _, _ => zt
  | n+1, c, v =>
    if c 0 = 0 then lcTerm (c ∘ Fin.succ) (v ∘ Fin.succ)
    else addT (.var (v 0)) (lcTerm (c ∘ Fin.succ) (v ∘ Fin.succ))

private theorem realize_lcTerm {V : Type u} [AddCommGroup V] [Module K V]
    [Lang.{u}.Structure V] {F : Form V} [Presentation V F] {α : Type*} {n : ℕ}
    (c : Fin n → K) (v : Fin n → α) (a : α → V) :
    (lcTerm c v).realize a = Fintype.linearCombination K (a ∘ v) c := by
  rw [Fintype.linearCombination_apply]
  induction n with
  | zero => simp [lcTerm, Presentation.zero_eq (F := F)]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    rcases zero_or_one (c 0) with h | h
    · simp [lcTerm, h, ih, Function.comp_def]
    · simp [lcTerm, h, ih, Presentation.add_eq (F := F), Function.comp_def, Term.realize]

private theorem invariant_eq {M N X : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup X] [Module K X] [Infinite N]
    [Lang.{u}.Structure M] [Lang.{u}.Structure N] [Lang.{u}.Structure X]
    {F : Form M} {G : Form N} {H : Form X}
    [Presentation M F] [Presentation N G] [Presentation X H]
    (hg : G.NonDeg) {f : M ↪ₑ[Lang.{u}] N} {g : N ↪ₑ[Lang.{u}] X}
    (r : RealizesTypesOver f) {n : ℕ} {a : Fin n → X} (inv : InvariantOver f g a)
    {d : N} (hd : g d ∈ Submodule.span K (Set.range a)) :
    d ∈ (embLin (F := F) (G := G) f).range := by
  classical
  by_contra hx
  obtain ⟨p,q,hne,hp,hq⟩ := freshCopies hg r hx
  rw [← Fintype.range_linearCombination] at hd
  obtain ⟨c,hc⟩ := hd
  let φ : Lang.{u}.Formula (Fin n ⊕ Fin 1) :=
    (lcTerm c Sum.inl).equal (.var (.inr 0))
  have hh (b : N) : φ.Realize (Sum.elim a (g ∘ fun _ : Fin 1 => b)) ↔
      Fintype.linearCombination K a c = g b := by
    rw [Formula.realize_equal, realize_lcTerm (F := H)]
    rfl
  have hp' := (hh p).mp ((inv 1 φ _ _ hp).mp ((hh d).mpr hc))
  have hq' := (hh q).mp ((inv 1 φ _ _ hq).mp ((hh d).mpr hc))
  exact hne (g.injective (hp'.symm.trans hq'))

private theorem invariant_orth {M N X : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup X] [Module K X] [Infinite N]
    [Lang.{u}.Structure M] [Lang.{u}.Structure N] [Lang.{u}.Structure X]
    {F : Form M} {G : Form N} {H : Form X}
    [Presentation M F] [Presentation N G] [Presentation X H]
    (hf : F.NonDeg) (hg : G.NonDeg) {f : M ↪ₑ[Lang.{u}] N} {g : N ↪ₑ[Lang.{u}] X}
    (r : RealizesTypesOver f) {n : ℕ} {a : Fin n → X} (inv : InvariantOver f g a)
    {d : N} (hd : ∀ m, G.B d (f m) = 0) {v : X}
    (hv : v ∈ Submodule.span K (Set.range a)) : H.B v (g d) = 0 := by
  let fl := embLin (F := F) (G := G) f
  let gl := embLin (F := G) (G := H) g
  have fresh (x : N) (hx : x ≠ 0) (h : ∀ m, G.B x (f m) = 0) : x ∉ fl.range := by
    rintro ⟨m,rfl⟩
    have he : F.B m = 0 := by
      apply LinearMap.ext
      intro t
      exact (emb_pair (F := F) (G := G) f m t).symm.trans (h t)
    exact hx (show fl m = 0 by rw [hf (he.trans (map_zero F.B).symm), map_zero])
  by_cases h0 : d = 0
  · rw [h0]
    change H.B v (gl 0) = 0
    simp
  obtain ⟨p,q,hp,hq,hpq,hop,hoq⟩ := orthogonal_ne (F := F) hg r
  have hex : ∃ x : N, x ≠ 0 ∧ x ≠ d ∧ ∀ m, G.B x (f m) = 0 := by
    by_cases he : p = d
    · exact ⟨q,hq,fun h => hpq (he.trans h.symm),hoq⟩
    · exact ⟨p,hp,he,hop⟩
  obtain ⟨x,hx,hxd,hox⟩ := hex
  have hz : x + d ≠ 0 := by
    intro he
    apply hxd
    have hh : d + d = 0 := by rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]
    exact add_right_cancel (he.trans hh.symm)
  have hoz (m : M) : G.B (x + d) (f m) = 0 := by
    rw [map_add, LinearMap.add_apply, hox m, hd m, add_zero]
  have htype := same_single hg fl f.injective (fresh x hx hox) (fresh _ hz hoz)
    (fun m => (hox m).trans (hoz m).symm)
  have all (i : Fin n) : H.B (a i) (g d) = 0 := by
    let φ : Lang.{u}.Formula (Fin n ⊕ Fin 1) := pairFormula (.inl i) (.inr 0)
    have e (z : N) : φ.Realize (Sum.elim a (g ∘ fun _ : Fin 1 => z)) ↔
        H.B (a i) (g z) = 1 := by
      simp [φ, Presentation.pair_iff (F := H)]
    have hh := inv 1 φ _ _ htype
    rw [e, e] at hh
    have hb := K_eq_of_one _ _ hh
    change H.B (a i) (gl x) = H.B (a i) (gl (x + d)) at hb
    rwa [map_add, map_add, left_eq_add] at hb
  rw [← Fintype.range_linearCombination] at hv
  obtain ⟨c,rfl⟩ := hv
  rw [H.symm, Fintype.linearCombination_apply, map_sum]
  simp [H.symm (g d), all]

private structure GoodChart {M N X P : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup X] [Module K X]
    [AddCommGroup P] [Module K P]
    (G : Form N) (H : Form X) (f : M →ₗ[K] N) (g : N →ₗ[K] X)
    (A : Submodule K X) (i : P →ₗ[K] X) (j : P →ₗ[K] N) : Prop where
  agree : Agree H G i j
  orth : ∀ p, (∀ m, G.B (j p) (f m) = 0) → ∃ d : N,
    (∀ m, G.B d (f m) = 0) ∧ i p = g d
  inside : ∀ p, i p ∈ A → j p ∈ f.range

private theorem grow_chart {M N X P : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup X] [Module K X]
    [AddCommGroup P] [Module K P] [Finite P] [Infinite M]
    {G : Form N} {H : Form X} {f : M →ₗ[K] N} {g : N →ₗ[K] X}
    {A : Submodule K X} {i : P →ₗ[K] X} {j : P →ₗ[K] N}
    (h : GoodChart G H f g A i j)
    (hf : Function.Injective ((f.dualMap.comp G.B).comp f))
    (ha : ∀ x ∈ A, ∀ d, (∀ m, G.B d (f m) = 0) → H.B x (g d) = 0)
    {x : X} (hx : x ∈ A) (hx' : x ∉ i.range) :
    ∃ y : M, GoodChart G H f g A (appendL i x) (appendL j (f y)) := by
  let t := f.dualMap.comp G.B
  let s : Set M := (t ∘ f) ⁻¹' Set.range (t ∘ j)
  have hs : s.Finite := Set.Finite.of_finite_image
    ((Set.finite_range (t ∘ j)).subset (by rintro _ ⟨y,hy,rfl⟩; exact hy))
    hf.injOn
  obtain ⟨y,hy,hpair⟩ := dual_image_avoid ((j.dualMap.comp G.B).comp f) (i.dualMap (H.B x))
    s hs (by
      intro p hp
      obtain ⟨d,hd,he⟩ := h.orth p (fun m => by
        rw [G.symm]
        exact hp m)
      change H.B x (i p) = 0
      rw [he]
      exact ha x hx d hd)
  have hyn : f y ∉ j.range := fun ⟨p,hp⟩ => hy ⟨p, congrArg t hp⟩
  have hB (p : P) : H.B x (i p) = G.B (f y) (j p) :=
    (congrArg (fun l : Module.Dual K P => l p) hpair).symm
  refine ⟨y, append_agree h.agree hx' hyn hB, ?_, ?_⟩
  · rintro ⟨p,k⟩ hp
    rcases zero_or_one k with rfl | rfl
    · simpa using h.orth p (by simpa using hp)
    · exfalso
      apply hy
      refine ⟨p, LinearMap.ext (fun m => ?_)⟩
      change G.B (j p) (f m) = G.B (f y) (f m)
      have hm := hp m
      simp only [appendL_apply, one_smul, map_add, LinearMap.add_apply] at hm
      exact add_right_cancel (hm.trans (two_add (G.B (f y) (f m))).symm)
  · rintro ⟨p,k⟩ hp
    simp only [appendL_apply] at hp ⊢
    have hp' : i p ∈ A := by
      have hh := A.sub_mem hp (A.smul_mem k hx)
      rwa [add_sub_cancel_right] at hh
    exact f.range.add_mem (h.inside p hp') (f.range.smul_mem k (LinearMap.mem_range_self f y))

private theorem grow_many {M N X : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup X] [Module K X] [Infinite M]
    {G : Form N} {H : Form X} {f : M →ₗ[K] N} {g : N →ₗ[K] X} {A : Submodule K X}
    (hf : Function.Injective ((f.dualMap.comp G.B).comp f))
    (ha : ∀ x ∈ A, ∀ d, (∀ m, G.B d (f m) = 0) → H.B x (g d) = 0)
    {R : Prop} (s : Finset X) :
    (∀ x ∈ s, x ∈ A) →
    ∀ {P : Type u} [AddCommGroup P] [Module K P] [Finite P]
      {i : P →ₗ[K] X} {j : P →ₗ[K] N}, GoodChart G H f g A i j →
      (∀ {Q : Type u} [AddCommGroup Q] [Module K Q] [Finite Q]
        {i' : Q →ₗ[K] X} {j' : Q →ₗ[K] N}, GoodChart G H f g A i' j' →
        (∀ p, ∃ q, i' q = i p ∧ j' q = j p) → (∀ x ∈ s, x ∈ i'.range) → R) → R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h P _ _ _ i j hi hr
    exact hr hi (fun p => ⟨p,rfl,rfl⟩) (by simp)
  | insert x s hx ih =>
    intro h P _ _ _ i j hi hr
    have hs : ∀ z ∈ s, z ∈ A := fun z hz => h z (Finset.mem_insert_of_mem hz)
    by_cases hxi : x ∈ i.range
    · refine ih hs hi (fun hj hmap hs' => hr hj hmap ?_)
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · obtain ⟨p,hp⟩ := hxi
        obtain ⟨q,hq,_⟩ := hmap p
        exact ⟨q,hq.trans hp⟩
      · exact hs' z hz
    · obtain ⟨y, hy⟩ := grow_chart hi hf ha (h x (Finset.mem_insert_self x s)) hxi
      refine ih hs hy (fun hj hmap hs' => hr hj (fun p => ?_) ?_)
      · obtain ⟨q,hq,hq'⟩ := hmap (p,0)
        exact ⟨q,by simpa using hq,by simpa using hq'⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · obtain ⟨q,hq,_⟩ := hmap (0,1)
          exact ⟨q,by simpa using hq⟩
        · exact hs' z hz

private theorem coheir_geometry {M N X : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup X] [Module K X]
    [Infinite M] [Infinite N] [Infinite X] [Lang.{u}.Structure N] [Lang.{u}.Structure X]
    {F : Form M} {G : Form N} {H : Form X} [Presentation N G] [Presentation X H]
    (hf : F.NonDeg) (hg : G.NonDeg) (hh : H.NonDeg)
    (f : M →ₗ[K] N) (g : N →ₗ[K] X) (hgi : Function.Injective g)
    (hfB : ∀ x y, G.B (f x) (f y) = F.B x y)
    (hgB : ∀ x y, H.B (g x) (g y) = G.B x y)
    {n : ℕ} (a : Fin n → X)
    (he : ∀ d, g d ∈ Submodule.span K (Set.range a) → d ∈ f.range)
    (ha : ∀ x ∈ Submodule.span K (Set.range a), ∀ d, (∀ m, G.B d (f m) = 0) →
      H.B x (g d) = 0)
    {m : ℕ} (φ : Lang.{u}.Formula (Fin n ⊕ Fin m)) (b : Fin m → N)
    (hr : φ.Realize (Sum.elim a (g ∘ b))) :
    ∃ a₀ : Fin n → M, φ.Realize (Sum.elim (f ∘ a₀) b) := by
  classical
  let A := Submodule.span K (Set.range a)
  let R := Submodule.span K (Set.range b)
  letI : Module.Finite K R := Module.Finite.span_of_finite K (Set.finite_range b)
  letI : Finite R := Module.finite_of_finite K
  have good : GoodChart G H f g A (g.comp R.subtype) R.subtype :=
    ⟨⟨hgi.comp Subtype.val_injective, Subtype.val_injective, fun p q => hgB p q⟩,
      fun p hp => ⟨p,hp,rfl⟩,
      fun p hp => he p hp⟩
  have ht : Function.Injective ((f.dualMap.comp G.B).comp f) := by
    intro x y h
    apply hf
    ext t
    have hp := congrArg (fun l : Module.Dual K M => l t) h
    change G.B (f x) (f t) = G.B (f y) (f t) at hp
    rwa [hfB, hfB] at hp
  let s : Finset X := Finset.univ.image a
  have hsa (x : X) (hx : x ∈ s) : x ∈ A := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact Submodule.subset_span (Set.mem_range_self k)
  refine grow_many ht ha s hsa good ?_
  intro Q _ _ _ i' j' hgood hmap hall
  have h_a (k : Fin n) : ∃ q : Q, i' q = a k :=
    hall _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  choose aa haa using h_a
  have h_f (k : Fin n) : ∃ z : M, f z = j' (aa k) :=
    hgood.inside (aa k) (by rw [haa]; exact Submodule.subset_span (Set.mem_range_self k))
  choose a₀ ha₀ using h_f
  have h_b (k : Fin m) : ∃ q : Q, i' q = g (b k) ∧ j' q = b k := by
    let p : R := ⟨b k, Submodule.subset_span (Set.mem_range_self k)⟩
    obtain ⟨q,hq,hq'⟩ := hmap p
    exact ⟨q,hq,hq'⟩
  choose bb hbb using h_b
  have h₁ : (i' : Q → X) ∘ Sum.elim aa bb = Sum.elim a (g ∘ b) := by
    funext k
    cases k with
    | inl k => exact haa k
    | inr k => exact (hbb k).1
  have h₂ : (j' : Q → N) ∘ Sum.elim aa bb = Sum.elim (f ∘ a₀) b := by
    funext k
    cases k with
    | inl k => exact (ha₀ k).symm
    | inr k => exact (hbb k).2
  have hs := diagram_formula hh hg hgood.agree φ (Sum.elim aa bb)
  rw [h₁,h₂] at hs
  exact ⟨a₀, hs.mp hr⟩

private theorem allCoheirs : AllInvariantTypesAreCoheirs T.{u} := by
  intro M _ hM N _ f r X _ g n a inv
  letI : M ⊨ T.{u} := hM
  letI : N ⊨ T.{u} := f.elementarilyEquivalent.theory_model_iff.mp hM
  letI : X ⊨ T.{u} := g.elementarilyEquivalent.theory_model_iff.mp (inferInstance : N ⊨ T.{u})
  letI : Laws M := modelLaws
  letI : Laws N := modelLaws
  letI : Laws X := modelLaws
  letI : Infinite M := modelInfinite
  letI : Infinite N := modelInfinite
  letI : Infinite X := modelInfinite
  intro m φ b hφ
  let fm := embLin (F := modelForm (V := M)) (G := modelForm (V := N)) f
  let gn := embLin (F := modelForm (V := N)) (G := modelForm (V := X)) g
  exact coheir_geometry modelND modelND modelND fm gn g.injective
    (emb_pair (F := modelForm) (G := modelForm) f)
    (emb_pair (F := modelForm) (G := modelForm) g)
    a
    (fun _ hd => invariant_eq (F := modelForm) (G := modelForm) (H := modelForm) modelND r inv hd)
    (fun _ hv _ hd => invariant_orth (F := modelForm) (G := modelForm) (H := modelForm)
      modelND modelND r inv hd hv) φ b hφ

private theorem compare_ker {P V W : Type u} [AddCommGroup P] [Module K P] [Finite P]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Infinite V] [Infinite W]
    [Lang.{u}.Structure V] [Lang.{u}.Structure W] {F : Form V} {G : Form W}
    [Presentation V F] [Presentation W G] (hf : F.NonDeg) (hg : G.NonDeg)
    (i : P →ₗ[K] V) (j : P →ₗ[K] W) (hker : i.ker = j.ker)
    (hB : ∀ p q, F.B (i p) (i q) = G.B (j p) (j q))
    {α : Type*} (φ : Lang.{u}.Formula α) (v : α → P) :
    φ.Realize (i ∘ v) ↔ φ.Realize (j ∘ v) := by
  let Q := P ⧸ i.ker
  letI : Finite Q := Finite.of_surjective _ i.ker.mkQ_surjective
  let ii := i.ker.liftQ i le_rfl
  let jj := i.ker.liftQ j hker.le
  have hi : Function.Injective ii := LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot' _ _ rfl)
  have hj : Function.Injective jj := LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot' _ _ hker)
  have hp (p q : Q) : F.B (ii p) (ii q) = G.B (jj p) (jj q) := by
    obtain ⟨p,rfl⟩ := i.ker.mkQ_surjective p
    obtain ⟨q,rfl⟩ := i.ker.mkQ_surjective q
    exact hB p q
  exact diagram_formula hf hg ⟨hi,hj,hp⟩ φ (i.ker.mkQ ∘ v)

private abbrev Tri (V : Type u) := V × V × V

private def tri {X V : Type u} [AddCommGroup X] [Module K X] [AddCommGroup V] [Module K V]
    (a b c : X →ₗ[K] V) : X →ₗ[K] Tri V := a.prod (b.prod c)

private def triForm {V : Type u} [AddCommGroup V] [Module K V] (F : Form V) : Form (Tri V) :=
  inclForm F (inclForm F F)

private theorem triND {V : Type u} [AddCommGroup V] [Module K V] {F : Form V}
    (h : F.NonDeg) : (triForm F).NonDeg := inclND h (inclND h h)

private def rot {V : Type u} [AddCommGroup V] [Module K V] : Tri V →ₗ[K] Tri V :=
  tri ((LinearMap.snd K V V).comp (LinearMap.snd K V (V × V))) (LinearMap.fst K V (V × V))
    ((LinearMap.fst K V V).comp (LinearMap.snd K V (V × V)))

private def rotate {V : Type u} [AddCommGroup V] [Module K V] :
    Tri (Tri V) →ₗ[K] Tri (Tri V) :=
  tri (rot.comp (LinearMap.fst K (Tri V) (Tri V × Tri V)))
    ((LinearMap.fst K (Tri V) (Tri V)).comp (LinearMap.snd K (Tri V) (Tri V × Tri V)))
    (rot.comp ((LinearMap.snd K (Tri V) (Tri V)).comp
      (LinearMap.snd K (Tri V) (Tri V × Tri V))))

private theorem rotate_apply {V : Type u} [AddCommGroup V] [Module K V]
    (v : Tri (Tri V)) : rotate v =
      ((v.1.2.2,v.1.1,v.1.2.1), v.2.1, (v.2.2.2.2,v.2.2.1,v.2.2.2.1)) := rfl

private theorem triForm_apply {V : Type u} [AddCommGroup V] [Module K V]
    (F : Form V) (v w : Tri V) :
    (triForm F).B v w = F.B v.1 w.1 + (F.B v.2.1 w.2.1 + F.B v.2.2 w.2.2) := rfl

private theorem rotate_B {V : Type u} [AddCommGroup V] [Module K V]
    (F : Form V) (v w : Tri (Tri V)) :
    (triForm (triForm F)).B (rotate v) (rotate w) = (triForm (triForm F)).B v w := by
  simp only [rotate_apply, triForm_apply]
  ac_rfl

private theorem rotate_three {V : Type u} [AddCommGroup V] [Module K V] (v : Tri (Tri V)) :
    rotate (rotate (rotate v)) = v := rfl

private theorem self_add {V : Type u} [AddCommGroup V] [Module K V] (x : V) : x + x = 0 := by
  rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]

private theorem add_eq_zero_K {V : Type u} [AddCommGroup V] [Module K V] (x y : V) :
    x + y = 0 ↔ x = y := by
  exact ⟨fun h => add_right_cancel (h.trans (self_add y).symm), fun h => h ▸ self_add x⟩

private theorem negK (x : K) : -x = x :=
  (eq_neg_of_add_eq_zero_right (two_add x)).symm

private theorem cyclic_edge {C V : Type u} [AddCommGroup C] [Module K C] [Finite C]
    [AddCommGroup V] [Module K V] [Infinite V] [Lang.{u}.Structure V]
    {F : Form V} [Presentation V F] (hf : F.NonDeg)
    (a b r : C →ₗ[K] V) (hB : ∀ x y, F.B (a x) (a y) = F.B (b x) (b y))
    (hrB : ∀ x y, F.B (b x) (r y) = F.B (a x) (r y))
    (hr : ∀ x y, a x = b y → r x = a x ∧ r y = b y ∧ a y = b y ∧ b x = a x)
    {m : ℕ} (v : Fin m → C) (φ : Lang.{u}.Formula (Fin m ⊕ Fin m)) :
    let G := triForm (triForm F)
    letI : Lang.{u}.Structure (Tri (Tri V)) := structureOf G.B
    ∃ c : Fin m → Tri (Tri V), ∀ k : Fin 3,
      φ.Realize (Sum.elim (a ∘ v) (b ∘ v)) ↔
        φ.Realize (Sum.elim ((fun x => (rotate^[k.val]) x) ∘ c)
          ((fun x => (rotate^[k.val + 1]) x) ∘ c)) := by
  let G := triForm (triForm F)
  letI : Lang.{u}.Structure (Tri (Tri V)) := structureOf G.B
  letI : Presentation (Tri (Tri V)) G := presentationOf G
  letI : Infinite (Tri (Tri V)) := Infinite.of_injective
    (fun x : V => (((x,0,0),(0,0,0),(0,0,0)) : Tri (Tri V)))
      (fun _ _ h => congrArg (fun x => x.1.1) h)
  let l := a - r
  let k₀ := tri (tri a r b) (tri a l r) (tri l 0 0)
  let k₁ := rotate.comp k₀
  let i := a.coprod b
  let j := k₀.coprod k₁
  have k₀app (x : C) : k₀ x = ((a x,r x,b x),(a x,l x,r x),(l x,0,0)) := rfl
  have k₁app (x : C) : k₁ x = ((b x,a x,r x),(a x,l x,r x),(0,l x,0)) := rfl
  have hj : i.ker = j.ker := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [LinearMap.mem_ker, i, j, LinearMap.coprod_apply, add_eq_zero_K]
    constructor
    · intro h
      obtain ⟨hx,hy,hy',hx'⟩ := hr x y h
      simp [k₀app,k₁app,l,hx,hy,hy',hx',h]
    · intro h
      exact congrArg (fun p : Tri (Tri V) => p.1.1) h
  have expand (x y : C) :
      F.B (l x) (l y) = F.B (a x) (a y) + F.B (a x) (r y) +
        (F.B (r x) (a y) + F.B (r x) (r y)) := by
    change F.B (a x - r x) (a y - r y) = _
    rw [map_sub (F.B (a x - r x)), map_sub F.B]
    simp only [LinearMap.sub_apply, sub_eq_add_neg, LinearMap.add_apply, LinearMap.neg_apply, negK]
    ring
  have middle (x y : C) :
      F.B (a x) (a y) + (F.B (l x) (l y) + F.B (r x) (r y)) =
        F.B (a x) (r y) + F.B (r x) (a y) := by
    rw [expand]
    linear_combination two_add (F.B (a x) (a y)) + two_add (F.B (r x) (r y))
  have self (x y : C) : G.B (k₀ x) (k₀ y) = F.B (a x) (a y) := by
    simp only [G, k₀app, triForm_apply, map_zero, LinearMap.zero_apply, add_zero, ← hB, middle]
    rw [expand]
    linear_combination two_add (F.B (a x) (a y)) + two_add (F.B (r x) (r y)) +
      two_add (F.B (a x) (r y)) + two_add (F.B (r x) (a y))
  have cross (x y : C) : G.B (k₀ x) (k₁ y) = F.B (a x) (b y) := by
    simp only [G, k₀app, k₁app, triForm_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      hrB, middle]
    linear_combination two_add (F.B (a x) (r y)) + two_add (F.B (r x) (a y))
  have hp (p q : C × C) : F.B (i p) (i q) = G.B (j p) (j q) := by
    have hself (x y : C) : G.B (k₁ x) (k₁ y) = F.B (b x) (b y) := by
      change (triForm (triForm F)).B (rotate (k₀ x)) (rotate (k₀ y)) = _
      rw [rotate_B, self, hB]
    have hcross (x y : C) : G.B (k₁ x) (k₀ y) = F.B (b x) (a y) := by
      rw [G.symm, cross, F.symm]
    simp [i,j,LinearMap.coprod_apply, map_add, LinearMap.add_apply, self, cross, hself, hcross]
  let w : Fin m ⊕ Fin m → C × C := Sum.elim (fun t => (v t,0)) (fun t => (0,v t))
  have eqi : (i : C × C → V) ∘ w = Sum.elim (a ∘ v) (b ∘ v) := by
    funext t; cases t <;> simp [i,w,Function.comp_def]
  have eqj : (j : C × C → Tri (Tri V)) ∘ w = Sum.elim (k₀ ∘ v) (k₁ ∘ v) := by
    funext t; cases t <;> simp [j,w,Function.comp_def]
  have eq0 := compare_ker hf (triND (triND hf)) i j hj hp φ w
  rw [eqi,eqj] at eq0
  let finrot : Tri (Tri V) ↪ₑ[Lang.{u}] Tri (Tri V) :=
    ⟨rotate, fun _ ψ t =>
      (preserve (triND (triND hf)) (triND (triND hf)) (i := LinearMap.id) (j := rotate)
        ⟨fun _ _ h => h, fun x y h => by
          have hh := congrArg (fun z => rotate (rotate z)) h
          simpa only [rotate_three] using hh,
          fun x y => (rotate_B F x y).symm⟩ ψ t).symm⟩
  let c : Fin m → Tri (Tri V) := k₀ ∘ v
  refine ⟨c, ?_⟩
  intro k
  have R (n : ℕ) :
      φ.Realize (Sum.elim ((fun x => (rotate^[n]) x) ∘ c) ((fun x => (rotate^[n+1]) x) ∘ c)) ↔
        φ.Realize (Sum.elim c (k₁ ∘ v)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hr := finrot.map_formula φ
        (Sum.elim ((fun x => (rotate^[n]) x) ∘ c) ((fun x => (rotate^[n+1]) x) ∘ c))
      have he : (finrot : Tri (Tri V) → Tri (Tri V)) ∘
          Sum.elim ((fun x => (rotate^[n]) x) ∘ c) ((fun x => (rotate^[n+1]) x) ∘ c) =
          Sum.elim ((fun x => (rotate^[n+1]) x) ∘ c) ((fun x => (rotate^[n+1+1]) x) ∘ c) := by
        funext t
        cases t with
        | inl t => exact (Function.iterate_succ_apply' (rotate : Tri (Tri V) → Tri (Tri V)) n (c t)).symm
        | inr t => exact (Function.iterate_succ_apply' (rotate : Tri (Tri V) → Tri (Tri V)) (n+1) (c t)).symm
      rw [he] at hr
      exact hr.trans ih
  exact eq0.trans (R k.val).symm

private theorem thin_fibers {C V : Type*} (v : ℕ → C → V) (s : Finset C)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ U ⊆ S, U.Infinite ∧ ∀ c ∈ s,
      (∃ z, ∀ i ∈ U, v i c = z) ∨ ∀ z, {i | i ∈ U ∧ v i c = z}.Finite := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty => exact ⟨S, Set.Subset.rfl, hS, by simp⟩
  | insert c s hcs ih =>
    by_cases h : ∃ z, {i | i ∈ S ∧ v i c = z}.Infinite
    · obtain ⟨z,hz⟩ := h
      obtain ⟨U,hU,hinf,hgood⟩ := ih _ hz
      refine ⟨U,fun i hi => (hU hi).1,hinf,?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Or.inl ⟨z,fun _ hi => (hU hi).2⟩
      · exact hgood _ hd
    · obtain ⟨U,hU,hinf,hgood⟩ := ih _ hS
      refine ⟨U,hU,hinf,?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Or.inr (fun z => (Set.not_infinite.mp (not_exists.mp h z)).subset (fun i hi => ⟨hU hi.1,hi.2⟩))
      · exact hgood _ hd

private theorem aligned {C V : Type u} [AddCommGroup C] [Module K C] [Finite C]
    [AddCommGroup V] [Module K V] (F : Form V) (v : ℕ → C →ₗ[K] V) :
    ∃ p q : ℕ, p < q ∧
      (∀ x y, F.B (v p x) (v p y) = F.B (v q x) (v q y)) ∧
      (∀ x y, v p x = v q y → v p x = v q x ∧ v p y = v q y) := by
  classical
  letI := Fintype.ofFinite C
  let color (i : ℕ) : (C → Bool) × (C → C → K) :=
    (fun x => decide (v i x = 0), fun x y => F.B (v i x) (v i y))
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber color
  let S := color ⁻¹' {d}
  have hS : S.Infinite := Set.infinite_coe_iff.mp hd
  obtain ⟨U,hsub,hU,hu⟩ := thin_fibers (fun i c => v i c) Finset.univ S hS
  let constant (c : C) : Prop := ∃ z, ∀ i ∈ U, v i c = z
  have hf (c : C) (hc : ¬ constant c) (z : V) : {i | i ∈ U ∧ v i c = z}.Finite :=
    ((hu c (Finset.mem_univ c)).resolve_left hc) z
  obtain ⟨p,hp⟩ := hU.nonempty
  let bad (c d : C) : Set ℕ := if constant d then ∅ else {i | i ∈ U ∧ v i d = v p c}
  have hbad (c d : C) : (bad c d).Finite := by
    by_cases h : constant d
    · simp [bad,h]
    · simpa only [bad, if_neg h] using hf d h (v p c)
  have hfin : (Set.Iic p ∪ ⋃ c, ⋃ d, bad c d).Finite :=
    (Set.finite_Iic p).union (Set.finite_iUnion fun c => Set.finite_iUnion (hbad c))
  obtain ⟨q,hq,hqq⟩ := hU.exists_notMem_finite hfin
  have hc : color p = color q := (hsub hp : color p = d).trans (hsub hq : color q = d).symm
  have hzero (c : C) : v p c = 0 ↔ v q c = 0 := by
    have hh := congrArg (fun a => a.1 c) hc
    simpa [color] using hh
  refine ⟨p,q,lt_of_not_ge (fun h => hqq (Or.inl h)),
    fun x y => congrArg (fun e => e.2 x y) hc, ?_⟩
  intro x y hxy
  have hy : constant y := by
    by_contra hh
    apply hqq
    right
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨y,by simp [bad,hh,hq,hxy.symm]⟩⟩
  obtain ⟨z,hz⟩ := hy
  have he : v p y = v q y := (hz p hp).trans (hz q hq).symm
  have he' : v q x = v q y := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← hzero, map_sub, hxy, he, sub_self]
  exact ⟨hxy.trans he'.symm, he⟩

private def cutAt {n m : ℕ} (φ : Lang.{u}.Formula (Fin n ⊕ Fin m))
    (side : Fin m → Fin m ⊕ Fin m) : Lang.{u}.BoundedFormula (Fin m ⊕ Fin m) n :=
  BoundedFormula.relabel (n := n) (Sum.elim Sum.inr (Sum.inl ∘ side)) φ

private theorem cutAt_realize {V : Type u} [Lang.{u}.Structure V] {n m : ℕ}
    (φ : Lang.{u}.Formula (Fin n ⊕ Fin m)) (side : Fin m → Fin m ⊕ Fin m)
    (v : Fin m ⊕ Fin m → V) (x : Fin n → V) :
    (cutAt φ side).Realize v x ↔ φ.Realize (Sum.elim x (v ∘ side)) := by
  unfold cutAt
  rw [BoundedFormula.realize_relabel]
  have e : Sum.elim v (x ∘ Fin.castAdd 0) ∘ Sum.elim Sum.inr (Sum.inl ∘ side) =
      Sum.elim x (v ∘ side) := by
    funext z
    cases z <;> rfl
  have e' : (x ∘ Fin.natAdd n : Fin 0 → V) = default := Subsingleton.elim _ _
  rw [e,e']
  rfl

private def strictFormula {n m : ℕ} (φ : Lang.{u}.Formula (Fin n ⊕ Fin m)) :
    Lang.{u}.Formula (Fin m ⊕ Fin m) :=
  ((cutAt φ Sum.inl).imp (cutAt φ Sum.inr)).alls ⊓
    ((cutAt φ Sum.inr) ⊓ (cutAt φ Sum.inl).not).exs

private theorem strictFormula_realize {V : Type u} [Lang.{u}.Structure V] {n m : ℕ}
    (φ : Lang.{u}.Formula (Fin n ⊕ Fin m)) (p q : Fin m → V) :
    (strictFormula φ).Realize (Sum.elim p q) ↔
      ({a : Fin n → V | φ.Realize (Sum.elim a p)} : Set _) <
        {a | φ.Realize (Sum.elim a q)} := by
  have e : (strictFormula φ).Realize (Sum.elim p q) ↔
      (∀ x, φ.Realize (Sum.elim x p) → φ.Realize (Sum.elim x q)) ∧
      ∃ x, φ.Realize (Sum.elim x q) ∧ ¬ φ.Realize (Sum.elim x p) := by
    simp [strictFormula, BoundedFormula.realize_alls, BoundedFormula.realize_exs,
      cutAt_realize, Function.comp_def]
  rw [e]
  constructor
  · rintro ⟨hs,x,hx,hx'⟩
    exact lt_iff_le_not_ge.mpr ⟨fun _ h => hs _ h, fun hr => hx' (hr hx)⟩
  · intro hs
    exact ⟨fun _ h => hs.le h, Set.exists_of_ssubset hs⟩

private theorem noSOP : ¬ HasSOP T.{u} := by
  classical
  rintro ⟨n,m,φ,V,_,hv,b,hb⟩
  letI : V ⊨ T.{u} := hv
  letI : Laws V := modelLaws
  letI : Infinite V := modelInfinite
  let F : Form V := modelForm
  letI : Presentation V F := modelPresentation
  let C := ULift.{u} (Fin m) → K
  let v (i : ℕ) : C →ₗ[K] V := Fintype.linearCombination K (b i ∘ ULift.down)
  obtain ⟨p,q,hpq,hB,hcol⟩ := aligned F v
  let a := v p
  let d := v q
  let Q := (a-d).ker
  obtain ⟨R,hR⟩ := Submodule.exists_isCompl Q
  let proj := Q.projectionOnto R hR
  let r := a.comp (Q.subtype.comp proj)
  have he (z : Q) : a z = d z := sub_eq_zero.mp z.property
  have hfix (z : C) (hz : a z = d z) : r z = a z := by
    let z' : Q := ⟨z,sub_eq_zero.mpr hz⟩
    change a (proj z').val = a z
    exact congrArg (fun y : Q => a y) (Submodule.projectionOnto_apply_left hR z')
  have hrB (x y : C) : F.B (d x) (r y) = F.B (a x) (r y) := by
    change F.B (d x) (a (proj y)) = F.B (a x) (a (proj y))
    calc
      _ = F.B (d x) (d (proj y)) := congrArg _ (he (proj y))
      _ = _ := (hB x (proj y)).symm
  let G := triForm (triForm F)
  letI : Lang.{u}.Structure (Tri (Tri V)) := structureOf G.B
  let vv (i : Fin m) : C := Pi.single (ULift.up i) 1
  obtain ⟨c,hc⟩ := cyclic_edge (F := F) modelND a d r hB hrB
    (fun x y h => by
      obtain ⟨hx,hy⟩ := hcol x y h
      exact ⟨hfix x hx,(hfix y hy).trans hy,hy,hx.symm⟩) vv (strictFormula φ)
  have eqv (i : ℕ) : (v i : C → V) ∘ vv = b i := by
    funext j
    change Fintype.linearCombination K (b i ∘ ULift.down) (Pi.single (ULift.up j) 1) = b i j
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  have hchain : StrictMono (fun i => {x : Fin n → V | φ.Realize (Sum.elim x (b i))}) :=
    strictMono_nat_of_lt_succ hb
  have orig : (strictFormula φ).Realize (Sum.elim (a ∘ vv) (d ∘ vv)) := by
    change (strictFormula φ).Realize (Sum.elim ((v p : C → V) ∘ vv) ((v q : C → V) ∘ vv))
    rw [eqv, eqv]
    exact (strictFormula_realize φ _ _).mpr (hchain hpq)
  have h0 := (strictFormula_realize φ _ _).mp ((hc 0).mp orig)
  have h1 := (strictFormula_realize φ _ _).mp ((hc 1).mp orig)
  have h2 := (strictFormula_realize φ _ _).mp ((hc 2).mp orig)
  have cycle := h0.trans (h1.trans h2)
  have ee : (fun x : Tri (Tri V) => (rotate^[3]) x) = id := by
    funext t
    exact rotate_three t
  have ee0 : (fun x : Tri (Tri V) => (rotate^[(0 : Fin 3).val]) x) = id := rfl
  have hcycle : ({x : Fin n → Tri (Tri V) | φ.Realize (Sum.elim x c)} : Set _) <
      {x | φ.Realize (Sum.elim x c)} := by
    simpa only [show (2 : Fin 3).val + 1 = 3 by rfl, ee, ee0, Function.id_comp] using cycle
  exact lt_irrefl _ hcycle

theorem result : ∃ (L : FirstOrder.Language.{u,u}) (T : L.Theory),
    T.IsComplete ∧ Unstable T ∧ ¬ HasSOP T ∧ AllInvariantTypesAreCoheirs T :=
  ⟨Lang, T, (by unfold T; exact completeTheory.isComplete _ _), unstable, noSOP, allCoheirs⟩

end SymplecticExample

theorem OMA.solution : type_of% @OMA.S_mo_426149.main := SymplecticExample.result
