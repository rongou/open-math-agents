import OMAReductions.R_VaughtConjecture_vaught_conjecture_R1
import Mathlib

/-!
In a countable language, an uncountable space of finite types gives continuum
many countable models. For the remaining small theories, countable atomic
models form at most one isomorphism class. Every other class realizes a
nonisolated finite type. A countable union argument therefore concentrates
any aleph-one spectrum on one nonisolated type.

For that type, naming a realizing tuple preserves the cardinality of an
infinite family of model classes. This supplies the converse to the reduction
and allows the naming step to be iterated along an infinite chain.

For the model-theoretic context and the classical small-theory restriction,
see Pillay and Tanović, *The number of countable models of first-order theories*,
https://arxiv.org/abs/2508.06854 .
-/

/-! Bound the number of countable models by coding their structures on subsets of ℕ. -/

open FirstOrder FirstOrder.Language VaughtConjecture Cardinal
open scoped Cardinal

namespace VaughtSmallTypes

private theorem structureCard_le_continuum
    {L : FirstOrder.Language.{0, 0}} [Countable L.Symbols] {A : Type} [Countable A] :
    #(L.Structure A) ≤ 𝔠 := by
  classical
  let F := (f : (Σ n, L.Functions n)) × (Fin f.1 → A)
  let R := (r : (Σ n, L.Relations n)) × (Fin r.1 → A)
  have : Countable (Σ n, L.Relations n) := Function.Injective.countable
    (f := (Sum.inr : (Σ n, L.Relations n) → L.Symbols)) Sum.inr_injective
  have : Countable F := inferInstanceAs (Countable (Σ f : (Σ n, L.Functions n), Fin f.1 → A))
  have : Countable R := inferInstanceAs (Countable (Σ r : (Σ n, L.Relations n), Fin r.1 → A))
  let encode (s : L.Structure A) : (F → A) × Set R :=
    (fun x => s.funMap x.1.2 x.2, {x | s.RelMap x.1.2 x.2})
  have hinj : Function.Injective encode := by
    intro s t h
    apply FirstOrder.Language.Structure.ext
    · funext n f x
      exact congrFun (congrArg Prod.fst h) (⟨⟨n, f⟩, x⟩ : F)
    · funext n r x
      exact congrArg (fun z : (F → A) × Set R => (⟨⟨n, r⟩, x⟩ : R) ∈ z.2) h
  have hF : #(F → A) ≤ 𝔠 := by
    simp only [Cardinal.mk_arrow, Cardinal.lift_id]
    calc
      #A ^ #F ≤ 𝔠 ^ #F :=
        Cardinal.power_le_power_right (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
      _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  have hR : #(Set R) ≤ 𝔠 := by
    rw [Cardinal.mk_set, Cardinal.continuum]
    exact Cardinal.power_le_power_left (by simp) Cardinal.mk_le_aleph0
  calc
    _ ≤ #((F → A) × Set R) := Cardinal.mk_le_of_injective hinj
    _ ≤ 𝔠 * 𝔠 := by simpa only [Cardinal.mk_prod, Cardinal.lift_id] using mul_le_mul' hF hR
    _ = 𝔠 := Cardinal.continuum_mul_self

/-- A countable language has at most continuum many countable models of a theory up to isomorphism. -/
theorem numberOfCountableModels_le_continuum
    {L : FirstOrder.Language.{0, 0}} [Countable L.Symbols] (T : L.Theory) :
    numberOfCountableModels.{0, 0, 0} T ≤ Cardinal.continuum.{1} := by
  classical
  let S : Setoid {M : T.ModelType.{0, 0, 0} // Countable M.Carrier} :=
    Setoid.comap (fun M => CategoryTheory.Bundled.mk M.val.Carrier M.val.struc) equivSetoid
  let Q := Quotient S
  change #Q ≤ _
  let rep (q : Q) := q.out
  have hEmb (q : Q) : ∃ f : (rep q).val.Carrier → ℕ, Function.Injective f := by
    let : Countable (rep q).val.Carrier := (rep q).property
    exact Countable.exists_injective_nat _
  choose f hf using hEmb
  let e (q : Q) := Equiv.ofInjective (f q) (hf q)
  let code (q : Q) : (s : Set ℕ) × L.Structure s := ⟨Set.range (f q), (e q).inducedStructure⟩
  have hinj : Function.Injective code := by
    intro q r h
    let bundle (x : (s : Set ℕ) × L.Structure s) : CategoryTheory.Bundled L.Structure :=
      CategoryTheory.Bundled.mk x.1 x.2
    let original (x : Q) : CategoryTheory.Bundled L.Structure :=
      CategoryTheory.Bundled.mk (rep x).val.Carrier (rep x).val.struc
    have hIso (x : Q) : equivSetoid.r (original x) (bundle (code x)) :=
      ⟨(e x).bundledInducedEquiv L⟩
    have hr := hIso r
    rw [← congrArg bundle h] at hr
    have hqr : S.r (rep q) (rep r) :=
      (equivSetoid (L := L)).iseqv.trans (hIso q) ((equivSetoid (L := L)).iseqv.symm hr)
    exact (Quotient.out_eq q).symm.trans ((Quotient.sound hqr).trans (Quotient.out_eq r))
  have hBound : #((s : Set ℕ) × L.Structure s) ≤ 𝔠 := by
    rw [Cardinal.mk_sigma]
    calc
      _ ≤ Cardinal.sum (fun _ : Set ℕ => (𝔠 : Cardinal.{0})) :=
        Cardinal.sum_le_sum _ _ fun _ => structureCard_le_continuum
      _ = _ := by rw [Cardinal.sum_const', Cardinal.mk_set_nat, Cardinal.continuum_mul_self]
  exact (by simpa using Cardinal.lift_mk_le_lift_mk_of_injective hinj :
    #Q ≤ Cardinal.lift.{1} #((s : Set ℕ) × L.Structure s)).trans (Cardinal.lift_le_continuum.mpr hBound)

end VaughtSmallTypes


/-! Cardinal bounds for countable models of a complete type in a finite constant expansion. -/

open FirstOrder FirstOrder.Language Cardinal

noncomputable section

namespace VaughtConjecture

/-- The countable models of `T` with carriers in `Type`. -/
private abbrev CountableModels₀ {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :=
  {M : T.ModelType.{0, 0, 0} // Countable M.Carrier}

/-- Isomorphism classes of `CountableModels₀ T`, as counted by `numberOfCountableModels`. -/
private abbrev CountableClasses₀ {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :=
  Quotient (Setoid.comap
    (fun (M : CountableModels₀ T) ↦ CategoryTheory.Bundled.mk M.val.Carrier M.val.struc)
    equivSetoid)

/-- Countable model classes whose chosen representative realizes `p`. -/
private abbrev RealizingClasses₀ {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {n : ℕ}
    (p : T.CompleteType (Fin n)) :=
  {q : CountableClasses₀ T // p ∈ T.realizedTypes q.out.val (Fin n)}

variable {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {n : ℕ} (p : T.CompleteType (Fin n))

private def forgetModel (M : CountableModels₀ p.toTheory) : CountableModels₀ T :=
  ⟨(M.val.subtheoryModel p.subset).reduct (L.lhomWithConstants (Fin n)), M.property⟩

private def nameTuple (M : CountableModels₀ p.toTheory) : Fin n → (forgetModel p M).val :=
  fun i => (L.con i : M.val)

private theorem typeOf_nameTuple (M : CountableModels₀ p.toTheory) :
    T.typeOf (nameTuple p M) = p := by
  apply SetLike.ext
  intro φ
  rw [Theory.CompleteType.mem_typeOf]
  have h := @Formula.realize_equivSentence_symm_con L (M.val : Type) (forgetModel p M).val.struc
    (Fin n) M.val.struc (@LHom.isExpansionOn_reduct _ _ (L.lhomWithConstants (Fin n)) _ M.val.struc) φ
  exact h.trans ((p.isMaximal.isComplete.realize_sentence_iff φ M.val).trans
    (p.isMaximal.mem_iff_models φ).symm)

private def nameModel (M : CountableModels₀ T)
    (a : Fin n → M.val) (ha : T.typeOf a = p) : CountableModels₀ p.toTheory := by
  letI : (constantsOn (Fin n)).Structure M.val := constantsOn.structure a
  haveI : M.val ⊨ p.toTheory := Theory.model_iff_subset_completeTheory.2 (by
    change p.toTheory ⊆ (T.typeOf a).toTheory
    rw [ha])
  exact ⟨Theory.ModelType.of _ M.val, M.property⟩

private def forgetIso {M N : CountableModels₀ p.toTheory} (e : M.val ≃[L[[Fin n]]] N.val) :
    (forgetModel p M).val ≃[L] (forgetModel p N).val where
  toEquiv := e.toEquiv
  map_fun' := fun {_} f x => e.map_fun' (Sum.inl f) x
  map_rel' := fun {_} r x => e.map_rel' (Sum.inl r) x

private def nameIso {M N : CountableModels₀ T} (e : M.val ≃[L] N.val)
    (a : Fin n → M.val) (ha : T.typeOf a = p)
    (b : Fin n → N.val) (hb : T.typeOf b = p) (h : ∀ i, e (a i) = b i) :
    (nameModel p M a ha).val ≃[L[[Fin n]]] (nameModel p N b hb).val where
  toEquiv := e.toEquiv
  map_fun' := by
    intro k f x
    rcases f with f | c
    · exact e.map_fun' f x
    · cases k with
      | zero => exact h c
      | succ k => exact isEmptyElim c
  map_rel' := by
    intro k r x
    rcases r with r | c
    · exact e.map_rel' r x
    · exact isEmptyElim c

private def canonicalPointedIso (M : CountableModels₀ p.toTheory) :
    (nameModel p (forgetModel p M) (nameTuple p M) (typeOf_nameTuple p M)).val ≃[L[[Fin n]]] M.val where
  toEquiv := _root_.Equiv.refl M.val
  map_fun' := by
    intro k f x
    rcases f with f | c
    · rfl
    · cases k with
      | zero =>
        exact (@funMap_eq_coe_constants L[[Fin n]] M.val M.val.struc (L.con c) _).symm
      | succ k => exact isEmptyElim c
  map_rel' := by
    intro k r x
    rcases r with r | c
    · rfl
    · exact isEmptyElim c

private theorem typeOf_pushforward {M N : CountableModels₀ T} (e : M.val ≃[L] N.val)
    (a : Fin n → M.val) : T.typeOf (e ∘ a) = T.typeOf a := by
  apply SetLike.ext
  intro φ
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact StrongHomClass.realize_formula e (Formula.equivSentence.symm φ)

private def forgetClass : CountableClasses₀ p.toTheory → CountableClasses₀ T :=
  Quotient.map' (forgetModel p) (fun _ _ h => h.map (forgetIso p))

private theorem realizes_type_of_forgetClass (q : CountableClasses₀ p.toTheory) :
    p ∈ T.realizedTypes (forgetClass p q).out.val (Fin n) := by
  refine Quotient.inductionOn q ?_
  intro M
  let N := (forgetClass p (Quotient.mk'' M)).out
  have h : Quotient.mk'' (forgetModel p M) = (Quotient.mk'' N : CountableClasses₀ T) :=
    (Quotient.out_eq (forgetClass p (Quotient.mk'' M))).symm
  obtain ⟨e⟩ := Quotient.exact h
  exact ⟨e ∘ nameTuple p M, (typeOf_pushforward e _).trans (typeOf_nameTuple p M)⟩

private def forgetToRealizing (q : CountableClasses₀ p.toTheory) : RealizingClasses₀ p :=
  ⟨forgetClass p q, realizes_type_of_forgetClass p q⟩

private theorem forgetToRealizing_surjective :
    Function.Surjective (forgetToRealizing p) := by
  intro q
  obtain ⟨a, ha⟩ := q.property
  refine ⟨Quotient.mk'' (nameModel p q.val.out a ha), Subtype.ext ?_⟩
  exact Quotient.out_eq q.val

private abbrev PointedRepresentatives :=
  Σ q : RealizingClasses₀ p, {a : Fin n → q.val.out.val // T.typeOf a = p}

private def classOfTuple (x : PointedRepresentatives p) : CountableClasses₀ p.toTheory :=
  Quotient.mk'' (nameModel p x.1.val.out x.2.val x.2.property)

private theorem classOfTuple_surjective : Function.Surjective (classOfTuple p) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro M
  let r := forgetToRealizing p (Quotient.mk'' M)
  have h : (Quotient.mk'' r.val.out : CountableClasses₀ T) = Quotient.mk'' (forgetModel p M) :=
    Quotient.out_eq r.val
  obtain ⟨e⟩ := Quotient.exact h
  let a := e.symm ∘ nameTuple p M
  have ha : T.typeOf a = p := (typeOf_pushforward e.symm _).trans (typeOf_nameTuple p M)
  refine ⟨⟨r, a, ha⟩, Quotient.sound ⟨?_⟩⟩
  exact (canonicalPointedIso p M).comp
    (nameIso p e a ha (nameTuple p M) (typeOf_nameTuple p M) (fun i => e.apply_symm_apply _))

/-- Every countable model class realizing `p` is the reduct of some countable model of `p`. -/
theorem countable_realizingClasses_le_numberOfCountableModels :
    #(RealizingClasses₀ p) ≤ numberOfCountableModels.{0, 0, 0} p.toTheory :=
  Cardinal.mk_le_of_surjective (forgetToRealizing_surjective p)

/-- The expansions of each reduct class are covered by the tuples in one countable representative. -/
theorem numberOfCountableModels_le_countable_realizingClasses_mul_aleph0 :
    numberOfCountableModels.{0, 0, 0} p.toTheory ≤ #(RealizingClasses₀ p) * ℵ₀ := by
  refine (Cardinal.mk_le_of_surjective (classOfTuple_surjective p)).trans ?_
  rw [PointedRepresentatives, Cardinal.mk_sigma]
  let f : RealizingClasses₀ p → Cardinal.{0} :=
    fun q => #{a : Fin n → q.val.out.val // T.typeOf a = p}
  change Cardinal.sum f ≤ _
  have hf : (⨆ q, Cardinal.lift.{1} (f q)) ≤ ℵ₀ := by
    refine ciSup_le' fun q => Cardinal.lift_le_aleph0.mpr ?_
    let _ : Countable q.val.out.val.Carrier := q.val.out.property
    exact Cardinal.mk_le_aleph0
  exact (Cardinal.sum_le_lift_mk_mul_iSup_lift f).trans
    (by simpa only [Cardinal.lift_uzero] using mul_le_mul_right hf (#(RealizingClasses₀ p)))

/-- If infinitely many reduct classes realize `p`, naming a realizing tuple preserves the count. -/
theorem numberOfCountableModels_eq_countable_realizingClasses
    (h : ℵ₀ ≤ #(RealizingClasses₀ p)) :
    numberOfCountableModels.{0, 0, 0} p.toTheory = #(RealizingClasses₀ p) := by
  apply le_antisymm _ (countable_realizingClasses_le_numberOfCountableModels p)
  exact (numberOfCountableModels_le_countable_realizingClasses_mul_aleph0 p).trans
    (by rw [mul_comm, Cardinal.aleph0_mul_eq h])


end VaughtConjecture

/-! Concentration on one nonisolated finite type, using countably many type spaces. -/
namespace VaughtFibres
open FirstOrder FirstOrder.Language VaughtConjecture Cardinal
open scoped Cardinal
private abbrev isoSetoid {L : FirstOrder.Language.{0,0}} (T : L.Theory) :
    Setoid {M : T.ModelType.{0,0,0} // Countable M.Carrier} :=
  Setoid.comap (fun M ↦ CategoryTheory.Bundled.mk M.val.Carrier M.val.struc) equivSetoid
private abbrev Classes {L : FirstOrder.Language.{0,0}} (T : L.Theory) := Quotient (isoSetoid T)
private abbrev Isolated {L : FirstOrder.Language.{0,0}} {T : L.Theory} {n : ℕ}
    (p : T.CompleteType (Fin n)) : Prop :=
  ∃ φ : L[[Fin n]].Sentence, φ ∈ p ∧ ∀ q : T.CompleteType (Fin n), φ ∈ q → q=p
private abbrev Atomic {L : FirstOrder.Language.{0,0}} {T : L.Theory} (M : T.ModelType.{0,0,0}) : Prop :=
  ∀ (n : ℕ) (v : Fin n → M), Isolated (T.typeOf v)
private abbrev fibre {L : FirstOrder.Language.{0,0}} {T : L.Theory} {n : ℕ}
    (p : T.CompleteType (Fin n)) : Set (Classes T) :=
  {q | p ∈ T.realizedTypes q.out.val (Fin n)}

theorem concentrated {L : FirstOrder.Language.{0,0}} (T : L.Theory)
    (total : numberOfCountableModels.{0,0,0} T = ℵ₁)
    (small : ∀ n, Countable (T.CompleteType (Fin n)))
    (uniqueAtomic : ∀ (M N : T.ModelType.{0,0,0}), Countable M → Countable N →
      Atomic M → Atomic N → Nonempty (M ≃[L] N)) :
    ∃ (n : ℕ) (p : T.CompleteType (Fin n)), ¬ Isolated p ∧ #(fibre p) = ℵ₁ := by
  classical
  let atom : Set (Classes T) := {q | Atomic q.out.val}
  have hA : atom.Subsingleton := by
    intro q hq r hr
    have he := uniqueAtomic q.out.val r.out.val q.out.property r.out.property hq hr
    have hh := @Quotient.sound _ (isoSetoid T) q.out r.out he
    simpa using hh
  let piece (n : ℕ) (p : T.CompleteType (Fin n)) : Set (Classes T) :=
    if Isolated p then ∅ else fibre p
  by_contra none
  have allBad (n : ℕ) (p : T.CompleteType (Fin n)) (h : ¬ Isolated p) : #(fibre p) ≠ ℵ₁ :=
    fun e => none ⟨n,p,h,e⟩
  have hp (n : ℕ) (p : T.CompleteType (Fin n)) : (piece n p).Countable := by
    dsimp only [piece]
    split_ifs with h
    · exact Set.countable_empty
    · apply Cardinal.le_aleph0_iff_set_countable.mp
      apply Cardinal.lt_aleph_one_iff.mp
      have le : #(fibre p) ≤ #(Classes T) := mk_le_of_injective Subtype.val_injective
      exact lt_of_le_of_ne (le.trans_eq total) (allBad n p h)
  have hc : (atom ∪ ⋃ n, ⋃ p, piece n p).Countable := hA.countable.union
    (Set.countable_iUnion fun n => by
      let _ := small n
      exact Set.countable_iUnion (hp n))
  have cover : (Set.univ : Set (Classes T)) ⊆ atom ∪ ⋃ n, ⋃ p, piece n p := by
    intro q _
    by_cases hq : Atomic q.out.val
    · exact Or.inl hq
    · change ¬ ∀ (n : ℕ) (v : Fin n → q.out.val), Isolated (T.typeOf v) at hq
      obtain ⟨n,hn⟩ := not_forall.mp hq
      obtain ⟨v,hv⟩ := not_forall.mp hn
      right
      apply Set.mem_iUnion.mpr
      refine ⟨n,Set.mem_iUnion.mpr ⟨T.typeOf v,?_⟩⟩
      simp only [piece, if_neg hv]
      exact ⟨v,rfl⟩
  have c := Set.countable_univ_iff.mp (hc.mono cover)
  have finalBound := Cardinal.mk_le_aleph0_iff.mpr c
  change numberOfCountableModels.{0,0,0} T ≤ ℵ₀ at finalBound
  rw [total] at finalBound
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) finalBound
end VaughtFibres


namespace OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1
open FirstOrder FirstOrder.Language VaughtConjecture VaughtFibres Cardinal
open scoped Cardinal

private abbrev ScatteredTypes {L : FirstOrder.Language.{0,0}} (T : L.Theory) (n : ℕ) : Prop :=
  ∀ S : Set (T.CompleteType (Fin n)), S.Nonempty →
    ∃ p ∈ S, ∃ φ : L[[Fin n]].Sentence, φ ∈ p ∧ ∀ q ∈ S, φ ∈ q → q = p

/-- Count finite types by choosing a representative of each countable model class. -/
def H1 : Prop := ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols →
  ∀ (T : L.Theory) (n : ℕ), lift.{1} #(T.CompleteType (Fin n)) ≤ numberOfCountableModels.{0,0,0} T * ℵ₀

/-- An uncountable finite-type space contains Cantor space; countable type spaces are scattered. -/
def H2 : Prop := ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols →
  ∀ (T : L.Theory) (n : ℕ), (¬ Countable (T.CompleteType (Fin n)) →
    continuum.{0} ≤ #(T.CompleteType (Fin n))) ∧
    (Countable (T.CompleteType (Fin n)) ↔ ScatteredTypes T n)

/-- Two countable atomic models of a complete theory are isomorphic. -/
def H3 : Prop := ∀ {L : FirstOrder.Language.{0,0}} (T : L.Theory), T.IsComplete →
  ∀ M N : T.ModelType.{0,0,0}, Countable M → Countable N →
    Atomic M → Atomic N → Nonempty (M ≃[L] N)

/-- In the remaining case, rule out an aleph-one family realizing a single nonisolated type. -/
def H4 : Prop := ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols →
  ∀ (T : L.Theory), T.IsComplete → ℵ₁ < continuum.{1} → (∀ n, ScatteredTypes T n) →
    ∀ (n : ℕ) (p : T.CompleteType (Fin n)), ¬ Isolated p → #(fibre p) ≠ ℵ₁

theorem main : H1 → H2 → H3 → H4 → OMA.R_VaughtConjecture_vaught_conjecture_R1.H2 := by
  intro incidence topology atomic exclude L hL T hT hCH htotal
  have small (n : ℕ) : Countable (T.CompleteType (Fin n)) := by
    by_contra h
    have lower := (topology hL T n).1 h
    have upper := incidence hL T n
    rw [htotal,aleph_mul_aleph0] at upper
    exact hCH.not_ge ((continuum_le_lift.mpr lower).trans upper)
  obtain ⟨n,p,hnon,heq⟩ := concentrated T htotal small (atomic T hT)
  exact exclude hL T hT hCH (fun n => (topology hL T n).2.mp (small n)) n p hnon heq

end OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1

namespace OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1
open FirstOrder FirstOrder.Language VaughtConjecture VaughtFibres Cardinal
open scoped Cardinal

/-- Applying the original assertion to the theory of a named tuple recovers the fibre assertion. -/
theorem necessary (target : OMA.R_VaughtConjecture_vaught_conjecture_R1.H2) : H4 := by
  intro L hL T _ hCH _ n p _ heq
  let _ := hL
  have inf : ℵ₀ ≤ #(RealizingClasses₀ p) := by
    change ℵ₀ ≤ #(fibre p)
    rw [heq]; exact aleph0_lt_aleph_one.le
  have same := numberOfCountableModels_eq_countable_realizingClasses p inf
  exact target (L := L[[Fin n]]) (by infer_instance) p.isMaximal.isComplete hCH (same.trans heq)

/-- Naming a nonisolated type preserves a hypothetical aleph-one spectrum, and this can be iterated. -/
theorem expansion_chain (incidence : H1) (topology : H2) (atomic : H3)
    {L : FirstOrder.Language.{0,0}} (hL : Countable L.Symbols) (T : L.Theory) (hT : T.IsComplete)
    (hCH : ℵ₁ < continuum.{1}) (heq : numberOfCountableModels.{0,0,0} T = ℵ₁) :
    ∃ C : ℕ → (Σ K : FirstOrder.Language.{0,0}, K.Theory), C 0 = ⟨L,T⟩ ∧
      (∀ i, Countable (C i).1.Symbols ∧ (C i).2.IsComplete ∧
        numberOfCountableModels.{0,0,0} (C i).2 = ℵ₁) ∧
      ∀ i, ∃ (n : ℕ) (p : (C i).2.CompleteType (Fin n)), ¬ Isolated p ∧
        C (i+1) = ⟨(C i).1[[Fin n]],p.toTheory⟩ := by
  classical
  let State := {x : (Σ K : FirstOrder.Language.{0,0}, K.Theory) //
    Countable x.1.Symbols ∧ x.2.IsComplete ∧ numberOfCountableModels.{0,0,0} x.2 = ℵ₁}
  have step (x : State) : ∃ y : State, ∃ (n : ℕ) (p : x.val.2.CompleteType (Fin n)),
      ¬ Isolated p ∧ y.val = ⟨x.val.1[[Fin n]],p.toTheory⟩ := by
    obtain ⟨hx,hcomp,hmodels⟩ := x.property
    let _ := hx
    have small (n : ℕ) : Countable (x.val.2.CompleteType (Fin n)) := by
      by_contra h
      have low := (topology hx x.val.2 n).1 h
      have bound := incidence hx x.val.2 n
      rw [hmodels,aleph_mul_aleph0] at bound
      exact hCH.not_ge ((continuum_le_lift.mpr low).trans bound)
    obtain ⟨n,p,hp,hf⟩ := concentrated _ hmodels small (atomic _ hcomp)
    have inf : ℵ₀ ≤ #(RealizingClasses₀ p) := by
      change ℵ₀ ≤ #(fibre p); rw [hf]; exact aleph0_lt_aleph_one.le
    have hc := (numberOfCountableModels_eq_countable_realizingClasses p inf).trans hf
    exact ⟨⟨⟨x.val.1[[Fin n]],p.toTheory⟩,inferInstance,p.isMaximal.isComplete,hc⟩,n,p,hp,rfl⟩
  choose next hn using step
  let initial : State := ⟨⟨L,T⟩,hL,hT,heq⟩
  let trajectory (i : ℕ) := next^[i] initial
  refine ⟨fun i => (trajectory i).val,rfl,fun i => (trajectory i).property,?_⟩
  intro i
  simpa only [trajectory,Function.iterate_succ_apply'] using hn (trajectory i)

end OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1

namespace OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1
open FirstOrder FirstOrder.Language VaughtConjecture Cardinal
open scoped Cardinal

/-- The counting and type-space lemmas settle the entire nonsmall case. -/
theorem continuum_of_uncountable_types (incidence : H1) (topology : H2)
    {L : FirstOrder.Language.{0,0}} (hL : Countable L.Symbols)
    (T : L.Theory) {n : ℕ} (h : ¬ Countable (T.CompleteType (Fin n))) :
    numberOfCountableModels.{0,0,0} T = continuum.{1} := by
  let _ := hL
  have low := (topology hL T n).1 h
  have bound := (continuum_le_lift.mpr low).trans (incidence hL T n)
  apply le_antisymm (VaughtSmallTypes.numberOfCountableModels_le_continuum T)
  by_cases hi : ℵ₀ ≤ numberOfCountableModels.{0,0,0} T
  · simpa [mul_comm _ ℵ₀,aleph0_mul_eq hi] using bound
  · have contra := bound.trans (mul_le_mul_left (le_of_not_ge hi) ℵ₀)
    rw [aleph0_mul_aleph0] at contra
    exact (aleph0_lt_continuum.not_ge contra).elim

end OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1

