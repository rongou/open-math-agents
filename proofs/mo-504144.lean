import OMAStatements.S_mo_504144
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Algebra.Homology.SingleHomology

-- Problem: Finite type subcomplex which is homology equivalent to the given one
-- Upstream: formal-conjectures statements/mo-504144.lean:0 (declaration OMA.S_mo_504144.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- The disproof uses a wedge of cones. The contraction is proved in hequiv_point_Xc.

open CategoryTheory CategoryTheory.Limits Topology OMA.S_mo_504144

universe v

namespace OMA.Disproof504144

/-- Homological obstruction: if a subcomplex `Y` of `X` contains a retract `S`
whose inclusion into `X` factors through a simplicial set `C` with vanishing
degree `n` homology, while `S` has nonzero degree `n` homology, then the
inclusion of `Y` is not an isomorphism on degree `n` homology. -/
theorem not_isIso_of_retract {𝒞 : Type*} [Category 𝒞] [HasCoproducts 𝒞] [Preadditive 𝒞]
    [CategoryWithHomology 𝒞] (R : 𝒞) {X : SSet.{v}} (Y : X.Subcomplex) (S C : SSet.{v})
    (i : S ⟶ (Y : SSet.{v})) (r : (Y : SSet.{v}) ⟶ S) (hir : i ≫ r = 𝟙 S)
    (a : S ⟶ C) (b : C ⟶ X) (hfac : i ≫ Y.ι = a ≫ b) (n : ℕ)
    (hC : IsZero (C.homology R n)) (hS : ¬ IsZero (S.homology R n)) :
    ¬ IsIso (SSet.homologyMap Y.ι R n) := by
  intro hiso
  apply hS
  rw [IsZero.iff_id_eq_zero]
  have h1 : SSet.homologyMap i R n ≫ SSet.homologyMap Y.ι R n =
      SSet.homologyMap a R n ≫ SSet.homologyMap b R n := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, hfac]
  have h2 : SSet.homologyMap a R n ≫ SSet.homologyMap b R n = 0 := by
    rw [hC.eq_of_tgt (SSet.homologyMap a R n) 0, zero_comp]
  have h3 : SSet.homologyMap i R n ≫ SSet.homologyMap r R n = 𝟙 _ := by
    rw [← SSet.homologyMap_comp, hir, SSet.homologyMap_id]
  rw [← h3, ← IsIso.hom_inv_id_assoc (SSet.homologyMap Y.ι R n) (SSet.homologyMap r R n),
    ← Category.assoc, h1, h2, zero_comp]

/-- A simplicial set whose realization is homotopy equivalent to a point has
finite CW type: a point is a finite CW complex. -/
theorem hasFiniteCWType_of_hequiv_point (X : SSet.{v})
    (h : Nonempty (ContinuousMap.HomotopyEquiv (Realization X) PUnit.{v+1})) :
    HasFiniteCWType X := by
  refine ⟨PUnit.{v+1}, inferInstance, inferInstance, CWComplex.ofDiscreteTopology, ?_, h⟩
  letI : CWComplex (Set.univ : Set PUnit.{v+1}) := CWComplex.ofDiscreteTopology
  have h1 : RelCWComplex.FiniteDimensional (Set.univ : Set PUnit.{v+1}) := by
    constructor
    simp only [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨fun c => c.elim⟩
  have h2 : RelCWComplex.FiniteType (Set.univ : Set PUnit.{v+1}) := by
    constructor
    intro n
    cases n with
    | zero =>
      haveI : Subsingleton (RelCWComplex.cell (Set.univ : Set PUnit.{v+1}) 0) :=
        ⟨fun a b => by
          rcases a with ⟨a, ha⟩
          rcases b with ⟨b, hb⟩
          rfl⟩
      exact Finite.of_subsingleton
    | succ m =>
      haveI : IsEmpty (RelCWComplex.cell (Set.univ : Set PUnit.{v+1}) (m + 1)) :=
        ⟨fun c => c.elim⟩
      infer_instance
  exact ⟨⟩

end OMA.Disproof504144

namespace OMA.Disproof504144

/-- Dimension of the `m`-th sphere: always odd, in particular positive. -/
def D (m : ℕ) : ℕ := 2 * m + 1

lemma one_le_D (m : ℕ) : 1 ≤ D m := by unfold D; omega

/-- The base part of `g` (values other than the apex `last`) covers the whole base face. -/
def Surj {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) : Prop :=
  ∀ j : Fin (d + 1), ∃ i, g i = j.castSucc

/-- `g` touches the apex `last`. -/
def TouchL {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) : Prop :=
  ∃ i, g i = Fin.last (d + 1)

/-- Canonical representatives of nondegenerate-base or collapsed-base simplices of the
cone on `Δ[d] / ∂Δ[d]`: either the base part is surjective, or the simplex touches the
apex and its (collapsed) base part is normalised to the vertex `0`. -/
def Canon {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) : Prop :=
  Surj g ∨ (TouchL g ∧ ∀ i, g i ≠ Fin.last (d + 1) → g i = 0)

/-- Collapse the base part of `g` to the vertex `0`. -/
def norm {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) : Fin (k + 1) →o Fin (d + 2) where
  toFun i := if g i = Fin.last (d + 1) then Fin.last (d + 1) else 0
  monotone' := by
    intro a b hab
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (le_antisymm (Fin.le_last _) (by rw [← h1]; exact g.monotone hab)) h2
    · exact Fin.zero_le _
    · exact le_rfl

lemma norm_apply {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) (i : Fin (k + 1)) :
    norm g i = if g i = Fin.last (d + 1) then Fin.last (d + 1) else 0 := rfl

lemma norm_eq_last {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) (i : Fin (k + 1)) :
    norm g i = Fin.last (d + 1) ↔ g i = Fin.last (d + 1) := by
  rw [norm_apply]
  split_ifs with h
  · simp [h]
  · simp [h, Fin.ext_iff]

lemma norm_comp {k l d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) (f : Fin (l + 1) →o Fin (k + 1)) :
    (norm g).comp f = norm (g.comp f) := by
  ext i
  rfl

lemma norm_norm {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) : norm (norm g) = norm g := by
  apply OrderHom.ext
  funext i
  show (if norm g i = Fin.last (d + 1) then Fin.last (d + 1) else 0) = norm g i
  by_cases h : g i = Fin.last (d + 1)
  · rw [if_pos ((norm_eq_last g i).2 h), norm_apply, if_pos h]
  · rw [if_neg (fun t => h ((norm_eq_last g i).1 t)), norm_apply, if_neg h]

lemma norm_of_canon {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2))
    (h : ∀ i, g i ≠ Fin.last (d + 1) → g i = 0) : norm g = g := by
  ext i
  rw [norm_apply]
  split_ifs with h1
  · rw [h1]
  · rw [h i h1]

lemma not_surj_norm {k d : ℕ} (hd : 1 ≤ d) (g : Fin (k + 1) →o Fin (d + 2)) :
    ¬ Surj (norm g) := by
  intro hs
  obtain ⟨i, hi⟩ := hs (Fin.last d)
  have hv := congrArg Fin.val hi
  rw [norm_apply] at hv
  split_ifs at hv <;> simp at hv <;> omega

lemma touchL_norm {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) : TouchL (norm g) ↔ TouchL g := by
  unfold TouchL
  simp only [norm_eq_last]

lemma canon_norm {k d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) (h : TouchL g) :
    Canon (norm g) := by
  refine Or.inr ⟨(touchL_norm g).2 h, fun i hi => ?_⟩
  rw [norm_apply] at hi ⊢
  split_ifs at hi ⊢ with h1
  · exact absurd rfl hi
  · rfl

lemma surj_of_comp {k l d : ℕ} (g : Fin (k + 1) →o Fin (d + 2)) (f : Fin (l + 1) →o Fin (k + 1))
    (h : Surj (g.comp f)) : Surj g := by
  intro j
  obtain ⟨i, hi⟩ := h j
  exact ⟨f i, hi⟩

/-- Simplices of the wedge of the cones on the minimal spheres `Δ[D m] / ∂Δ[D m]`. -/
abbrev Simp (k : ℕ) : Type :=
  Option (Σ m : ℕ, {g : Fin (k + 1) →o Fin (D m + 2) // Canon g})

open Classical in
/-- The simplex of the `m`-th cone represented by an arbitrary simplex `h` of `Δ[D m + 1]`. -/
noncomputable def cell (m : ℕ) {l : ℕ} (h : Fin (l + 1) →o Fin (D m + 2)) : Simp l :=
  if h1 : Surj h then some ⟨m, h, Or.inl h1⟩
  else if h2 : TouchL h then some ⟨m, norm h, canon_norm h h2⟩ else none

lemma cell_canon (m : ℕ) {l : ℕ} (g : Fin (l + 1) →o Fin (D m + 2)) (hg : Canon g) :
    cell m g = some ⟨m, g, hg⟩ := by
  unfold cell
  split_ifs with h1 h2
  · rfl
  · rcases hg with hg | hg
    · exact absurd hg h1
    · congr 2
      exact Subtype.ext (norm_of_canon g hg.2)
  · rcases hg with hg | hg
    · exact absurd hg h1
    · exact absurd hg.1 h2

lemma cell_norm (m : ℕ) {l : ℕ} (h : Fin (l + 1) →o Fin (D m + 2)) (hs : ¬ Surj h) :
    cell m (norm h) = cell m h := by
  unfold cell
  have hn : ¬ Surj (norm h) := not_surj_norm (one_le_D m) h
  rw [dif_neg hn, dif_neg hs]
  by_cases ht : TouchL h
  · have ht' : TouchL (norm h) := (touchL_norm h).2 ht
    rw [dif_pos ht, dif_pos ht']
    congr 2
    exact Subtype.ext (norm_norm h)
  · have ht' : ¬ TouchL (norm h) := fun t => ht ((touchL_norm h).1 t)
    rw [dif_neg ht, dif_neg ht']

/-- Restriction of simplices along a monotone map. -/
noncomputable def Simp.map {k l : ℕ} (f : Fin (l + 1) →o Fin (k + 1)) : Simp k → Simp l
  | none => none
  | some ⟨m, g, _⟩ => cell m (g.comp f)

lemma Simp.map_none {k l : ℕ} (f : Fin (l + 1) →o Fin (k + 1)) :
    Simp.map f (none : Simp k) = none := rfl

lemma map_cell (m : ℕ) {k l : ℕ} (h : Fin (k + 1) →o Fin (D m + 2))
    (f : Fin (l + 1) →o Fin (k + 1)) : Simp.map f (cell m h) = cell m (h.comp f) := by
  by_cases h1 : Surj h
  · have e : cell m h = some ⟨m, h, Or.inl h1⟩ := by unfold cell; rw [dif_pos h1]
    rw [e]
    rfl
  · have h1' : ¬ Surj (h.comp f) := fun t => h1 (surj_of_comp h f t)
    by_cases h2 : TouchL h
    · have e : cell m h = some ⟨m, norm h, canon_norm h h2⟩ := by
        unfold cell; rw [dif_neg h1, dif_pos h2]
      rw [e]
      show cell m ((norm h).comp f) = _
      rw [norm_comp, cell_norm m _ h1']
    · have e : cell m h = none := by unfold cell; rw [dif_neg h1, dif_neg h2]
      have h2' : ¬ TouchL (h.comp f) := fun ⟨i, hi⟩ => h2 ⟨f i, hi⟩
      rw [e, Simp.map_none]
      unfold cell
      rw [dif_neg h1', dif_neg h2']

lemma Simp.map_id {k : ℕ} (s : Simp k) : Simp.map OrderHom.id s = s := by
  rcases s with _ | ⟨m, g, hg⟩
  · rfl
  · exact cell_canon m g hg

lemma Simp.map_comp {k l p : ℕ} (f : Fin (l + 1) →o Fin (k + 1))
    (f' : Fin (p + 1) →o Fin (l + 1)) (s : Simp k) :
    Simp.map (f.comp f') s = Simp.map f' (Simp.map f s) := by
  rcases s with _ | ⟨m, g, hg⟩
  · rfl
  · show cell m (g.comp (f.comp f')) = Simp.map f' (cell m (g.comp f))
    rw [map_cell]
    rfl

open Opposite

/-- The counterexample simplicial set: a wedge of cones on odd minimal spheres. -/
noncomputable def Xc : SSet.{v} where
  obj x := ULift.{v} (Simp (unop x).len)
  map f := ↾fun s => ⟨Simp.map f.unop.toOrderHom s.down⟩
  map_id x := by
    apply ConcreteCategory.hom_ext; intro s
    exact congrArg ULift.up (Simp.map_id s.down)
  map_comp f f' := by
    apply ConcreteCategory.hom_ext; intro s
    exact congrArg ULift.up (Simp.map_comp f.unop.toOrderHom f'.unop.toOrderHom s.down)

/-- Generic closure: a property of cells stable under restriction. -/
lemma cell_cases (m : ℕ) {l : ℕ} (h : Fin (l + 1) →o Fin (D m + 2)) :
    cell m h = none ∨ (∃ hc, Surj h ∧ cell m h = some ⟨m, h, hc⟩) ∨
      (∃ hc, TouchL h ∧ cell m h = some ⟨m, norm h, hc⟩) := by
  unfold cell
  split_ifs with h1 h2
  · exact Or.inr (Or.inl ⟨Or.inl h1, h1, rfl⟩)
  · exact Or.inr (Or.inr ⟨canon_norm h h2, h2, rfl⟩)
  · exact Or.inl rfl

end OMA.Disproof504144

namespace OMA.Disproof504144

open Opposite Simplicial

/-- Simplices of the wedge of spheres: those avoiding every apex. -/
def InZ {k : ℕ} : Simp k → Prop
  | none => True
  | some ⟨m, g, _⟩ => ∀ i, g i ≠ Fin.last (D m + 1)

/-- Simplices of the `m`-th cone (or the base point). -/
def InCone (m : ℕ) {k : ℕ} : Simp k → Prop
  | none => True
  | some ⟨m', _, _⟩ => m' = m

/-- Simplices of the `m`-th sphere (or the base point). -/
def InSph (m : ℕ) {k : ℕ} : Simp k → Prop
  | none => True
  | some ⟨m', g, _⟩ => m' = m ∧ ∀ i, g i ≠ Fin.last (D m' + 1)

/-- Simplices of the `m`-th cone touching its apex. -/
def Touch (m : ℕ) {k : ℕ} : Simp k → Prop
  | none => False
  | some ⟨m', g, _⟩ => m' = m ∧ TouchL g

lemma InZ.map {k l : ℕ} (f : Fin (l + 1) →o Fin (k + 1)) (s : Simp k) (h : InZ s) :
    InZ (Simp.map f s) := by
  rcases s with _ | ⟨m, g, hg⟩
  · trivial
  · show InZ (cell m (g.comp f))
    rcases cell_cases m (g.comp f) with e | ⟨hc, _, e⟩ | ⟨hc, ⟨i, hi⟩, e⟩ <;> rw [e]
    · trivial
    · exact fun i => h (f i)
    · exact absurd hi (h (f i))

lemma InCone.map (m : ℕ) {k l : ℕ} (f : Fin (l + 1) →o Fin (k + 1)) (s : Simp k)
    (h : InCone m s) : InCone m (Simp.map f s) := by
  rcases s with _ | ⟨m', g, hg⟩
  · trivial
  · show InCone m (cell m' (g.comp f))
    rcases cell_cases m' (g.comp f) with e | ⟨hc, _, e⟩ | ⟨hc, _, e⟩ <;> rw [e]
    · trivial
    · exact h
    · exact h

lemma InSph.map (m : ℕ) {k l : ℕ} (f : Fin (l + 1) →o Fin (k + 1)) (s : Simp k)
    (h : InSph m s) : InSph m (Simp.map f s) := by
  rcases s with _ | ⟨m', g, hg⟩
  · trivial
  · show InSph m (cell m' (g.comp f))
    rcases cell_cases m' (g.comp f) with e | ⟨hc, _, e⟩ | ⟨hc, ⟨i, hi⟩, e⟩ <;> rw [e]
    · trivial
    · exact ⟨h.1, fun i => h.2 (f i)⟩
    · exact absurd hi (h.2 (f i))

/-- The wedge of the spheres, a finite type subcomplex. -/
def Zc : (Xc.{v}).Subcomplex where
  obj x := {s | InZ s.down}
  map f s hs := InZ.map f.unop.toOrderHom s.down hs

/-- The `m`-th cone. -/
def Cone (m : ℕ) : (Xc.{v}).Subcomplex where
  obj x := {s | InCone m s.down}
  map f s hs := InCone.map m f.unop.toOrderHom s.down hs

/-- The `m`-th sphere. -/
def Sph (m : ℕ) : (Xc.{v}).Subcomplex where
  obj x := {s | InSph m s.down}
  map f s hs := InSph.map m f.unop.toOrderHom s.down hs

lemma Sph_le_Cone (m : ℕ) : Sph.{v} m ≤ Cone.{v} m := by
  intro x s hs
  rcases s with ⟨_ | ⟨m', g, hg⟩⟩
  · trivial
  · exact hs.1

lemma Sph_le_Zc (m : ℕ) : Sph.{v} m ≤ Zc.{v} := by
  intro x s hs
  rcases s with ⟨_ | ⟨m', g, hg⟩⟩
  · trivial
  · exact hs.2

lemma dim_le {k m : ℕ} (g : Fin (k + 1) →o Fin (D m + 2)) (hs : Surj g)
    (hz : ∀ i, g i ≠ Fin.last (D m + 1)) : D m ≤ k := by
  have hsurj : Function.Surjective (fun i => (g i).castPred (hz i)) := by
    intro j
    obtain ⟨i, hi⟩ := hs j
    exact ⟨i, by simp [hi]⟩
  have := Fintype.card_le_of_surjective _ hsurj
  simpa using this

instance {a b : ℕ} : Finite (Fin a →o Fin b) :=
  Finite.of_injective (fun g : Fin a →o Fin b => (g : Fin a → Fin b)) DFunLike.coe_injective

/-- The wedge of spheres has finite type. -/
lemma finiteType_Zc : FiniteType (Zc.{v} : SSet.{v}) := by
  intro x
  classical
  let ψ : Option (Σ m : Fin (x.len + 1), (Fin (x.len + 1) →o Fin (D m + 2))) →
      (Xc.{v}).obj (op x) := fun o =>
    match o with
    | none => ⟨none⟩
    | some ⟨m, g⟩ => if h : Canon g then ⟨some ⟨m, g, h⟩⟩ else ⟨none⟩
  have hsub : Zc.obj (op x) ⊆ Set.range ψ := by
    rintro ⟨_ | ⟨m, g, hg⟩⟩ hs
    · exact ⟨none, rfl⟩
    · have hz : ∀ i, g i ≠ Fin.last (D m + 1) := hs
      have hsj : Surj g := by
        rcases hg with hg | ⟨⟨i, hi⟩, _⟩
        · exact hg
        · exact absurd hi (hz i)
      have hm : m < x.len + 1 := by
        have := dim_le g hsj hz
        have h2 : (unop (op x)).len = x.len := rfl
        unfold D at this
        omega
      refine ⟨some ⟨⟨m, hm⟩, g⟩, ?_⟩
      simp only [ψ]
      exact dif_pos hg
  exact ((Set.finite_range ψ).subset hsub).to_subtype

open Classical in
/-- Collapse everything outside the `m`-th sphere to the base point. -/
noncomputable def rho (m : ℕ) {k : ℕ} (s : Simp k) : Simp k := if InSph m s then s else none

lemma rho_none (m : ℕ) {k : ℕ} : rho m (none : Simp k) = none := by
  unfold rho
  split_ifs <;> rfl

lemma rho_map (m : ℕ) {k l : ℕ} (f : Fin (l + 1) →o Fin (k + 1)) (s : Simp k)
    (hs : ¬ Touch m s) : rho m (Simp.map f s) = Simp.map f (rho m s) := by
  rcases s with _ | ⟨m', g, hg⟩
  · simp only [Simp.map_none, rho_none]
  · by_cases hm : m' = m
    · have hz : ∀ i, g i ≠ Fin.last (D m' + 1) := fun i hi => hs ⟨hm, i, hi⟩
      have h1 : InSph m (some ⟨m', g, hg⟩ : Simp k) := ⟨hm, hz⟩
      have h2 := InSph.map m f _ h1
      simp only [rho, h1, h2, if_true]
    · have h1 : ¬ InSph m (some ⟨m', g, hg⟩ : Simp k) := fun h => hm h.1
      have h2 : ¬ InSph m (Simp.map f (some ⟨m', g, hg⟩ : Simp k)) ∨
          Simp.map f (some ⟨m', g, hg⟩ : Simp k) = none := by
        show ¬ InSph m (cell m' (g.comp f)) ∨ cell m' (g.comp f) = none
        rcases cell_cases m' (g.comp f) with e | ⟨hc, _, e⟩ | ⟨hc, _, e⟩
        · exact Or.inr e
        · rw [e]; exact Or.inl fun h => hm h.1
        · rw [e]; exact Or.inl fun h => hm h.1
      simp only [rho, h1, if_false]
      rcases h2 with h2 | h2
      · simp only [h2, if_false]
        rfl
      · rw [h2, Simp.map_none]
        exact rho_none m

/-- The apex vertex of the `m`-th cone. -/
def apex (m : ℕ) : (Xc.{v}).obj (op ⦋0⦌) :=
  ⟨some ⟨m, OrderHom.const _ (Fin.last (D m + 1)), Or.inr ⟨⟨0, rfl⟩, fun _ h => (h rfl).elim⟩⟩⟩

/-- Index of the cone containing a simplex. -/
def idx {k : ℕ} : Simp k → ℕ
  | none => 0
  | some p => p.1

lemma exists_apex_not_mem (Y : (Xc.{v}).Subcomplex) (hY : FiniteType (Y : SSet.{v})) :
    ∃ m, apex.{v} m ∉ Y.obj (op ⦋0⦌) := by
  by_contra h
  push_neg at h
  haveI hfin : Finite ((Y : SSet.{v}).obj (op ⦋0⦌)) := hY ⦋0⦌
  have hinj : Function.Injective
      (fun m => (⟨apex.{v} m, h m⟩ : (Y : SSet.{v}).obj (op ⦋0⦌))) := by
    intro a b hab
    exact congrArg (fun t : (Y : SSet.{v}).obj (op ⦋0⦌) => idx t.1.down) hab
  haveI : Finite ℕ := @Finite.of_injective ℕ _ hfin _ hinj
  exact not_finite ℕ

lemma apex_mem_of_touch (m : ℕ) (Y : (Xc.{v}).Subcomplex) {x : SimplexCategoryᵒᵖ}
    (s : (Xc.{v}).obj x) (hs : s ∈ Y.obj x) (ht : Touch m s.down) :
    apex.{v} m ∈ Y.obj (op ⦋0⦌) := by
  rcases s with ⟨_ | ⟨m', g, hg⟩⟩
  · exact ht.elim
  · obtain ⟨rfl, i, hi⟩ := ht
    let f : ⦋0⦌ ⟶ unop x := SimplexCategory.Hom.mk (OrderHom.const _ i)
    have hmem := Y.map f.op hs
    have hval : ∀ j, (g.comp f.toOrderHom) j = Fin.last (D m' + 1) := fun j => hi
    have hns : ¬ Surj (g.comp f.toOrderHom) := by
      intro hsj
      obtain ⟨j, hj⟩ := hsj 0
      rw [hval j] at hj
      have := congrArg Fin.val hj
      simp at this
    have hto : TouchL (g.comp f.toOrderHom) := ⟨0, hval 0⟩
    have heq : (Xc.{v}).map f.op ⟨some ⟨m', g, hg⟩⟩ = apex.{v} m' := by
      have hn : norm (g.comp f.toOrderHom) = OrderHom.const _ (Fin.last (D m' + 1)) := by
        apply OrderHom.ext
        funext j
        show norm _ j = _
        rw [norm_apply, if_pos (hval j)]
        rfl
      show (⟨cell m' (g.comp f.toOrderHom)⟩ : ULift (Simp 0)) = _
      unfold apex cell
      rw [dif_neg hns, dif_pos hto]
      congr 2
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hn))
    rw [← heq]
    exact hmem

lemma rho_mem (m : ℕ) {k : ℕ} (s : Simp k) : InSph m (rho m s) := by
  unfold rho
  split_ifs with h
  · exact h
  · trivial

/-- The retraction of `Y` onto the `m`-th sphere. -/
noncomputable def retr (m : ℕ) (Y : (Xc.{v}).Subcomplex) (hm : apex.{v} m ∉ Y.obj (op ⦋0⦌)) :
    (Y : SSet.{v}) ⟶ (Sph.{v} m : SSet.{v}) where
  app x := ↾fun s => ⟨⟨rho m s.1.down⟩, rho_mem m s.1.down⟩
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    have ht : ¬ Touch m s.1.down := fun ht => hm (apex_mem_of_touch m Y s.1 s.2 ht)
    exact congrArg ULift.up (rho_map m f.unop.toOrderHom s.1.down ht)

lemma incl_retr (m : ℕ) (Y : (Xc.{v}).Subcomplex) (hm : apex.{v} m ∉ Y.obj (op ⦋0⦌))
    (hle : Sph.{v} m ≤ Y) :
    SSet.Subcomplex.homOfLE hle ≫ retr m Y hm = 𝟙 _ := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  show (⟨rho m s.1.down⟩ : ULift _) = s.1
  have h : InSph m s.1.down := s.2
  unfold rho
  rw [if_pos h]
  rfl

end OMA.Disproof504144

namespace OMA.Disproof504144

open Opposite Simplicial MonoidalCategory

/-- Push the part of `g` where `ε = 1` to the apex. -/
def modε {k d : ℕ} (ε : Fin (k + 1) →o Fin 2) (g : Fin (k + 1) →o Fin (d + 2)) :
    Fin (k + 1) →o Fin (d + 2) where
  toFun i := if ε i = 1 then Fin.last (d + 1) else g i
  monotone' := by
    intro a b hab
    dsimp only
    have he := ε.monotone hab
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      rw [h1] at he
      exact h2 (le_antisymm (Fin.le_last _) he)
    · exact Fin.le_last _
    · exact g.monotone hab

lemma modε_apply {k d : ℕ} (ε : Fin (k + 1) →o Fin 2) (g : Fin (k + 1) →o Fin (d + 2))
    (i : Fin (k + 1)) : modε ε g i = if ε i = 1 then Fin.last (d + 1) else g i := rfl

lemma modε_comp {k l d : ℕ} (ε : Fin (k + 1) →o Fin 2) (g : Fin (k + 1) →o Fin (d + 2))
    (f : Fin (l + 1) →o Fin (k + 1)) : (modε ε g).comp f = modε (ε.comp f) (g.comp f) := by
  ext i
  rfl

lemma modε_eq_last {k d : ℕ} (ε : Fin (k + 1) →o Fin 2) (g : Fin (k + 1) →o Fin (d + 2))
    (i : Fin (k + 1)) : modε ε g i = Fin.last (d + 1) ↔ (ε i = 1 ∨ g i = Fin.last (d + 1)) := by
  rw [modε_apply]
  split_ifs with h <;> simp [h]

lemma not_surj_modε {k d : ℕ} (ε : Fin (k + 1) →o Fin 2) (g : Fin (k + 1) →o Fin (d + 2))
    (hg : ¬ Surj g) : ¬ Surj (modε ε g) := by
  intro hs
  apply hg
  intro j
  obtain ⟨i, hi⟩ := hs j
  refine ⟨i, ?_⟩
  rw [modε_apply] at hi
  split_ifs at hi with h
  · exfalso
    have := congrArg Fin.val hi
    simp at this
    omega
  · exact hi

lemma not_surj_const0 {k d : ℕ} (hd : 1 ≤ d) :
    ¬ Surj (OrderHom.const (Fin (k + 1)) (0 : Fin (d + 2))) := by
  intro hs
  obtain ⟨i, hi⟩ := hs (Fin.last d)
  have := congrArg Fin.val hi
  simp at this
  omega

lemma cell_eq_of_last (m : ℕ) {l : ℕ} (h1 h2 : Fin (l + 1) →o Fin (D m + 2))
    (hs1 : ¬ Surj h1) (hs2 : ¬ Surj h2)
    (he : ∀ i, h1 i = Fin.last (D m + 1) ↔ h2 i = Fin.last (D m + 1)) :
    cell m h1 = cell m h2 := by
  rw [← cell_norm m h1 hs1, ← cell_norm m h2 hs2]
  congr 1
  apply OrderHom.ext
  funext i
  show norm h1 i = norm h2 i
  rw [norm_apply, norm_apply]
  by_cases hh : h1 i = Fin.last (D m + 1)
  · rw [if_pos hh, if_pos ((he i).1 hh)]
  · rw [if_neg hh, if_neg (fun t => hh ((he i).2 t))]

/-- A representative simplex of `Δ[D m + 1]` for a simplex of the `m`-th cone. -/
def rep (m : ℕ) {k : ℕ} : Simp k → (Fin (k + 1) →o Fin (D m + 2))
  | none => OrderHom.const _ 0
  | some ⟨m', g, _⟩ => if h : m' = m then h ▸ g else OrderHom.const _ 0

lemma cell_rep (m : ℕ) {k : ℕ} (s : Simp k) (hs : InCone m s) : cell m (rep m s) = s := by
  rcases s with _ | ⟨m', g, hg⟩
  · show cell m (OrderHom.const _ 0) = none
    unfold cell
    rw [dif_neg (not_surj_const0 (one_le_D m)), dif_neg]
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp at this
  · have hm : m' = m := hs
    subst hm
    show cell m' (if h : m' = m' then h ▸ g else _) = _
    rw [dif_pos rfl]
    exact cell_canon m' g hg

lemma cell_modε_rep (m : ℕ) {k : ℕ} (ε : Fin (k + 1) →o Fin 2)
    (h : Fin (k + 1) →o Fin (D m + 2)) :
    cell m (modε ε (rep m (cell m h))) = cell m (modε ε h) := by
  by_cases h1 : Surj h
  · have e : cell m h = some ⟨m, h, Or.inl h1⟩ := by unfold cell; rw [dif_pos h1]
    rw [e]
    show cell m (modε ε (if hh : m = m then hh ▸ h else _)) = _
    rw [dif_pos rfl]
  · by_cases h2 : TouchL h
    · have e : cell m h = some ⟨m, norm h, canon_norm h h2⟩ := by
        unfold cell; rw [dif_neg h1, dif_pos h2]
      rw [e]
      show cell m (modε ε (if hh : m = m then hh ▸ norm h else _)) = _
      rw [dif_pos rfl]
      apply cell_eq_of_last
      · exact not_surj_modε ε _ (not_surj_norm (one_le_D m) h)
      · exact not_surj_modε ε _ h1
      · intro i
        rw [modε_eq_last, modε_eq_last, norm_eq_last]
    · have e : cell m h = none := by unfold cell; rw [dif_neg h1, dif_neg h2]
      rw [e]
      show cell m (modε ε (OrderHom.const _ 0)) = _
      apply cell_eq_of_last
      · exact not_surj_modε ε _ (not_surj_const0 (one_le_D m))
      · exact not_surj_modε ε _ h1
      · intro i
        rw [modε_eq_last, modε_eq_last]
        have h0 : ¬ ((OrderHom.const (Fin (k + 1)) (0 : Fin (D m + 2))) i = Fin.last (D m + 1)) := by
          intro t
          have := congrArg Fin.val t
          simp at this
        have hn : ¬ h i = Fin.last (D m + 1) := fun t => h2 ⟨i, t⟩
        simp only [h0, hn, or_false]

lemma inCone_cell (m : ℕ) {k : ℕ} (h : Fin (k + 1) →o Fin (D m + 2)) : InCone m (cell m h) := by
  rcases cell_cases m h with e | ⟨hc, _, e⟩ | ⟨hc, _, e⟩ <;> rw [e]
  · trivial
  · rfl
  · rfl

end OMA.Disproof504144

namespace OMA.Disproof504144

open Opposite Simplicial MonoidalCategory

lemma H_nat (m : ℕ) {k l : ℕ} (ε : Fin (k + 1) →o Fin 2) (s : Simp k) (hs : InCone m s)
    (f : Fin (l + 1) →o Fin (k + 1)) :
    cell m (modε (ε.comp f) (rep m (Simp.map f s))) = Simp.map f (cell m (modε ε (rep m s))) := by
  have e1 : Simp.map f s = cell m ((rep m s).comp f) := by
    conv_lhs => rw [← cell_rep m s hs]
    exact map_cell m _ f
  rw [e1, cell_modε_rep, map_cell, modε_comp]

/-- The contraction of the `m`-th cone onto its apex. -/
noncomputable def Hc (m : ℕ) : (Cone.{v} m : SSet.{v}) ⊗ Δ[1] ⟶ (Cone.{v} m : SSet.{v}) where
  app k := ↾fun p => ⟨⟨cell m (modε (SSet.stdSimplex.objEquiv p.2).toOrderHom (rep m p.1.1.down))⟩,
    inCone_cell m _⟩
  naturality k k' f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact congrArg ULift.up (H_nat m _ p.1.1.down p.1.2 f.unop.toOrderHom)

end OMA.Disproof504144

namespace OMA.Disproof504144

open Opposite Simplicial MonoidalCategory

lemma modε_of_zero {k d : ℕ} (ε : Fin (k + 1) →o Fin 2) (g : Fin (k + 1) →o Fin (d + 2))
    (he : ∀ i, ε i = 0) : modε ε g = g := by
  apply OrderHom.ext
  funext i
  show (if ε i = 1 then Fin.last (d + 1) else g i) = g i
  rw [if_neg (by rw [he i]; decide)]

noncomputable def Hhom (m : ℕ) : SSet.Homotopy (𝟙 (Cone.{v} m : SSet.{v})) (SSet.ι₁ ≫ Hc m) where
  h := Hc m
  h₀ := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply congrArg ULift.up
    rw [modε_of_zero _ _ (fun i => rfl)]
    exact cell_rep m _ s.2
  h₁ := rfl
  rel := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro s
    exfalso
    obtain ⟨⟨_, h⟩, _⟩ := s
    exact h

end OMA.Disproof504144

namespace OMA.Disproof504144

open Opposite Simplicial MonoidalCategory

/-- The map from any simplicial set to `Δ[0]`. -/
noncomputable def toPt (X : SSet.{v}) : X ⟶ (Δ[0] : SSet.{v}) where
  app k := ↾fun _ => SSet.stdSimplex.const 0 0 k
  naturality k k' f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply (SSet.stdSimplex.objEquiv).injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _

/-- The apex of the `m`-th cone as a map from `Δ[0]`. -/
noncomputable def fromPt (m : ℕ) : (Δ[0] : SSet.{v}) ⟶ (Cone.{v} m : SSet.{v}) where
  app k := ↾fun _ => ⟨⟨cell m (OrderHom.const _ (Fin.last (D m + 1)))⟩, inCone_cell m _⟩
  naturality k k' f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact congrArg ULift.up
      (map_cell m (OrderHom.const _ (Fin.last (D m + 1))) f.unop.toOrderHom).symm

lemma modε_of_one {k d : ℕ} (ε : Fin (k + 1) →o Fin 2) (g : Fin (k + 1) →o Fin (d + 2))
    (he : ∀ i, ε i = 1) : modε ε g = OrderHom.const _ (Fin.last (d + 1)) := by
  apply OrderHom.ext
  funext i
  show (if ε i = 1 then Fin.last (d + 1) else g i) = Fin.last (d + 1)
  rw [if_pos (he i)]

lemma contract_factor (m : ℕ) : SSet.ι₁ ≫ Hc.{v} m = toPt _ ≫ fromPt m := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  apply congrArg ULift.up
  rw [modε_of_one _ _ (fun i => rfl)]

theorem isZero_cone_homology' (m : ℕ) :
    IsZero ((Cone.{v} m : SSet.{v}).homology (ModuleCat.of ℤ (ULift.{v} ℤ)) (D m)) := by
  have hpt : IsZero ((Δ[0] : SSet.{v}).homology (ModuleCat.of ℤ (ULift.{v} ℤ)) (D m)) :=
    SSet.isZero_homology_of_hasDimensionLT _ _ (D m) 1 (one_le_D m)
  have h := (Hhom.{v} m).congr_homologyMap (ModuleCat.of ℤ (ULift.{v} ℤ)) (D m)
  rw [contract_factor, SSet.homologyMap_comp, SSet.homologyMap_id,
    hpt.eq_of_src (SSet.homologyMap (fromPt m) _ _) 0, comp_zero] at h
  rw [IsZero.iff_id_eq_zero]
  exact h

end OMA.Disproof504144

namespace OMA.Disproof504144

open Opposite Simplicial

theorem ι_d {C : Type*} [Category C] [HasCoproducts C] [Preadditive C] (X : SSet) (R : C) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    X.ιChainComplex (R := R) x ≫ (X.chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.ιChainComplex (R := R) (X.δ i x) := by
  rw [show (X.chainComplex R).d (n + 1) n = _ from
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ n]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Preadditive.comp_zsmul]
  congr 1
  simp only [SSet.ιChainComplex, SimplicialObject.δ]
  show Sigma.ι (fun _ => R) x ≫ (sigmaConst.obj R).map (X.map (SimplexCategory.δ i).op) = _
  rw [sigmaConst_obj_map]
  erw [Sigma.ι_comp_map']
  exact Category.id_comp _

lemma not_surj_small {k d : ℕ} (h : Fin (k + 1) →o Fin (d + 2)) (hk : k < d) : ¬ Surj h := by
  intro hs
  choose a ha using hs
  have hinj : Function.Injective a := by
    intro x y hxy
    apply Fin.castSucc_injective
    rw [← ha x, ← ha y, hxy]
  have := Fintype.card_le_of_injective a hinj
  simp at this
  omega

lemma cell_eq_none_iff (m : ℕ) {k : ℕ} (h : Fin (k + 1) →o Fin (D m + 2)) (ht : ¬ TouchL h) :
    cell m h = none ↔ ¬ Surj h := by
  unfold cell
  by_cases hs : Surj h
  · rw [dif_pos hs]
    simp [hs]
  · rw [dif_neg hs, dif_neg ht]
    simp [hs]

lemma not_surj_comp {n d : ℕ} (θ : Fin (n + 1) →o Fin (d + 2)) (c : Fin (n + 1) →o Fin (n + 1))
    (hnd : d = n) (hc : ¬ Function.Surjective c) : ¬ Surj (θ.comp c) := by
  subst hnd
  intro hs
  choose a ha using hs
  have hinj : Function.Injective (fun w => c (a w)) := by
    intro x y hxy
    apply Fin.castSucc_injective
    rw [← ha x, ← ha y]
    exact congrArg θ hxy
  have hsurj := Finite.injective_iff_surjective.1 hinj
  apply hc
  intro v
  obtain ⟨w, hw⟩ := hsurj v
  exact ⟨a w, hw⟩

lemma not_surjective_σδ {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2))
    (h1 : i ≠ j.castSucc) (h2 : i ≠ j.succ) :
    ¬ Function.Surjective ((SimplexCategory.σ j).toOrderHom.comp (SimplexCategory.δ i).toOrderHom) := by
  intro hs
  have hinj := Finite.injective_iff_surjective.2 hs
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm h1)
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Ne.symm h2)
  have hab : a ≠ b := by
    intro e
    subst e
    rw [ha] at hb
    exact (Fin.castSucc_lt_succ (i := j)).ne hb
  apply hab
  apply hinj
  show j.predAbove (i.succAbove a) = j.predAbove (i.succAbove b)
  rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

lemma sum_neg_one_pow (m : ℕ) : ∑ i : Fin (2 * m + 2), (-1 : ℤ) ^ (i : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i)]
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, pow_succ, pow_add, pow_mul]
    simp
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]
    simp

end OMA.Disproof504144

namespace OMA.Disproof504144

open Opposite Simplicial

/-- Coefficient module of the statement. -/
noncomputable abbrev Rc : ModuleCat.{v} ℤ := ModuleCat.of ℤ (ULift.{v} ℤ)

/-- The top simplex of the minimal sphere. -/
def topG (m : ℕ) : Fin (D m + 1) →o Fin (D m + 2) :=
  ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr h⟩

def top (m : ℕ) : (Sph.{v} m : SSet.{v}).obj (op ⦋D m⦌) :=
  ⟨⟨some ⟨m, topG m, Or.inl (fun j => ⟨j, rfl⟩)⟩⟩, ⟨rfl, fun i => (Fin.castSucc_lt_last i).ne⟩⟩

def bp (m n : ℕ) : (Sph.{v} m : SSet.{v}).obj (op ⦋n⦌) := ⟨⟨none⟩, trivial⟩

open Classical in
/-- Indicator of simplices other than the base point. -/
noncomputable def val (m : ℕ) {n : ℕ} (y : (Sph.{v} m : SSet.{v}).obj (op ⦋n⦌)) : Rc.{v} ⟶ Rc.{v} :=
  if y.1.down = none then 0 else 𝟙 _

lemma δ_top (m : ℕ) (i : Fin (2 * m + 2)) :
    (Sph.{v} m : SSet.{v}).δ i (top.{v} m) = bp.{v} m (2 * m) := by
  apply Subtype.ext
  apply congrArg ULift.up
  show cell m ((topG m).comp (SimplexCategory.δ i).toOrderHom) = none
  rw [cell_eq_none_iff]
  · exact not_surj_small _ (show 2 * m < 2 * m + 1 by omega)
  · rintro ⟨a, ha⟩
    exact (Fin.castSucc_lt_last _).ne ha

lemma not_injective_of_avoid {d : ℕ} (g : Fin (d + 2) →o Fin (d + 2))
    (hz : ∀ i, g i ≠ Fin.last (d + 1)) : ¬ Function.Injective g := by
  intro hinj
  have h2 : Function.Injective (fun i => (g i).castPred (hz i)) := by
    intro a b hab
    apply hinj
    have := congrArg Fin.castSucc hab
    simpa using this
  have := Fintype.card_le_of_injective _ h2
  simp at this

open Classical in
lemma val_face (m : ℕ) (g : Fin (D m + 2) →o Fin (D m + 2)) (hg : Canon g)
    (hz : ∀ i, g i ≠ Fin.last (D m + 1)) (i : Fin (D m + 2)) :
    val.{v} m ((Sph.{v} m : SSet.{v}).δ i (⟨⟨some ⟨m, g, hg⟩⟩, ⟨rfl, hz⟩⟩ :
      (Sph.{v} m : SSet.{v}).obj (op ⦋D m + 1⦌))) =
      if Surj (g.comp (SimplexCategory.δ i).toOrderHom) then 𝟙 _ else 0 := by
  have ht : ¬ TouchL (g.comp (SimplexCategory.δ i).toOrderHom) := fun ⟨a, ha⟩ => hz _ ha
  have e := cell_eq_none_iff m _ ht
  unfold val
  show (if cell m (g.comp (SimplexCategory.δ i).toOrderHom) = none then _ else _) = _
  by_cases hs : Surj (g.comp (SimplexCategory.δ i).toOrderHom)
  · rw [if_neg (fun h => (e.1 h) hs), if_pos hs]
  · rw [if_pos (e.2 hs), if_neg hs]

open Classical in
lemma sum_val_faces (m : ℕ) (τ : (Sph.{v} m : SSet.{v}).obj (op ⦋D m + 1⦌)) :
    ∑ i : Fin (D m + 2), (-1 : ℤ) ^ (i : ℕ) • val.{v} m ((Sph.{v} m : SSet.{v}).δ i τ) = 0 := by
  rcases τ with ⟨⟨_ | ⟨m', g, hg⟩⟩, hτ⟩
  · apply Finset.sum_eq_zero
    intro i _
    have : val.{v} m ((Sph.{v} m : SSet.{v}).δ i
        (⟨⟨none⟩, hτ⟩ : (Sph.{v} m : SSet.{v}).obj (op ⦋D m + 1⦌))) = 0 := if_pos rfl
    rw [this, smul_zero]
  · obtain ⟨rfl, hz⟩ := hτ
    simp only [val_face m' g hg hz]
    have hni := not_injective_of_avoid g hz
    obtain ⟨j, θ, hθ⟩ := SimplexCategory.eq_σ_comp_of_not_injective (SimplexCategory.Hom.mk g) hni
    have hg' : g = θ.toOrderHom.comp (SimplexCategory.σ j).toOrderHom :=
      congrArg SimplexCategory.Hom.toOrderHom hθ
    have hface : ∀ i : Fin (D m' + 2), g.comp (SimplexCategory.δ i).toOrderHom =
        θ.toOrderHom.comp ((SimplexCategory.σ j).toOrderHom.comp (SimplexCategory.δ i).toOrderHom) := by
      intro i
      rw [hg']
      rfl
    simp only [hface]
    have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
    rw [Fintype.sum_eq_add j.castSucc j.succ hne]
    · have e1 : (SimplexCategory.σ j).toOrderHom.comp (SimplexCategory.δ j.castSucc).toOrderHom =
          OrderHom.id :=
        congrArg SimplexCategory.Hom.toOrderHom (SimplexCategory.δ_comp_σ_self (i := j))
      have e2 : (SimplexCategory.σ j).toOrderHom.comp (SimplexCategory.δ j.succ).toOrderHom =
          OrderHom.id :=
        congrArg SimplexCategory.Hom.toOrderHom (SimplexCategory.δ_comp_σ_succ (i := j))
      rw [e1, e2, OrderHom.comp_id, Fin.coe_castSucc, Fin.val_succ, pow_succ, mul_neg_one,
        neg_smul, add_neg_cancel]
    · rintro i ⟨h1, h2⟩
      rw [if_neg (not_surj_comp θ.toOrderHom _ rfl (not_surjective_σδ j i h1 h2)), smul_zero]

end OMA.Disproof504144

namespace OMA.Disproof504144

open Opposite Simplicial

/-- The single complex `Rc[D m]`. -/
noncomputable abbrev Lc (m : ℕ) : ChainComplex (ModuleCat.{v} ℤ) ℕ :=
  (HomologicalComplex.single (ModuleCat.{v} ℤ) (ComplexShape.down ℕ) (D m)).obj Rc.{v}

/-- The top simplex is a cycle. -/
noncomputable def incl (m : ℕ) : Lc.{v} m ⟶ (Sph.{v} m : SSet.{v}).chainComplex Rc.{v} :=
  HomologicalComplex.mkHomFromSingle ((Sph.{v} m : SSet.{v}).ιChainComplex (top.{v} m)) (by
    intro k hk
    have hk' : k = 2 * m := by
      change k + 1 = 2 * m + 1 at hk
      omega
    subst hk'
    erw [ι_d _ _ (2 * m) (top.{v} m)]
    simp only [δ_top]
    rw [← Finset.sum_smul, sum_neg_one_pow, zero_smul])

/-- The indicator of non-base-point simplices in degree `D m`. -/
noncomputable def projφ (m : ℕ) :
    ((Sph.{v} m : SSet.{v}).chainComplex Rc.{v}).X (D m) ⟶ Rc.{v} :=
  Sigma.desc (fun y => val.{v} m y)

lemma ι_projφ (m : ℕ) (y : (Sph.{v} m : SSet.{v}).obj (op ⦋D m⦌)) :
    (Sph.{v} m : SSet.{v}).ιChainComplex y ≫ projφ.{v} m = val.{v} m y := by
  unfold projφ SSet.ιChainComplex
  erw [Sigma.ι_desc]

/-- The indicator is a cocycle. -/
noncomputable def proj (m : ℕ) : (Sph.{v} m : SSet.{v}).chainComplex Rc.{v} ⟶ Lc.{v} m :=
  HomologicalComplex.mkHomToSingle (projφ.{v} m) (by
    intro i hi
    have hi' : i = D m + 1 := by
      change D m + 1 = i at hi
      omega
    subst hi'
    apply SSet.chainComplex_hom_ext
    intro τ
    rw [comp_zero, ← Category.assoc, ι_d, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, ι_projφ]
    exact sum_val_faces m τ)

lemma val_top (m : ℕ) : val.{v} m (top.{v} m) = 𝟙 _ := by
  unfold val
  rw [if_neg]
  intro h
  cases h

lemma incl_proj (m : ℕ) : incl.{v} m ≫ proj.{v} m = 𝟙 _ := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, incl, proj, HomologicalComplex.mkHomFromSingle_f,
    HomologicalComplex.mkHomToSingle_f, Category.assoc, ← Category.assoc (SSet.ιChainComplex _ _),
    ι_projφ, val_top, Category.id_comp, Iso.hom_inv_id, HomologicalComplex.id_f]

theorem not_isZero_sph_homology' (m : ℕ) :
    ¬ IsZero ((Sph.{v} m : SSet.{v}).homology Rc.{v} (D m)) := by
  intro hz
  have h1 := congrArg (fun f => HomologicalComplex.homologyMap f (D m)) (incl_proj.{v} m)
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h1
  have h2 : 𝟙 ((Lc.{v} m).homology (D m)) = 0 := by
    rw [← h1, hz.eq_of_src (HomologicalComplex.homologyMap (proj.{v} m) (D m)) 0, comp_zero]
  have hL : IsZero ((Lc.{v} m).homology (D m)) := (IsZero.iff_id_eq_zero _).2 h2
  have hR : IsZero Rc.{v} :=
    hL.of_iso (HomologicalComplex.singleObjHomologySelfIso _ _ _).symm
  have h3 := congrArg (fun f : Rc.{v} ⟶ Rc.{v} => (f.hom (ULift.up (1 : ℤ))).down)
    (hR.eq_of_src (𝟙 Rc.{v}) 0)
  simp at h3

end OMA.Disproof504144

namespace OMA.Disproof504144


open Opposite Simplicial
open scoped unitInterval
noncomputable section

abbrev W (n : ℕ) := ↥(stdSimplex ℝ (Fin (n + 1)))

def pushW {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (w : W a) : W b :=
  ⟨fun j => ∑ i with f i = j, w.val i,
    fun _ => Finset.sum_nonneg fun i _ => w.property.1 i,
    (Finset.sum_fiberwise Finset.univ f w.val).trans w.property.2⟩

lemma cont_push {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) :
    Continuous (pushW f) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

lemma push_comp {a b c : ℕ} (g : Fin (b + 1) →o Fin (c + 1))
    (f : Fin (a + 1) →o Fin (b + 1)) (w : W a) :
    pushW g (pushW f w) = pushW (g.comp f) w := by
  apply Subtype.ext
  funext j
  change (∑ i with g i = j, ∑ k with f k = i, w.val k) =
    ∑ k with g (f k) = j, w.val k
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun k => g (f k) = j) f w.val,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.filter_filter]
  by_cases hi : g i = j
  · rw [if_pos hi]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => ⟨by rw [e, hi], e⟩, And.right⟩
  · rw [if_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨he, he'⟩ := (Finset.mem_filter.mp hk).2
    exact (hi (he' ▸ he)).elim

lemma push_id {n : ℕ} (w : W n) : pushW OrderHom.id w = w := by
  apply Subtype.ext
  funext i
  simp [pushW, Finset.sum_filter]

lemma push_agree {a b : ℕ} (f g : Fin (a + 1) →o Fin (b + 1)) (w : W a)
    (h : ∀ i, w.val i ≠ 0 → f i = g i) : pushW f w = pushW g w := by
  apply Subtype.ext
  funext j
  simp only [pushW, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : w.val i = 0
  · simp [hi]
  · rw [h i hi]

def low {d : ℕ} (w : W (d + 1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (d + 1) => w.val i.castSucc)

lemma cont_low (d : ℕ) : Continuous (@low d) := by
  have h := Continuous.finset_inf' (s := Finset.univ)
    (f := fun (i : Fin (d + 1)) (w : W (d + 1)) => w.val i.castSucc)
    Finset.univ_nonempty (fun i _ => (continuous_apply _).comp continuous_subtype_val)
  convert h using 1
  funext w
  simp [low, Finset.inf'_apply]

lemma low_le {d : ℕ} (w : W (d + 1)) (i : Fin (d + 1)) : low w ≤ w.val i.castSucc :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma low_nonneg {d : ℕ} (w : W (d + 1)) : 0 ≤ low w :=
  Finset.le_inf' _ _ fun i _ => w.property.1 i.castSucc

def slide {d : ℕ} (w : W (d + 1)) (t : I) : W (d + 1) :=
  ⟨Fin.lastCases (motive := fun _ : Fin (d + 2) => ℝ)
    (w.val (Fin.last _) + ((d + 1 : ℕ) : ℝ) * (t.val * low w))
    (fun i => w.val i.castSucc - t.val * low w), by
      intro i
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last]
        exact add_nonneg (w.property.1 _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg t.property.1 (low_nonneg w)))
      | cast i =>
        rw [Fin.lastCases_castSucc]
        exact sub_nonneg.mpr ((mul_le_of_le_one_left (low_nonneg w) t.property.2).trans (low_le w i))
    , by
      have h := w.property.2
      rw [Fin.sum_univ_castSucc] at h ⊢
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← h]
      abel⟩

lemma cont_slide (d : ℕ) : Continuous (fun p : W (d + 1) × I => slide p.1 p.2) := by
  have hc := (cont_low d).comp (continuous_fst (Y := I))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.lastCases <;> simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  · exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).add
      (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).mul hc))
  · exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).sub
      ((continuous_subtype_val.comp continuous_snd).mul hc)

lemma slide_fixed {d : ℕ} (w : W (d + 1)) (t : I) (h : t.val * low w = 0) :
    slide w t = w := by
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases <;> simp [slide, h]

lemma slide_zero {d : ℕ} (w : W (d + 1)) : slide w 0 = w :=
  slide_fixed w 0 (by simp)

lemma slide_end {d : ℕ} (w : W (d + 1)) :
    ∃ j : Fin (d + 1), (slide w 1).val j.castSucc = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (d + 1) => w.val i.castSucc)
  exact ⟨i, by simp [slide, low, hi]⟩

def blend {n : ℕ} (w z : W n) (t : I) : W n :=
  ⟨fun i => (1 - t.val) * w.val i + t.val * z.val i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (w.property.1 i))
      (mul_nonneg t.property.1 (z.property.1 i)), by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w.property.2,
        z.property.2, mul_one, mul_one, sub_add_cancel]⟩

lemma cont_blend {n : ℕ} (z : W n) :
    Continuous (fun p : W n × I => blend p.1 z p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const)

lemma blend_self {n : ℕ} (w : W n) (t : I) : blend w w t = w := by
  apply Subtype.ext
  funext i
  simp [blend, sub_mul]

lemma blend_zero {n : ℕ} (w z : W n) : blend w z 0 = w := by
  apply Subtype.ext
  funext i
  simp [blend]

lemma blend_one {n : ℕ} (w z : W n) : blend w z 1 = z := by
  apply Subtype.ext
  funext i
  simp [blend]

abbrev RSpace := Realization Xc.{v}

def pt {n : ℕ} (s : Simp n) (w : W n) : RSpace.{v} :=
  Quot.mk (Gluing Xc.{v}) ⟨⦋n⦌, (⟨s⟩, w)⟩

lemma cont_pt {n : ℕ} (s : Simp n) : Continuous (pt.{v} s) := by
  let instX (a : SimplexCategory) : TopologicalSpace (Xc.{v}.obj (op a)) := ⊥
  let inst (k : ℕ) : TopologicalSpace (ULift.{v} (Simp k)) := ⊥
  have h : Continuous (Quot.mk (Gluing Xc.{v}) : RealizationCarrier Xc.{v} → RSpace.{v}) :=
    continuous_coinduced_rng
  exact h.comp ((continuous_sigmaMk (i := ⦋n⦌)).comp
    ((continuous_const (y := (⟨s⟩ : Xc.{v}.obj (op ⦋n⦌)))).prodMk continuous_id))

lemma pt_map {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (s : Simp b) (w : W a) :
    pt.{v} (Simp.map f s) w = pt.{v} s (pushW f w) :=
  Quot.sound (Gluing.identify (X := Xc.{v}) (m := ⦋a⦌) (n := ⦋b⦌)
    (SimplexCategory.Hom.mk f) ⟨s⟩ w (pushW f w) (fun _ => rfl))

def unitW : W 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

def origin : RSpace.{v} := pt none unitW

lemma pt_none {n : ℕ} (w : W n) : pt.{v} none w = origin.{v} := by
  let f := OrderHom.const (Fin (n + 1)) (0 : Fin 1)
  have h : pushW f w = unitW := by
    apply Subtype.ext
    funext j
    have hj : j = 0 := by omega
    simp [pushW, f, hj, unitW, w.property.2]
  exact (pt_map.{v} f none w).trans (congrArg (pt none) h)

def disk (m : ℕ) : W (D m + 1) → RSpace.{v} :=
  pt (cell m OrderHom.id)

lemma pt_cell (m : ℕ) {n : ℕ} (g : Fin (n + 1) →o Fin (D m + 2)) (w : W n) :
    pt.{v} (cell m g) w = disk.{v} m (pushW g w) := by
  unfold disk
  rw [← pt_map, map_cell, OrderHom.id_comp]

lemma slide_face {n d : ℕ} (g : Fin (n + 1) →o Fin (d + 2)) (w : W n) (t : I)
    (h : ¬ Surj g) : slide (pushW g w) t = pushW g w := by
  unfold Surj at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  have hz : (pushW g w).val j.castSucc = 0 := by
    simp [pushW, hj]
  have hl := le_antisymm ((low_le (pushW g w) j).trans hz.le) (low_nonneg _)
  exact slide_fixed _ _ (by rw [hl, mul_zero])

def squash (d : ℕ) : Fin (d + 2) →o Fin (d + 2) := norm OrderHom.id

lemma squash_comp {n d : ℕ} (g : Fin (n + 1) →o Fin (d + 2)) :
    (squash d).comp g = norm g := rfl

def zeroW (d : ℕ) : W (d + 1) :=
  pushW (OrderHom.const (Fin 1) (0 : Fin (d + 2))) unitW

lemma disk_zero (m : ℕ) : disk.{v} m (zeroW (D m)) = origin.{v} := by
  unfold zeroW
  rw [← pt_cell, (cell_eq_none_iff m _ (by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp at this)).mpr (not_surj_const0 (one_le_D m)), pt_none]

/-- Move only a missing vertex up one place. The other coordinates retain their weights. -/
def skipZero {d : ℕ} (j : Fin (d + 1)) : Fin (d + 2) →o Fin (d + 2) where
  toFun i := if i = j.castSucc then j.succ else i
  monotone' := by
    intro a b hab
    dsimp only
    have hc : j.castSucc.val = j.val := rfl
    have hs : j.succ.val = j.val + 1 := rfl
    split_ifs <;> omega

lemma disk_face (m : ℕ) (w : W (D m + 1)) (j : Fin (D m + 1)) (hj : w.val j.castSucc = 0) :
    disk.{v} m w = disk.{v} m (pushW (squash (D m)) w) := by
  let f := skipZero j
  have hs : ¬ Surj f := by
    intro h
    obtain ⟨i, hi⟩ := h j
    change (if i = j.castSucc then j.succ else i) = j.castSucc at hi
    split_ifs at hi with he
    · exact (Fin.castSucc_lt_succ (i := j)).ne hi.symm
    · exact he hi
  have hf (i) (hi : w.val i ≠ 0) : f i = i := if_neg (by rintro rfl; contradiction)
  have h1 : pushW f w = w := (push_agree f OrderHom.id w hf).trans (push_id w)
  have h2 : pushW (norm f) w = pushW (squash (D m)) w := by
    apply push_agree
    intro i hi
    rw [norm_apply, hf i hi]
    rfl
  calc
    disk.{v} m w = disk.{v} m (pushW f w) := congrArg _ h1.symm
    _ = pt.{v} (cell m f) w := (pt_cell m f w).symm
    _ = pt.{v} (cell m (norm f)) w := by rw [cell_norm m f hs]
    _ = _ := by rw [pt_cell, h2]

/-- A motion on each disk descends if it respects normalization and the common vertex. -/
structure Motion where
  run : ∀ m, W (D m + 1) → I → RSpace.{v}
  cont : ∀ m, Continuous (fun p : W (D m + 1) × I => run m p.1 p.2)
  face : ∀ (m : ℕ) {n : ℕ} (g : Fin (n + 1) →o Fin (D m + 2)) (w : W n) (t : I),
    ¬ Surj g → run m (pushW (norm g) w) t = run m (pushW g w) t
  base : ∀ (m : ℕ) {n : ℕ} (w : W n) (t : I),
    run m (pushW (OrderHom.const _ 0) w) t = origin.{v}

namespace Motion

variable (M : Motion.{v})

def path {n : ℕ} (s : Simp n) (w : W n) (t : I) : RSpace.{v} :=
  match s with
  | none => origin
  | some ⟨m, g, _⟩ => M.run m (pushW g w) t

lemma path_cell (m : ℕ) {n : ℕ} (g : Fin (n + 1) →o Fin (D m + 2)) (w : W n) (t : I) :
    M.path (cell m g) w t = M.run m (pushW g w) t := by
  unfold cell
  split_ifs with hs ht
  · rfl
  · exact M.face m g w t hs
  · have he : norm g = OrderHom.const _ 0 := by
      ext i
      rw [norm_apply, if_neg (fun hi => ht ⟨i, hi⟩)]
      rfl
    rw [← M.face m g w t hs, he, M.base]
    rfl

lemma path_map {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (s : Simp b) (w : W a) (t : I) :
    M.path (Simp.map f s) w t = M.path s (pushW f w) t := by
  rcases s with _ | ⟨m, g, hg⟩
  · rfl
  · change M.path (cell m (g.comp f)) w t = M.run m (pushW g (pushW f w)) t
    rw [path_cell, push_comp]

lemma cont_path {n : ℕ} (s : Simp n) :
    Continuous (fun p : W n × I => M.path s p.1 p.2) := by
  rcases s with _ | ⟨m, g, hg⟩
  · exact continuous_const
  · exact (M.cont m).comp (((cont_push g).comp continuous_fst).prodMk continuous_snd)

def onCarrier (x : RealizationCarrier Xc.{v}) : C(I, RSpace.{v}) :=
  (ContinuousMap.curry (⟨_, M.cont_path x.2.1.down⟩ :
    C(W x.1.len × I, RSpace.{v}))) x.2.2

lemma compat (x y : RealizationCarrier Xc.{v}) (h : Gluing Xc x y) :
    M.onCarrier x = M.onCarrier y := by
  cases h with
  | @identify a b f s w z hz =>
    have he : z = pushW f.toOrderHom w := Subtype.ext (funext hz)
    subst z
    ext t
    exact M.path_map f.toOrderHom s.down w t

def liftPath : C(RSpace.{v}, C(I, RSpace.{v})) where
  toFun := Quot.lift M.onCarrier M.compat
  continuous_toFun := by
    let instX (a : SimplexCategory) : TopologicalSpace (Xc.{v}.obj (op a)) := ⊥
    let disc (a : SimplexCategory) : DiscreteTopology (Xc.{v}.obj (op a)) := ⟨rfl⟩
    apply continuous_coinduced_dom.mpr
    change Continuous M.onCarrier
    apply continuous_sigma_iff.mpr
    intro a
    apply continuous_prod_of_discrete_left.mpr
    intro s
    exact (ContinuousMap.curry (⟨_, M.cont_path s.down⟩ :
      C(W a.len × I, RSpace.{v}))).continuous

def atTime (t : I) : C(RSpace.{v}, RSpace.{v}) :=
  M.liftPath.uncurry.comp ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩

lemma at_pt {n : ℕ} (s : Simp n) (w : W n) (t : I) :
    M.atTime t (pt s w) = M.path s w t := rfl

lemma deform : (M.atTime 0).Homotopic (M.atTime 1) :=
  ⟨⟨⟨fun p => M.liftPath p.2 p.1,
    M.liftPath.uncurry.continuous.comp (continuous_snd.prodMk continuous_fst)⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

end Motion

lemma push_zero {n : ℕ} (w : W n) (d : ℕ) :
    pushW (OrderHom.const _ 0) w = zeroW d := by
  apply Subtype.ext
  funext j
  by_cases h : (0 : Fin (d + 2)) = j
  · simp [zeroW, pushW, h, w.property.2, unitW]
  · simp [zeroW, pushW, h]

lemma cont_disk (m : ℕ) : Continuous (disk.{v} m) := cont_pt _

def toEdge : Motion.{v} where
  run m w t := disk m (slide w t)
  cont m := (cont_disk m).comp (cont_slide _)
  face m _ g w t hs := by
    rw [slide_face _ _ _ (not_surj_norm (one_le_D m) g), slide_face _ _ _ hs,
      ← pt_cell, ← pt_cell, cell_norm m g hs]
  base m _ w t := by
    rw [slide_face _ _ _ (not_surj_const0 (one_le_D m)), push_zero, disk_zero]

def toRoot : Motion.{v} where
  run m w t := disk m (blend (pushW (squash (D m)) (slide w 1)) (zeroW (D m)) t)
  cont m := by
    have h : Continuous (fun w : W (D m + 1) => slide w 1) :=
      (cont_slide _).comp (continuous_id.prodMk continuous_const)
    exact (cont_disk m).comp ((cont_blend _).comp
      ((((cont_push _).comp h).comp continuous_fst).prodMk continuous_snd))
  face m _ g w t hs := by
    rw [slide_face _ _ _ (not_surj_norm (one_le_D m) g), slide_face _ _ _ hs,
      push_comp, push_comp, squash_comp, squash_comp, norm_norm]
  base m n w t := by
    have he : norm (OrderHom.const (Fin (n + 1)) (0 : Fin (D m + 2))) =
        OrderHom.const _ 0 := by
      ext i
      simp [norm_apply, Fin.ext_iff]
    rw [slide_face _ _ _ (not_surj_const0 (one_le_D m)), push_comp, squash_comp, he,
      push_zero, blend_self, disk_zero]

lemma at_origin (M : Motion.{v}) (t : I) : M.atTime t origin = origin := rfl

lemma at_disk (M : Motion.{v}) (m : ℕ) (w : W (D m + 1)) (t : I) :
    M.atTime t (disk m w) = M.run m w t := by
  unfold disk
  rw [Motion.at_pt, Motion.path_cell, push_id]

lemma disk_ext {f g : C(RSpace.{v}, RSpace.{v})} (h : f origin = g origin)
    (hd : ∀ m w, f (disk m w) = g (disk m w)) : f = g := by
  ext x
  induction x using Quot.inductionOn with
  | _ x =>
    obtain ⟨a, ⟨s⟩, w⟩ := x
    change f (pt s w) = g (pt s w)
    rcases s with _ | ⟨m, k, hk⟩
    · rw [pt_none, h]
    · rw [← cell_canon m k hk, pt_cell]
      exact hd _ _

lemma edge_start : toEdge.{v}.atTime 0 = ContinuousMap.id RSpace.{v} := by
  apply disk_ext
  · rfl
  intro m w
  rw [at_disk]
  exact congrArg (disk m) (slide_zero w)

lemma edge_end : toEdge.{v}.atTime 1 = toRoot.{v}.atTime 0 := by
  apply disk_ext
  · rfl
  intro m w
  rw [at_disk, at_disk]
  change disk m (slide w 1) =
    disk m (blend (pushW (squash (D m)) (slide w 1)) (zeroW (D m)) 0)
  rw [blend_zero]
  obtain ⟨j, hj⟩ := slide_end w
  exact disk_face m _ j hj

lemma root_end : toRoot.{v}.atTime 1 = ContinuousMap.const _ origin.{v} := by
  apply disk_ext
  · rfl
  intro m w
  rw [at_disk]
  change disk m (blend (pushW (squash (D m)) (slide w 1)) (zeroW (D m)) 1) = origin
  rw [blend_one, disk_zero]

end

/-- Slide each disk onto its edge, then contract the edges to their common vertex. -/
theorem hequiv_point_Xc :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization Xc.{v}) PUnit.{v+1}) := by
  have h := toEdge.{v}.deform
  rw [edge_start, edge_end] at h
  have h' := h.trans toRoot.{v}.deform
  rw [root_end] at h'
  refine ⟨⟨ContinuousMap.const _ PUnit.unit, ContinuousMap.const _ origin, h'.symm, ?_⟩⟩
  exact ContinuousMap.Homotopic.refl _

/-- The `m`-th cone has vanishing homology in the positive degree `D m`: it
contracts simplicially onto its apex (`Hhom`), and the constant map factors
through `Δ[0]`. -/
theorem isZero_cone_homology (m : ℕ) :
    IsZero ((Cone.{v} m : SSet.{v}).homology (ModuleCat.of ℤ (ULift.{v} ℤ)) (D m)) :=
  isZero_cone_homology' m

/-- In the minimal sphere `Δ[D m] / ∂Δ[D m]` of odd dimension the top simplex is a
cycle and the indicator of non-base-point simplices is a cocycle, so the degree
`D m` homology is nonzero. -/
theorem not_isZero_sph_homology (m : ℕ) :
    ¬ IsZero ((Sph.{v} m : SSet.{v}).homology (ModuleCat.of ℤ (ULift.{v} ℤ)) (D m)) :=
  not_isZero_sph_homology' m

/-- A finite type `Y` containing `Zc` misses some apex, retracts onto the sphere of
that cone, and the sphere maps into `Xc` through the cone. -/
theorem obstruction_Xc (Y : (Xc.{v}).Subcomplex) (hZY : Zc ≤ Y)
    (hY : FiniteType (Y : SSet.{v})) :
    ∃ (n : ℕ) (S C : SSet.{v}) (i : S ⟶ (Y : SSet.{v})) (r : (Y : SSet.{v}) ⟶ S)
      (a : S ⟶ C) (b : C ⟶ Xc.{v}), i ≫ r = 𝟙 S ∧ i ≫ Y.ι = a ≫ b ∧
      IsZero (C.homology (ModuleCat.of ℤ (ULift.{v} ℤ)) n) ∧
      ¬ IsZero (S.homology (ModuleCat.of ℤ (ULift.{v} ℤ)) n) := by
  obtain ⟨m, hm⟩ := exists_apex_not_mem Y hY
  have hle : Sph.{v} m ≤ Y := (Sph_le_Zc m).trans hZY
  refine ⟨D m, Sph m, Cone m, SSet.Subcomplex.homOfLE hle, retr m Y hm,
    SSet.Subcomplex.homOfLE (Sph_le_Cone m), (Cone m).ι, incl_retr m Y hm hle, ?_,
    isZero_cone_homology m, not_isZero_sph_homology m⟩
  rw [SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι]

end OMA.Disproof504144

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504144.main) := by
  intro h
  obtain ⟨Y, hZY, hY, hiso⟩ :=
    h OMA.Disproof504144.Xc
      (OMA.Disproof504144.hasFiniteCWType_of_hequiv_point _ OMA.Disproof504144.hequiv_point_Xc)
      OMA.Disproof504144.Zc OMA.Disproof504144.finiteType_Zc
  obtain ⟨n, S, C, i, r, a, b, hir, hfac, hC, hS⟩ := OMA.Disproof504144.obstruction_Xc Y hZY hY
  exact OMA.Disproof504144.not_isIso_of_retract _ Y S C i r hir a b hfac n hC hS (hiso n)
