import Mathlib

namespace OMA.S_mo_239512

universe u

/-- An internal category in topological spaces, with composition on the
pullback of target and source. In a composable pair the first arrow is traversed first. -/
structure TopologicalCategory where
  Obj : TopCat.{u}
  Arr : TopCat.{u}
  source : C(Arr, Obj)
  target : C(Arr, Obj)
  identity : C(Obj, Arr)
  comp : C({p : Arr × Arr // target p.1 = source p.2}, Arr)
  source_identity (x : Obj) : source (identity x) = x
  target_identity (x : Obj) : target (identity x) = x
  source_comp (f g : Arr) (h : target f = source g) :
    source (comp ⟨(f, g), h⟩) = source f
  target_comp (f g : Arr) (h : target f = source g) :
    target (comp ⟨(f, g), h⟩) = target g
  identity_comp (f : Arr) :
    comp ⟨(identity (source f), f), target_identity (source f)⟩ = f
  comp_identity (f : Arr) :
    comp ⟨(f, identity (target f)), (source_identity (target f)).symm⟩ = f
  assoc (f g h : Arr) (hfg : target f = source g) (hgh : target g = source h) :
    comp ⟨(comp ⟨(f, g), hfg⟩, h), (target_comp f g hfg).trans hgh⟩ =
      comp ⟨(f, comp ⟨(g, h), hgh⟩), hfg.trans (source_comp g h hgh).symm⟩

abbrev Ordinal (n : ℕ) := Fin (n + 1)

/-- The arrows in the ordinal category. -/
abbrev OrdinalArrow (n : ℕ) := {ij : Ordinal n × Ordinal n // ij.1 ≤ ij.2}

/-- A nerve simplex is a functor from the ordinal, recorded by its
object and arrow coordinates with their subspace topology. -/
abbrev Nerve (D : TopologicalCategory) (n : ℕ) :=
  {p : (Ordinal n → D.Obj) × (OrdinalArrow n → D.Arr) //
    let arrow := fun i j (h : i ≤ j) => p.2 ⟨(i, j), h⟩
    (∀ i j (h : i ≤ j), D.source (arrow i j h) = p.1 i) ∧
    (∀ i j (h : i ≤ j), D.target (arrow i j h) = p.1 j) ∧
    (∀ i, arrow i i le_rfl = D.identity (p.1 i)) ∧
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k)
      (h : D.target (arrow i j hij) = D.source (arrow j k hjk)),
      D.comp ⟨(arrow i j hij, arrow j k hjk), h⟩ = arrow i k (hij.trans hjk))}

def nerveRestrict (D : TopologicalCategory) {m n : ℕ}
    (φ : Ordinal m →o Ordinal n) (x : Nerve D n) : Nerve D m :=
  ⟨(fun i => x.1.1 (φ i),
    fun a => x.1.2 ⟨(φ a.1.1, φ a.1.2), φ.monotone a.2⟩),
    fun i j h => x.2.1 (φ i) (φ j) (φ.monotone h),
    fun i j h => x.2.2.1 (φ i) (φ j) (φ.monotone h),
    fun i => x.2.2.2.1 (φ i),
    fun i j k hij hjk h => x.2.2.2.2 (φ i) (φ j) (φ k) (φ.monotone hij) (φ.monotone hjk) h⟩

def IncreasingLabels (n : ℕ) := {a : Ordinal n → ℕ // StrictMono a}

instance (n : ℕ) : TopologicalSpace (IncreasingLabels n) := ⊥

abbrev UnwoundNerve (D : TopologicalCategory) (n : ℕ) := Nerve D n × IncreasingLabels n

def unwoundRestrict (D : TopologicalCategory) {m n : ℕ}
    (φ : Ordinal m ↪o Ordinal n) (x : UnwoundNerve D n) : UnwoundNerve D m :=
  (nerveRestrict D φ.toOrderHom x.1, ⟨x.2.val ∘ φ, x.2.property.comp φ.strictMono⟩)

abbrev RealizationCells (X : ℕ → Type u) :=
  Σ n : ℕ, X n × stdSimplex ℝ (Ordinal n)

inductive FaceRelation (X : ℕ → Type u)
    (restrict : ∀ {m n : ℕ}, (Ordinal m ↪o Ordinal n) → X n → X m) :
    RealizationCells X → RealizationCells X → Prop where
  | face {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (x : X n)
      (t : stdSimplex ℝ (Ordinal m)) :
      FaceRelation X restrict ⟨m, restrict φ x, t⟩ ⟨n, x, stdSimplex.map φ t⟩

/-- The quotient of the topological sum of the simplex pieces by the face identifications. -/
abbrev FatRealization (X : ℕ → Type u)
    (restrict : ∀ {m n : ℕ}, (Ordinal m ↪o Ordinal n) → X n → X m) :=
  Quot (FaceRelation X restrict)

/--
MathOverflow question 239512 by yisheng, https://mathoverflow.net/questions/239512.

For every category internal in topological spaces, its unwound thin realization and
the fat realization of its nerve are homotopy equivalent. The question identifies
the unwound thin realization with the fat realization of the product of the nerve
and the semisimplicial set of injective increasing maps from the finite ordinals
to the natural numbers. We use that product model, with discrete label spaces.
The question takes the category to be internal in Top. We use continuous
structure maps with composition on the subspace of composable pairs. The
nerve in degree n consists of functors from the ordinal from 0 through n,
with the topology on their object and arrow coordinates. The question
describes the face identifications by setting a barycentric coordinate to
zero. Each fat realization identifies faces by zero insertion and restriction
along the same injection, with the quotient topology of the topological sum.

Not stated here: Well-definedness of tom Dieck's proposed inverse is a separate
question about his formula. A counterexample would refute the same claim.

Wang's later proof is in Theorem 1.3 and its application to equation (2) in
https://arxiv.org/abs/1804.00345.

Lean controls verified that the final vertex of an edge with labels (2, 9)
has label 9 and barycentric coordinates (0, 1). On the face omitting the
middle vertex of a triangle, the labels (2, 5, 9) restrict to (2, 9),
the new edge uses the original arrow from 0 to 2, and the weights
(1/4, 3/4) map to (1/4, 0, 3/4).
-/
theorem main : ∀ D : TopologicalCategory,
    Nonempty (ContinuousMap.HomotopyEquiv
      (FatRealization (UnwoundNerve D) (unwoundRestrict D))
      (FatRealization (Nerve D) (fun φ => nerveRestrict D φ.toOrderHom))) := by
  sorry

end OMA.S_mo_239512
