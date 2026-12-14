import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fredholmness of Dirac Operators with Coercivity at Infinity (MO-408770)

A complete Riemannian spin manifold with a Dirac operator `D` satisfying a uniform
coercivity bound `‖D s‖ ≥ c ‖s‖` outside a compact subset `K` yields a Fredholm
self-adjoint operator `D`, and under a `ℤ/2`-grading `ι` anticommuting with `D`,
both chiral components `D⁺` and `D⁻` are Fredholm with `ind(D⁻) = -ind(D⁺)`.

We formalize the three core functional-analytic theorems on a complex Hilbert space `H`:
1. **Coercive cutoff estimate and finite-dimensionality of low-energy spectral subspaces**:
   from coercivity outside a cutoff `M`, bounded commutator `‖[D, 1 - M]‖ ≤ β` with
   `b + β < c`, and local compactness of `M` on `V_b` (`‖D u‖ ≤ b ‖u‖`), we obtain
   `‖u‖ ≤ (c / (c - (b + β))) ‖M u‖` on `V_b` and deduce `FiniteDimensional ℂ V_b` via Riesz.
2. **Fredholmness of the full operator `D`**: a closed self-adjoint operator admitting
   a finite-dimensional invariant spectral subspace `V` with a spectral gap `b > 0` on `Vᗮ`
   is Fredholm with index `0`.
3. **Chiral splitting under a grading `ι`**: for any Fredholm self-adjoint operator `D`
   anticommuting with a self-adjoint unitary involution `ι`, the restricted chiral
   operators `D⁺ : dom⁺ → H⁻` and `D⁻ : dom⁻ → H⁺` are both Fredholm, satisfy
   `finrank (ran D⁺)ᗮ = finrank (ker D⁻)` and `finrank (ran D⁻)ᗮ = finrank (ker D⁺)`,
   and obey `ind(D⁻) = -ind(D⁺)`.
-/

namespace OMA.S_mo_408770

/-- An unbounded linear operator `D : dom → K` defined on a linear subspace `dom ⊆ H`
between complex inner product spaces. -/
structure UnboundedOp (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  dom : Submodule ℂ H
  toLinearMap : dom →ₗ[ℂ] K

/-- The kernel of an unbounded operator viewed as a submodule of the ambient space `H`. -/
def kerSubmodule {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (D : UnboundedOp H K) : Submodule ℂ H :=
  Submodule.map D.dom.subtype (LinearMap.ker D.toLinearMap)

/-- The range of an unbounded operator as a submodule of the target space `K`. -/
def rangeSubmodule {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (D : UnboundedOp H K) : Submodule ℂ K :=
  LinearMap.range D.toLinearMap

/-- An unbounded operator between Hilbert spaces is Fredholm if its kernel is
finite-dimensional, its range is closed, and the orthogonal complement of its range
is finite-dimensional. -/
def IsFredholm {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (D : UnboundedOp H K) : Prop :=
  FiniteDimensional ℂ (kerSubmodule D) ∧
  IsClosed (rangeSubmodule D : Set K) ∧
  FiniteDimensional ℂ (rangeSubmodule D)ᗮ

/-- The Fredholm index `dim(ker D) - dim((ran D)ᗮ)` of an unbounded operator. -/
noncomputable def fredholmIndex {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (D : UnboundedOp H K) : ℤ :=
  (Module.finrank ℂ (kerSubmodule D) : ℤ) - (Module.finrank ℂ (rangeSubmodule D)ᗮ : ℤ)

/-- A `ℤ/2`-grading on a complex Hilbert space: a bounded self-adjoint involution `ι`. -/
structure Grading (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  toCLM : H →L[ℂ] H
  sq_eq_id : ∀ u : H, toCLM (toCLM u) = u
  isSymmetric : ∀ u v : H, inner ℂ (toCLM u) v = inner ℂ u (toCLM v)

/-- The `+1`-eigenspace `H⁺ = ker(ι - 1)` of a grading `ι`. -/
def evenSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Grading H) : Submodule ℂ H :=
  LinearMap.ker (ι.toCLM.toLinearMap - LinearMap.id)

/-- The `-1`-eigenspace `H⁻ = ker(ι + 1)` of a grading `ι`. -/
def oddSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Grading H) : Submodule ℂ H :=
  LinearMap.ker (ι.toCLM.toLinearMap + LinearMap.id)

/-- The chiral operator `D⁺ : dom(D) ∩ H⁺ → H⁻` induced by an odd-graded operator `D`. -/
noncomputable def chiralPlus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : UnboundedOp H H) (ι : Grading H)
    (hι_dom : ∀ u ∈ D.dom, ι.toCLM u ∈ D.dom)
    (hanti : ∀ u : D.dom, D.toLinearMap ⟨ι.toCLM u.1, hι_dom u.1 u.2⟩ = -(ι.toCLM (D.toLinearMap u))) :
    UnboundedOp (evenSubspace ι) (oddSubspace ι) where
  dom := Submodule.comap (evenSubspace ι).subtype D.dom
  toLinearMap :=
    { toFun := fun u =>
        ⟨D.toLinearMap ⟨u.1.1, u.2⟩, by
          rw [oddSubspace, LinearMap.mem_ker]
          have hu : ι.toCLM u.1.1 = u.1.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp u.1.2)
          have h1 := hanti ⟨u.1.1, u.2⟩
          have h2 : D.toLinearMap ⟨ι.toCLM u.1.1, hι_dom u.1.1 u.2⟩ =
              D.toLinearMap ⟨u.1.1, u.2⟩ := congrArg D.toLinearMap (Subtype.ext hu)
          change ι.toCLM (D.toLinearMap ⟨u.1.1, u.2⟩) + D.toLinearMap ⟨u.1.1, u.2⟩ = 0
          have h3 : ι.toCLM (D.toLinearMap ⟨u.1.1, u.2⟩) = -(D.toLinearMap ⟨u.1.1, u.2⟩) := by
            have := congrArg Neg.neg (h2.symm.trans h1)
            simpa using this.symm
          rw [h3, neg_add_cancel]⟩
      map_add' := fun u v => Subtype.ext (D.toLinearMap.map_add ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩)
      map_smul' := fun c u => Subtype.ext (D.toLinearMap.map_smul c ⟨u.1.1, u.2⟩) }

/-- The chiral operator `D⁻ : dom(D) ∩ H⁻ → H⁺` induced by an odd-graded operator `D`. -/
noncomputable def chiralMinus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : UnboundedOp H H) (ι : Grading H)
    (hι_dom : ∀ u ∈ D.dom, ι.toCLM u ∈ D.dom)
    (hanti : ∀ u : D.dom, D.toLinearMap ⟨ι.toCLM u.1, hι_dom u.1 u.2⟩ = -(ι.toCLM (D.toLinearMap u))) :
    UnboundedOp (oddSubspace ι) (evenSubspace ι) where
  dom := Submodule.comap (oddSubspace ι).subtype D.dom
  toLinearMap :=
    { toFun := fun u =>
        ⟨D.toLinearMap ⟨u.1.1, u.2⟩, by
          rw [evenSubspace, LinearMap.mem_ker]
          have hu : ι.toCLM u.1.1 = -u.1.1 := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp u.1.2)
          have h1 := hanti ⟨u.1.1, u.2⟩
          have h2 : D.toLinearMap ⟨ι.toCLM u.1.1, hι_dom u.1.1 u.2⟩ =
              -(D.toLinearMap ⟨u.1.1, u.2⟩) := by
            have : (⟨ι.toCLM u.1.1, hι_dom u.1.1 u.2⟩ : D.dom) = -⟨u.1.1, u.2⟩ := Subtype.ext hu
            rw [this, map_neg]
          change ι.toCLM (D.toLinearMap ⟨u.1.1, u.2⟩) - D.toLinearMap ⟨u.1.1, u.2⟩ = 0
          have h3 : ι.toCLM (D.toLinearMap ⟨u.1.1, u.2⟩) = D.toLinearMap ⟨u.1.1, u.2⟩ := by
            have := congrArg Neg.neg (h2.symm.trans h1)
            simpa using this.symm
          rw [h3, sub_self]⟩
      map_add' := fun u v => Subtype.ext (D.toLinearMap.map_add ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩)
      map_smul' := fun c u => Subtype.ext (D.toLinearMap.map_smul c ⟨u.1.1, u.2⟩) }

theorem main :
    -- 1. Coercive cutoff estimate & Riesz finite-dimensionality of low-energy spectral subspace V
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : UnboundedOp H H) (M : H →L[ℂ] H) (V : Submodule ℂ H) (c b β : ℝ),
      0 < c → 0 ≤ b → 0 ≤ β → b + β < c →
      (hM_dom : ∀ u ∈ D.dom, M u ∈ D.dom) →
      (∀ u : D.dom, c * ‖u.1 - M u.1‖ ≤
        ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem u.2 (hM_dom u.1 u.2)⟩‖) →
      (∀ u : D.dom, ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem u.2 (hM_dom u.1 u.2)⟩ -
        (D.toLinearMap u - M (D.toLinearMap u))‖ ≤ β * ‖u.1‖) →
      (∀ v : H, ‖v - M v‖ ≤ ‖v‖) →
      (hV_dom : V ≤ D.dom) →
      IsClosed (V : Set H) →
      (∀ u : V, ‖D.toLinearMap ⟨u.1, hV_dom u.2⟩‖ ≤ b * ‖(u : H)‖) →
      (∀ s : ℕ → V, (∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => M (s (φ n)))) →
      (∀ u : V, ‖(u : H)‖ ≤ (c / (c - (b + β))) * ‖M u‖) ∧
      (∀ s : ℕ → V, (∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ)) ∧
      FiniteDimensional ℂ V) ∧
    -- 2. Closed self-adjoint operator with finite-dimensional spectral subspace V and gap on Vᗮ is Fredholm with index 0
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : UnboundedOp H H) (V : Submodule ℂ H) (b : ℝ),
      0 < b →
      (hV_dom : V ≤ D.dom) →
      FiniteDimensional ℂ V →
      (∀ u : V, D.toLinearMap ⟨u.1, hV_dom u.2⟩ ∈ V) →
      (∀ u : D.dom, u.1 ∈ Vᗮ → D.toLinearMap u ∈ Vᗮ) →
      (∀ u : D.dom, u.1 ∈ Vᗮ → b * ‖u.1‖ ≤ ‖D.toLinearMap u‖) →
      (∀ (u : ℕ → D.dom) (x y : H),
        Filter.Tendsto (fun n => (u n : H)) Filter.atTop (nhds x) →
        Filter.Tendsto (fun n => D.toLinearMap (u n)) Filter.atTop (nhds y) →
        ∃ hx : x ∈ D.dom, D.toLinearMap ⟨x, hx⟩ = y) →
      (rangeSubmodule D)ᗮ = kerSubmodule D →
      IsFredholm D ∧ fredholmIndex D = 0) ∧
    -- 3. Under a ℤ/2-grading ι anticommuting with a Fredholm self-adjoint D, D⁺ and D⁻ are Fredholm with ind(D⁻) = -ind(D⁺)
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : UnboundedOp H H) (ι : Grading H)
      (hι_dom : ∀ u ∈ D.dom, ι.toCLM u ∈ D.dom)
      (hanti : ∀ u : D.dom,
        D.toLinearMap ⟨ι.toCLM u.1, hι_dom u.1 u.2⟩ = -(ι.toCLM (D.toLinearMap u))),
      IsFredholm D →
      (rangeSubmodule D)ᗮ = kerSubmodule D →
      let Dp := chiralPlus D ι hι_dom hanti
      let Dm := chiralMinus D ι hι_dom hanti
      IsFredholm Dp ∧
      IsFredholm Dm ∧
      Module.finrank ℂ (rangeSubmodule Dp)ᗮ = Module.finrank ℂ (kerSubmodule Dm) ∧
      Module.finrank ℂ (rangeSubmodule Dm)ᗮ = Module.finrank ℂ (kerSubmodule Dp) ∧
      fredholmIndex Dm = -fredholmIndex Dp) := by
  sorry

end OMA.S_mo_408770
