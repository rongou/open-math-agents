import Mathlib

namespace OMA.S_mo_165714

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

section Tensor

variable {R : Type u} [Ring R]

/-- The balancing relations in the tensor product of the underlying abelian groups. -/
def balancing (M : ModuleCat.{u} Rᵐᵒᵖ) (N : ModuleCat.{u} R) :
    Submodule ℤ (M ⊗[ℤ] N) :=
  Submodule.span ℤ { z | ∃ (a : R) (m : M) (n : N),
    z = (MulOpposite.op a • m) ⊗ₜ[ℤ] n - m ⊗ₜ[ℤ] (a • n) }

abbrev balancedTensor (M : ModuleCat.{u} Rᵐᵒᵖ) (N : ModuleCat.{u} R) :=
  (M ⊗[ℤ] N) ⧸ balancing M N

def balancedMap {M M' : ModuleCat.{u} Rᵐᵒᵖ} {N N' : ModuleCat.{u} R}
    (f : M ⟶ M') (g : N ⟶ N') : balancedTensor M N →ₗ[ℤ] balancedTensor M' N' :=
  (balancing M N).mapQ (balancing M' N')
    (TensorProduct.map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)) (by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, m, n, rfl⟩
      change TensorProduct.map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ) _
        ∈ balancing M' N'
      simp only [map_sub, TensorProduct.map_tmul, LinearMap.restrictScalars_apply, map_smul]
      exact Submodule.subset_span ⟨a, f.hom m, g.hom n, rfl⟩)

def balancedTensorRight (M : ModuleCat.{u} Rᵐᵒᵖ) : ModuleCat.{u} R ⥤ ModuleCat.{u} ℤ where
  obj N := ModuleCat.of ℤ (balancedTensor M N)
  map g := ModuleCat.ofHom (balancedMap (𝟙 M) g)
  map_id N := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    rfl
  map_comp g h := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    rfl

def balancedTensorFunctor : ModuleCat.{u} Rᵐᵒᵖ ⥤ ModuleCat.{u} R ⥤ ModuleCat.{u} ℤ where
  obj := balancedTensorRight
  map f :=
    { app := fun N => ModuleCat.ofHom (balancedMap f (𝟙 N))
      naturality := by
        intro N N' g
        apply ModuleCat.hom_ext
        apply Submodule.linearMap_qext
        apply TensorProduct.ext'
        intro m n
        rfl }
  map_id M := by
    ext1
    funext N
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    rfl
  map_comp f g := by
    ext1
    funext N
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    rfl

instance (M : ModuleCat.{u} Rᵐᵒᵖ) : (balancedTensorRight M).Additive where
  map_add := by
    intro N N' g h
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    change (balancing M N').mkQ (m ⊗ₜ[ℤ] (g.hom n + h.hom n)) =
      (balancing M N').mkQ (m ⊗ₜ[ℤ] g.hom n) + (balancing M N').mkQ (m ⊗ₜ[ℤ] h.hom n)
    rw [tmul_add, map_add]

instance (M : ModuleCat.{u} Rᵐᵒᵖ) :
    ((balancedTensorFunctor (R := R)).obj M).PreservesZeroMorphisms :=
  inferInstanceAs (balancedTensorRight M).PreservesZeroMorphisms

instance : (balancedTensorFunctor (R := R)).Additive where
  map_add := by
    intro M M' f g
    ext1
    funext N
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    change (balancing M' N).mkQ ((f.hom m + g.hom m) ⊗ₜ[ℤ] n) =
      (balancing M' N).mkQ (f.hom m ⊗ₜ[ℤ] n) + (balancing M' N).mkQ (g.hom m ⊗ₜ[ℤ] n)
    rw [add_tmul, map_add]

instance : (ComplexShape.down ℤ).TensorSigns where
  ε' := MonoidHom.mk' (fun i : Multiplicative ℤ => Int.negOnePow i.toAdd)
    (fun i j => Int.negOnePow_add i.toAdd j.toAdd)
  rel_add p q r (hpq : q + 1 = p) := by change q + r + 1 = p + r; omega
  add_rel p q r (hpq : q + 1 = p) := by change r + q + 1 = r + p; omega
  ε'_succ p q (hpq : q + 1 = p) := by
    change Int.negOnePow q = -Int.negOnePow p
    rw [← hpq, Int.negOnePow_succ, neg_neg]

noncomputable abbrev tensorComplex (A : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ)
    (C : ChainComplex (ModuleCat.{u} R) ℤ) : ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  HomologicalComplex.mapBifunctor A C balancedTensorFunctor (ComplexShape.down ℤ)

noncomputable abbrev tor (p : ℕ) (M : ModuleCat.{u} Rᵐᵒᵖ) (N : ModuleCat.{u} R) :=
  ((balancedTensorRight M).leftDerived p).obj N

end Tensor

abbrev Bidegree := ℤ × ℤ

abbrev pageShape (r : ℤ) : ComplexShape Bidegree :=
  ComplexShape.up' (-r, r - 1)

abbrev HomologySpectralSequence :=
  SpectralSequence (ModuleCat.{u} ℤ) pageShape 2

abbrev PageNumber := {r : ℤ // 2 ≤ r}

def nextPage (r : PageNumber) : PageNumber :=
  ⟨r.val + 1, by omega⟩

abbrev submoduleObj {G : ModuleCat.{u} ℤ} (S : Submodule ℤ G) : ModuleCat.{u} ℤ :=
  @ModuleCat.of ℤ _ S S.addCommGroup S.module

/-- Realize each page as a subquotient of the second page, with the
successor maps induced by passage from cycles to homology. -/
structure PageRepresentatives (E : HomologySpectralSequence.{u}) where
  cycles : PageNumber → (b : Bidegree) → Submodule ℤ ((E.page 2).X b)
  representative : (r : PageNumber) → (b : Bidegree) →
    submoduleObj (cycles r b) ⟶ (E.page r.val r.property).X b
  surjective : ∀ r b, Function.Surjective (representative r b)
  initial_cycles : ∀ b, cycles ⟨2, le_rfl⟩ b = ⊤
  initial_boundaries : ∀ b, Function.Injective (representative ⟨2, le_rfl⟩ b)
  cycles_descend : ∀ r b, cycles (nextPage r) b ≤ cycles r b
  successor_cycles : ∀ (r : PageNumber) (b : Bidegree) (x : cycles r b),
    x.val ∈ cycles (nextPage r) b ↔
      ((E.page r.val r.property).d b ((pageShape r.val).next b)) (representative r b x) = 0
  successor_map : ∀ (r : PageNumber) (b : Bidegree),
    ∃ lift : submoduleObj (cycles (nextPage r) b) ⟶ (E.page r.val r.property).cycles b,
      (∀ x : cycles (nextPage r) b,
        (lift ≫ (E.page r.val r.property).iCycles b) x =
          representative r b ⟨x.val, cycles_descend r b x.property⟩) ∧
      lift ≫ (E.page r.val r.property).homologyπ b ≫
          (E.iso r.val (nextPage r).val b rfl r.property).hom =
        representative (nextPage r) b

abbrev subquotient {G : ModuleCat.{u} ℤ} (Z B : Submodule ℤ G) : ModuleCat.{u} ℤ :=
  letI : Module ℤ Z := Z.module
  let B' : Submodule ℤ Z := B.comap Z.subtype
  @ModuleCat.of ℤ _ (Z ⧸ B') (Submodule.Quotient.addCommGroup B')
    (Submodule.Quotient.module B')

def PageRepresentatives.boundaries {E : HomologySpectralSequence.{u}}
    (P : PageRepresentatives E) (r : PageNumber) (b : Bidegree) :
    Submodule ℤ ((E.page 2).X b) :=
  letI : Module ℤ (P.cycles r b) := (P.cycles r b).module
  (LinearMap.ker (P.representative r b).hom).map (P.cycles r b).subtype

def PageRepresentatives.limit {E : HomologySpectralSequence.{u}}
    (P : PageRepresentatives E) (b : Bidegree) : ModuleCat.{u} ℤ :=
  subquotient (⨅ r : PageNumber, P.cycles r b)
    (⨆ r : PageNumber, P.boundaries r b)

def ConvergesTo (E : HomologySpectralSequence.{u}) (H : ℤ → ModuleCat.{u} ℤ) : Prop :=
  ∃ (P : PageRepresentatives E) (F : (n : ℤ) → ℤ → Submodule ℤ (H n)),
    (∀ n, Monotone (F n)) ∧
    (∀ n, ∃ lower upper : ℤ, F n lower = ⊥ ∧ F n upper = ⊤) ∧
    ∀ p q : ℤ,
      Nonempty (P.limit (p, q) ≅ subquotient (F (p + q) p) (F (p + q) (p - 1)))

/-- A right module is flat if its tensor functor preserves injections. -/
def RightFlat {R : Type u} [Ring R] (M : ModuleCat.{u} Rᵐᵒᵖ) : Prop :=
  ∀ ⦃N N' : ModuleCat.{u} R⦄ (g : N ⟶ N'), Function.Injective g →
    Function.Injective ((balancedTensorRight M).map g)

noncomputable def torDiagonal {R : Type u} [Ring R]
    (A : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ)
    (C : ChainComplex (ModuleCat.{u} R) ℤ) (p : ℕ) (q : ℤ) : ModuleCat.{u} ℤ :=
  ∐ fun st : {st : ℤ × ℤ // st.1 + st.2 = q} =>
    tor p (A.homology st.val.1) (C.homology st.val.2)

/--
Künneth spectral sequence, asked by Leo.
Source: https://mathoverflow.net/questions/165714

This is the tensor part of the question asking whether 11.34 and 11.35
hold without the assumption of positivity. For arbitrary integer-graded
chain complexes A and C with A degreewise flat, the claim is that the
Tor spectral sequence in the first displayed theorem still converges
to the homology of the ordinary tensor complex.

The line asking about dropping positivity and giving the first and fourth
quadrants is read as allowing all integer q with p nonnegative. The tensor
version in the first scan places Tor degree in p and takes a direct sum
over s + t = q. The total degree is p + q, with p the filtration degree
indicated below the convergence arrow. Following the tensor definition
displayed after the last sentence, the total complex uses direct sums and
d(a ⊗ c) = d(a) ⊗ c + (-1)^s a ⊗ d(c) for a in degree s.
As in the cited book, A consists of right R-modules, represented as left
modules over the opposite ring, and C consists of left R-modules.
The rings are unital. Convergence uses the bounded filtration in
Rotman, chapter 11, with the limit page defined from the intersection
of cycle subgroups and the union of boundary subgroups.

Numerical control: enumerated the kernel and image of multiplication
by 2 on Z/4, both {0, 2}. The bi-infinite complex of free rank-one
Z/4-modules with that differential is acyclic. For C consisting of
Z/2 in degrees -1 and 0 with zero differential, each tensor degree has
four elements and zero differential. Its homology has order four in
each degree, whereas every Tor summand on page two is zero. Andersen
and Grodal give the same obstruction with a single copy of Z/2 in
Remark 2.4. https://arxiv.org/pdf/0704.4002#page=6

Not stated here: The Hom spectral sequence, its quadrant, grading and
product questions, the hereditary and single-module reductions, and
the singular-chain applications are separate parts of the thread.
-/
theorem main : ∀ (R : Type u) [Ring R]
    (A : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ)
    (C : ChainComplex (ModuleCat.{u} R) ℤ),
    (∀ s, RightFlat (A.X s)) →
    ∃ E : HomologySpectralSequence.{u},
      (∀ (r : ℤ) (hr : 2 ≤ r) (p q : ℤ), p < 0 → IsZero ((E.page r hr).X (p, q))) ∧
      (∀ (p : ℕ) (q : ℤ), Nonempty ((E.page 2).X ((p : ℤ), q) ≅ torDiagonal A C p q)) ∧
      ConvergesTo E (fun n => (tensorComplex A C).homology n) := by
  sorry

end OMA.S_mo_165714
