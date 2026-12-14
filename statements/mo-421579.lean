import Mathlib

/-!
# Is Theorem 4.4 in Borel[1976] also true for covering group?

Source: https://mathoverflow.net/questions/421579
Asked by Fuutorider.

The final sentence asks for the case of an n-fold cover of SL₂(F) over a
p-adic field. In that case, both of Borel's adjoints to Iwahori invariants
should be genuine admissible representations for every finite dimensional
module of the genuine Iwahori–Hecke algebra.

Not stated here: The general semisimple-group question and the request for
references. This statement takes the explicitly specified SL₂(F) part.

* The reference to a p-adic field means a characteristic-zero
  nonarchimedean local field. We use the standard Iwahori in SL₂(F), obtained
  by taking the inverse image of the upper triangular subgroup under
  reduction on SL₂ of the valuation ring. All Iwahori subgroups in SL₂(F)
  are conjugate.
* The notation H^ε(G̃,B) uses a lift of B to the cover and a faithful
  character ε of its central kernel. The lift is a continuous group
  splitting over B, as the asker explains in the follow-up
  https://mathoverflow.net/questions/430925. The kernel is cyclic of
  order n, which identifies it with the group of complex n-th roots via ε.
  The covering map is surjective. We quantify over splittings whenever
  they exist, which is when the indicated Hecke algebra is defined.
* As in Borel's theorem, representations and Hecke modules are over ℂ.
  We use the opposite endomorphism algebra of compact induction from the
  product of the central kernel and the lifted Iwahori. On this product
  the inducing character is ε on the kernel and trivial on the lifted
  Iwahori. This is the convolution convention in which left Hecke modules
  have central character ε on the representation side. Evaluation on the
  inducing vector identifies the intertwiner space with Iwahori
  invariants in a genuine representation.
* I(E) and P(E) are specified by their left and right universal
  properties in the smooth genuine category. Admissibility means finite
  dimensional invariants under every compact open subgroup.

Controls: For p = 2 and 3, enumerated SL₂ over ℤ/p²ℤ and checked the
lower-left-entry condition against reduction to the upper triangular
subgroup. The resulting subgroups had orders 16 and 162, respectively,
and were closed under products and inverses. In the finite analogue
C₃ × SL₂(𝔽₂) with the scalar character of order 3, the two Hecke
orbits on ordered pairs of Iwahori cosets have sizes 3 and 6. The
off-diagonal operator T satisfies T² = T + 2I. At the character T = 2,
the balanced tensor quotient and the corresponding Hom kernel each
have dimension 1, and the kernel generator acts by the chosen
primitive cube root. These are checks of the conventions.
-/

namespace OMA.S_mo_421579

open scoped ValuativeRel

universe u

abbrev SL2 (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def integralIwahori (R : Type*) [CommRing R] (m : Ideal R) : Subgroup (SL2 R) where
  carrier := {g | g.val 1 0 ∈ m}
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ m
    simp
  mul_mem' := by
    intro a b ha hb
    change a.val 1 0 ∈ m at ha
    change b.val 1 0 ∈ m at hb
    change (a.val * b.val) 1 0 ∈ m
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact m.add_mem (m.mul_mem_right _ ha) (m.mul_mem_left _ hb)
  inv_mem' := by
    intro a ha
    change a.val 1 0 ∈ m at ha
    change (a⁻¹).val 1 0 ∈ m
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact m.neg_mem ha

noncomputable def iwahori (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Subgroup (SL2 F) :=
  (integralIwahori 𝒪[F] 𝓂[F]).map (Matrix.SpecialLinearGroup.map (𝒪[F]).subtype)

section Representations

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {Z : Subgroup G}

def liftedProduct {B : Type*} [Group B] (s : B →* G) (hZ : Z ≤ Subgroup.center G) :
    Z × B →* G where
  toFun x := x.1.val * s x.2
  map_one' := by simp
  map_mul' x y := by
    have hc := Subgroup.mem_center_iff.mp (hZ y.1.property) (s x.2)
    change (x.1.val * y.1.val) * s (x.2 * y.2) = (x.1.val * s x.2) * (y.1.val * s y.2)
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (s x.2), hc, mul_assoc]

def scalarCharacter {B : Type*} [Group B] (ε : Z →* ℂˣ) :
    Representation ℂ (Z × B) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (ε.comp (MonoidHom.fst Z B)))

noncomputable def compactInduction {B : Type u} [Group B] (s : B →* G)
    (hZ : Z ≤ Subgroup.center G) (ε : Z →* ℂˣ) : Rep.{u} ℂ G :=
  Rep.of ((scalarCharacter (B := B) ε).ind (liftedProduct s hZ))

abbrev HeckeAlgebra (C : Rep.{u} ℂ G) := (C.ρ.IntertwiningMap C.ρ)ᵐᵒᵖ

abbrev Intertwiners (C V : Rep.{u} ℂ G) := C.ρ.IntertwiningMap V.ρ

def isSmooth (V : Rep.{u} ℂ G) : Prop :=
  ∀ v : V, IsOpen {g : G | V.ρ g v = v}

def isGenuine (ε : Z →* ℂˣ) (V : Rep.{u} ℂ G) : Prop :=
  ∀ (z : Z) (v : V), V.ρ z.val v = (ε z : ℂ) • v

def isAdmissible (V : Rep.{u} ℂ G) : Prop :=
  isSmooth V ∧ ∀ K : Subgroup G, IsCompact (K : Set G) → IsOpen (K : Set G) →
    Module.Finite ℂ (Representation.invariants (V.ρ.comp K.subtype))

variable {E : Type u} [AddCommGroup E] [Module ℂ E]
variable {C : Rep.{u} ℂ G} (r : HeckeAlgebra C →ₐ[ℂ] Module.End ℂ E)

def isInduced (ε : Z →* ℂˣ) (I : Rep.{u} ℂ G) : Prop :=
  ∃ unit : E →ₗ[ℂ] Intertwiners C I,
    (∀ a x, unit (r a x) = (unit x).comp (MulOpposite.unop a)) ∧
      ∀ V : Rep.{u} ℂ G, isSmooth V → isGenuine ε V →
        ∀ f : E →ₗ[ℂ] Intertwiners C V,
          (∀ a x, f (r a x) = (f x).comp (MulOpposite.unop a)) →
            ∃! h : Intertwiners I V, ∀ x, (h.comp (unit x)) = f x

def isCoinduced (ε : Z →* ℂˣ) (P : Rep.{u} ℂ G) : Prop :=
  ∃ counit : Intertwiners C P →ₗ[ℂ] E,
    (∀ a x, counit (x.comp (MulOpposite.unop a)) = r a (counit x)) ∧
      ∀ V : Rep.{u} ℂ G, isSmooth V → isGenuine ε V →
        ∀ f : Intertwiners C V →ₗ[ℂ] E,
          (∀ a x, f (x.comp (MulOpposite.unop a)) = r a (f x)) →
            ∃! h : Intertwiners V P, ∀ x, counit (h.comp x) = f x

end Representations

theorem main :
    ∀ (F : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    (n : ℕ) (π : G →* SL2 F) [Finite π.ker]
    (hπ : IsCoveringMap π) (hπsurj : Function.Surjective π)
    (hZ : π.ker ≤ Subgroup.center G) (hn : Nat.card π.ker = n)
    (ε : π.ker →* ℂˣ) (hε : Function.Injective ε)
    (s : iwahori F →* G) (hs : Continuous s) (hsπ : π.comp s = (iwahori F).subtype)
    (E : Type u) [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (r : HeckeAlgebra (compactInduction s hZ ε) →ₐ[ℂ] Module.End ℂ E),
    (∃ I : Rep.{u} ℂ G, isGenuine ε I ∧ isAdmissible I ∧ isInduced r ε I) ∧
    (∃ P : Rep.{u} ℂ G, isGenuine ε P ∧ isAdmissible P ∧ isCoinduced r ε P) := by
  sorry

end OMA.S_mo_421579
