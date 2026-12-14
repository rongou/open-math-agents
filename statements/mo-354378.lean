import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Relative de Rham cohomology of a commutative k-algebra with respect to an ideal

Formalization of MathOverflow 354378:
For a commutative unital k-algebra A and an ideal I ⊆ A, let Ω•_{A/k} and Ω•_{(A/I)/k} be
algebraic de Rham complexes linked by a degreewise surjective quotient cochain map
π : Ω•_{A/k} → Ω•_{(A/I)/k} lifting the canonical projection A → A/I in degree 0.
Defining the relative de Rham complex as the kernel subcomplex C•(A, I) = ker(π) confirms that:

1. 0 → C•(A, I) → Ω•_{A/k} → Ω•_{(A/I)/k} → 0 is a short exact sequence of cochain complexes,
   with degree-0 term canonically identified with I (a ∈ ker(π_0) ↔ a ∈ I), and the Leibniz rule
   yields d_0(1) = 0 and multiplicative closure of H^0_dR(A, I) = {a ∈ I | d_0 a = 0}.
2. The short exact sequence induces a long exact sequence in relative de Rham cohomology
   0 → H^0(A, I) → H^0(A) → H^0(A/I) → H^1(A, I) → H^1(A) → H^1(A/I) → ...
   via a k-linear connecting homomorphism δ^n : H^n(A/I) → H^{n+1}(A, I).
3. The canonical inclusion C•(A, I) → Cone(π)[-1] into the homotopy fiber (shifted mapping cone)
   is a quasi-isomorphism, inducing k-linear bijections H^n(A, I) ≃ H^n(Cone(π)[-1]) for all n.
4. Extreme ideal cases: when Ω•_{(A/I)/k} is trivial (I = A), H^n(A, I) → H^n(A) is bijective;
   when π is degreewise injective (I = 0), H^n(A, I) = 0 and H^n(A) → H^n(A/I) is bijective.
-/

namespace OMA.S_mo_354378

/-- A k-module object bundled with its additive group and k-module structure. -/
structure ModObj (k : Type) [CommRing k] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]

instance {k : Type} [CommRing k] (M : ModObj k) : AddCommGroup M.carrier :=
  M.addCommGroup

instance {k : Type} [CommRing k] (M : ModObj k) : Module k M.carrier :=
  M.module

/-- A non-negatively graded cochain complex of k-modules. -/
structure CochainComplex (k : Type) [CommRing k] where
  obj : ℕ → ModObj k
  d : ∀ n : ℕ, (obj n).carrier →ₗ[k] (obj (n + 1)).carrier
  d_comp_d : ∀ (n : ℕ) (x : (obj n).carrier), d (n + 1) (d n x) = 0

/-- A morphism of cochain complexes of k-modules. -/
structure CochainMap {k : Type} [CommRing k] (C D : CochainComplex k) where
  map : ∀ n : ℕ, (C.obj n).carrier →ₗ[k] (D.obj n).carrier
  comm : ∀ (n : ℕ) (x : (C.obj n).carrier), map (n + 1) (C.d n x) = D.d n (map n x)

/-- An algebraic de Rham complex of a commutative unital k-algebra A:
degree 0 is A, higher degrees are k-modules Ω^{n+1}, and d_0 : A → Ω^1 is a k-derivation
satisfying the Leibniz rule. -/
structure AlgebraicDeRham (k A : Type) [CommRing k] [CommRing A] [Algebra k A] where
  forms : ℕ → ModObj k
  [omega1Module : Module A (forms 0).carrier]
  d0 : A →ₗ[k] (forms 0).carrier
  leibniz : ∀ a b : A, d0 (a * b) = a • d0 b + b • d0 a
  dSucc : ∀ n : ℕ, (forms n).carrier →ₗ[k] (forms (n + 1)).carrier
  d0_comp : ∀ a : A, dSucc 0 (d0 a) = 0
  dSucc_comp : ∀ (n : ℕ) (x : (forms n).carrier), dSucc (n + 1) (dSucc n x) = 0

instance {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (Ω : AlgebraicDeRham k A) :
    Module A (Ω.forms 0).carrier :=
  Ω.omega1Module

/-- The underlying cochain complex 0 → A → Ω^1 → Ω^2 → ... of an algebraic de Rham complex. -/
def AlgebraicDeRham.toComplex {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (Ω : AlgebraicDeRham k A) : CochainComplex k where
  obj
    | 0 => ⟨A⟩
    | n + 1 => Ω.forms n
  d
    | 0 => Ω.d0
    | n + 1 => Ω.dSucc n
  d_comp_d
    | 0, a => Ω.d0_comp a
    | n + 1, x => Ω.dSucc_comp n x

/-- A degreewise surjective cochain map Ω•_{A/k} → Ω•_{(A/I)/k} lifting the canonical quotient
projection A → A ⧸ I in degree 0. -/
structure DeRhamQuotientMap {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I)) where
  toCochainMap : CochainMap ΩA.toComplex ΩQ.toComplex
  deg0_mk : ∀ a : A, toCochainMap.map 0 a = Ideal.Quotient.mk I a
  surj : ∀ n : ℕ, Function.Surjective (toCochainMap.map n)

/-- The kernel subcomplex ker(f) of a cochain map f : C → D, defining the relative de Rham
complex C•(A, I) = ker(π : Ω•_{A/k} → Ω•_{(A/I)/k}). -/
def relComplex {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) : CochainComplex k where
  obj n := ⟨LinearMap.ker (f.map n)⟩
  d n :=
    { toFun := fun x => ⟨C.d n x.1, by
        change f.map (n + 1) (C.d n x.1) = 0
        rw [f.comm n x.1, x.2, map_zero]⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add (C.d n) x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul (C.d n) c x.1 }
  d_comp_d n x := by
    apply Subtype.ext
    exact C.d_comp_d n x.1

/-- Canonical inclusion cochain map ker(f) ↪ C. -/
def relIncl {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) : CochainMap (relComplex f) C where
  map n := (LinearMap.ker (f.map n)).subtype
  comm _ _ := rfl

/-- Cocycles Z^n(C) = ker(d^n) inside C^n. -/
def cocycles {k : Type} [CommRing k] (C : CochainComplex k) (n : ℕ) :
    Submodule k (C.obj n).carrier :=
  LinearMap.ker (C.d n)

/-- Differential d^n viewed as a k-linear map C^n → Z^{n+1}(C). -/
def dToCocycles {k : Type} [CommRing k] (C : CochainComplex k) (n : ℕ) :
    (C.obj n).carrier →ₗ[k] cocycles C (n + 1) where
  toFun x := ⟨C.d n x, C.d_comp_d n x⟩
  map_add' x y := by apply Subtype.ext; exact map_add (C.d n) x y
  map_smul' c x := by apply Subtype.ext; exact map_smul (C.d n) c x

/-- Coboundaries B^n(C) inside Z^n(C): ⊥ in degree 0, and im(d^{n-1}) in degree n ≥ 1. -/
def coboundaries {k : Type} [CommRing k] (C : CochainComplex k) :
    ∀ n : ℕ, Submodule k (cocycles C n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (dToCocycles C n)

/-- Degree-n cohomology H^n(C) = Z^n(C) ⧸ B^n(C). -/
abbrev Cohom {k : Type} [CommRing k] (C : CochainComplex k) (n : ℕ) : Type :=
  cocycles C n ⧸ coboundaries C n

/-- Induced k-linear map on cocycles Z^n(C) → Z^n(D). -/
def cocyclesMap {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (n : ℕ) : cocycles C n →ₗ[k] cocycles D n where
  toFun z := ⟨f.map n z.1, by
    change D.d n (f.map n z.1) = 0
    rw [← f.comm n z.1, z.2, map_zero]⟩
  map_add' x y := by apply Subtype.ext; exact map_add (f.map n) x.1 y.1
  map_smul' c x := by apply Subtype.ext; exact map_smul (f.map n) c x.1

/-- Induced k-linear map on cohomology H^n(C) → H^n(D). -/
def cohomMap {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) (n : ℕ) : Cohom C n →ₗ[k] Cohom D n :=
  Submodule.mapQ (coboundaries C n) (coboundaries D n) (cocyclesMap f n) (by
    cases n with
    | zero =>
      intro z hz
      change z = 0 at hz
      subst hz
      simp [coboundaries]
    | succ m =>
      rintro z ⟨x, rfl⟩
      refine ⟨f.map m x, ?_⟩
      apply Subtype.ext
      exact (f.comm m x).symm)

/-- The homotopy fiber (shifted mapping cone Cone(f)[-1]) of a cochain map f : C → D,
with degree-0 term C^0, degree-(n+1) term C^{n+1} × D^n, and differential
D^0(x) = (d x, f x), D^{n+1}(x, y) = (d x, f x - d y). -/
def mappingFiber {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) : CochainComplex k where
  obj
    | 0 => C.obj 0
    | n + 1 => ⟨(C.obj (n + 1)).carrier × (D.obj n).carrier⟩
  d
    | 0 =>
      { toFun := fun x => (C.d 0 x, f.map 0 x)
        map_add' := fun x y => by
          ext
          · exact map_add (C.d 0) x y
          · exact map_add (f.map 0) x y
        map_smul' := fun c x => by
          ext
          · exact map_smul (C.d 0) c x
          · exact map_smul (f.map 0) c x }
    | n + 1 =>
      { toFun := fun p => (C.d (n + 1) p.1, f.map (n + 1) p.1 - D.d n p.2)
        map_add' := fun p q => by
          ext
          · exact map_add (C.d (n + 1)) p.1 q.1
          · change f.map (n + 1) (p.1 + q.1) - D.d n (p.2 + q.2) =
              (f.map (n + 1) p.1 - D.d n p.2) + (f.map (n + 1) q.1 - D.d n q.2)
            rw [map_add, map_add, sub_add_sub_comm]
        map_smul' := fun c p => by
          ext
          · exact map_smul (C.d (n + 1)) c p.1
          · change f.map (n + 1) (c • p.1) - D.d n (c • p.2) =
              c • (f.map (n + 1) p.1 - D.d n p.2)
            rw [map_smul, map_smul, smul_sub] }
  d_comp_d
    | 0, x => by
      ext
      · exact C.d_comp_d 0 x
      · change f.map 1 (C.d 0 x) - D.d 0 (f.map 0 x) = 0
        rw [f.comm 0 x, sub_self]
    | n + 1, p => by
      ext
      · exact C.d_comp_d (n + 1) p.1
      · change f.map (n + 2) (C.d (n + 1) p.1) -
            D.d (n + 1) (f.map (n + 1) p.1 - D.d n p.2) = 0
        rw [f.comm (n + 1) p.1, map_sub, D.d_comp_d n p.2, sub_zero, sub_self]

/-- Canonical cochain inclusion ker(f) → Cone(f)[-1], sending x ↦ x in degree 0 and
x ↦ (x, 0) in degree n + 1. -/
def fiberIncl {k : Type} [CommRing k] {C D : CochainComplex k}
    (f : CochainMap C D) : CochainMap (relComplex f) (mappingFiber f) where
  map
    | 0 => (LinearMap.ker (f.map 0)).subtype
    | n + 1 =>
      { toFun := fun x => (x.1, 0)
        map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
        map_smul' := fun c _ => Prod.ext rfl (smul_zero c).symm }
  comm
    | 0, x =>
      Prod.ext rfl (x.2.symm : (0 : (D.obj 0).carrier) = f.map 0 x.1)
    | n + 1, x =>
      Prod.ext rfl (by
        change (0 : (D.obj (n + 1)).carrier) = f.map (n + 1) x.1 - D.d n 0
        rw [x.2, map_zero, sub_self])

theorem main :
    (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I))
      (q : DeRhamQuotientMap I ΩA ΩQ),
      (∀ n : ℕ,
        Function.Injective ((relIncl q.toCochainMap).map n) ∧
        Function.Surjective (q.toCochainMap.map n) ∧
        LinearMap.range ((relIncl q.toCochainMap).map n) =
          LinearMap.ker (q.toCochainMap.map n)) ∧
      (∀ a : A, a ∈ LinearMap.ker (q.toCochainMap.map 0) ↔ a ∈ I) ∧
      (ΩA.d0 1 = 0 ∧
        ∀ a b : A, a ∈ I → ΩA.d0 a = 0 → ΩA.d0 b = 0 →
          a * b ∈ I ∧ ΩA.d0 (a * b) = 0)) ∧
    (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I))
      (q : DeRhamQuotientMap I ΩA ΩQ),
      ∃ δ : ∀ n : ℕ, Cohom ΩQ.toComplex n →ₗ[k] Cohom (relComplex q.toCochainMap) (n + 1),
        Function.Injective (cohomMap (relIncl q.toCochainMap) 0) ∧
        ∀ n : ℕ,
          LinearMap.ker (cohomMap q.toCochainMap n) =
            LinearMap.range (cohomMap (relIncl q.toCochainMap) n) ∧
          LinearMap.ker (δ n) =
            LinearMap.range (cohomMap q.toCochainMap n) ∧
          LinearMap.ker (cohomMap (relIncl q.toCochainMap) (n + 1)) =
            LinearMap.range (δ n)) ∧
    (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I))
      (q : DeRhamQuotientMap I ΩA ΩQ) (n : ℕ),
      Function.Bijective (cohomMap (fiberIncl q.toCochainMap) n)) ∧
    (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (I : Ideal A) (ΩA : AlgebraicDeRham k A) (ΩQ : AlgebraicDeRham k (A ⧸ I))
      (q : DeRhamQuotientMap I ΩA ΩQ),
      ((∀ n : ℕ, Subsingleton (ΩQ.toComplex.obj n).carrier) →
        ∀ n : ℕ, Function.Bijective (cohomMap (relIncl q.toCochainMap) n)) ∧
      ((∀ n : ℕ, Function.Injective (q.toCochainMap.map n)) →
        ∀ n : ℕ,
          Subsingleton (Cohom (relComplex q.toCochainMap) n) ∧
          Function.Bijective (cohomMap q.toCochainMap n))) := by
  sorry

end OMA.S_mo_354378
