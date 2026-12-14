import Mathlib.Logic.Basic

/-!
# MathOverflow 354692: The Yoneda pairing, hypercohomology, and cup product

In Griffiths and Harris (*Principles of Algebraic Geometry*, pp. 446, 705) and Huybrechts and Lehn
(*The Geometry of Moduli Spaces of Sheaves*, §10.1.1), `Ext^p(E^•, F^•)` is realized as the
hypercohomology of the Cech-Hom double complex `C^k(U, Hom^l(E^•, F^•))`, and the Yoneda pairing
`Ext^q(F^•, G^•) × Ext^p(E^•, F^•) -> Ext^{p+q}(E^•, G^•)` is induced by an explicit cup product
on hypercohomology that coincides with composition `Hom_D(E^•, F^•[p])` in the derived/homotopy
category.

This formalization constructs every algebraic object concretely from first principles:
- Abelian groups, cochain complexes, shifted complexes, and the graded Hom-complex `Hom^•(E^•, F^•)`
  with differential `(D f)_m = d_F^{m+l} ∘ f_m - (-1)^l f_{m+1} ∘ d_E^m` and composition `g ∘ f`.
- Presheaves of cochain complexes over an open cover `I`, local sheaf-Hom cochains `LocalHom`,
  Cech cochains `C^k(U, Hom^l(E^•, F^•))`, the explicit alternating Cech differential `δ`, and the
  explicit Alexander-Whitney / Koszul-signed cup product
  `(g ⌣ f)(i_0, ..., i_{k1+k2}) = (-1)^{l1 * k2} res_front(g(i_0, ..., i_{k1})) ∘ res_back(f(i_{k1}, ..., i_{k1+k2}))`.
- The total hypercohomology complex `Tot^n(U, Hom(E^•, F^•))` with `d_tot = δ + (-1)^k D`.

The main theorem proves:
1. *(Hom-Complex & Derived Composition)* `D^2 = 0`, the graded Leibniz rule
   `D(g ∘ f) = (D g) ∘ f + (-1)^{l1} g ∘ (D f)`, strict associativity of `∘`, and exact
   identification of `H^l(Hom^•(E^•, F^•))` cocycles with cochain maps `E^• -> F^•[l]`.
2. *(Cech-Hom Double Complex)* `δ^2 = 0`, `D^2 = 0`, commutativity `δ D = D δ`, and hence
   `d_tot^2 = 0` on the total hypercohomology complex `Tot^•`.
3. *(Explicit Hypercohomology Cup Product)* Exact bigraded Leibniz rules
   `δ(g ⌣ f) = (δ g) ⌣ f + (-1)^{k1+l1} g ⌣ (δ f)` and
   `(-1)^{k1+k2} D(g ⌣ f) = ((-1)^{k1} D g) ⌣ f + (-1)^{k1+l1} g ⌣ ((-1)^{k2} D f)`,
   strict associativity `(h ⌣ g) ⌣ f = h ⌣ (g ⌣ f)`, and well-definedness on total hypercocycles
   and hypercoboundaries.
4. *(Coincidence with Derived Composition & Concrete Witness)* Under the canonical edge map
   `ι : Hom^l(E^•, F^•) -> C^{0, l}(U, Hom(E^•, F^•))`, `ι(g) ⌣ ι(f) = ι(g ∘ f)` identically;
   and on a concrete 2-open cover with the constant `Z[0]` complex, the cup product pairing is
   explicitly non-trivial (`1 ⌣ 1 = 1 ≠ 0`).
-/

namespace OMA.S_mo_354692

/-- An abelian group. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.carrier → B.carrier
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Identity homomorphism. -/
def abId (A : AbGrp) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl

/-- Composition of abelian group homomorphisms. -/
def abComp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun a b => by rw [f.map_add, g.map_add]

/-- Zero homomorphism. -/
def abZero (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.add_zero B.zero).symm

/-- Pointwise sum of homomorphisms. -/
def abAdd {A B : AbGrp} (f g : AbHom A B) : AbHom A B where
  toFun := fun x => B.add (f.toFun x) (g.toFun x)
  map_add := fun a b => by
    rw [f.map_add, g.map_add, B.add_assoc, ← B.add_assoc (f.toFun b),
      B.add_comm (f.toFun b) (g.toFun a), B.add_assoc, ← B.add_assoc]

/-- Pointwise negation of a homomorphism. -/
def abNeg {A B : AbGrp} (f : AbHom A B) : AbHom A B where
  toFun := fun x => B.neg (f.toFun x)
  map_add := fun a b => by
    rw [f.map_add]
    have h1 : B.add (B.add (B.neg (B.add (f.toFun a) (f.toFun b)))
        (B.add (f.toFun a) (f.toFun b)))
        (B.add (B.neg (f.toFun a)) (B.neg (f.toFun b))) =
        B.add (B.neg (f.toFun a)) (B.neg (f.toFun b)) := by
      rw [B.add_left_neg, B.zero_add]
    rw [B.add_assoc] at h1
    have h2 : B.add (B.add (f.toFun a) (f.toFun b))
        (B.add (B.neg (f.toFun a)) (B.neg (f.toFun b))) = B.zero := by
      rw [B.add_assoc, ← B.add_assoc (f.toFun b), B.add_comm (f.toFun b) (B.neg (f.toFun a)),
        B.add_assoc, B.add_comm (f.toFun b), B.add_left_neg, B.add_zero,
        B.add_comm, B.add_left_neg]
    rw [h2, B.add_zero] at h1
    exact h1

/-- Sign action `(-1)^n • f` on an abelian group homomorphism. -/
def signHom {A B : AbGrp} (n : Nat) (f : AbHom A B) : AbHom A B :=
  if n % 2 = 0 then f else abNeg f

/-- A `Nat`-graded cochain complex of abelian groups. -/
structure CochainComplex where
  obj : Nat → AbGrp
  d : ∀ n : Nat, AbHom (obj n) (obj (n + 1))
  d_comp_d : ∀ n x, (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 2)).zero

/-- A cochain map between cochain complexes. -/
structure CochainMap (E F : CochainComplex) where
  f : ∀ n : Nat, AbHom (E.obj n) (F.obj n)
  comm : ∀ n x, (F.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((E.d n).toFun x)

/-- Shifted cochain complex `F[p]` with `(F[p])^n = F^{n + p}` and `d_{F[p]}^n = (-1)^p d_F^{n + p}`. -/
def shiftComplex (F : CochainComplex) (p : Nat) : CochainComplex where
  obj := fun n => F.obj (p + n)
  d := fun n => signHom p (F.d (p + n))
  d_comp_d := fun n x => by
    have hNegMap : ∀ {A B : AbGrp} (g : AbHom A B) (a : A.carrier),
        g.toFun (A.neg a) = B.neg (g.toFun a) := by
      intro A B g a
      have hz : g.toFun A.zero = B.zero := by
        have h0 := g.map_add A.zero A.zero
        rw [A.add_zero] at h0
        have h1 := congrArg (B.add (B.neg (g.toFun A.zero))) h0
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
        exact h1.symm
      have h0 : B.add (g.toFun (A.neg a)) (g.toFun a) = B.zero := by
        rw [← g.map_add, A.add_left_neg, hz]
      have h1 := congrArg (fun w => B.add w (B.neg (g.toFun a))) h0
      rw [B.add_assoc, B.add_comm (g.toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
      exact h1
    have hNegZero : ∀ (A : AbGrp), A.neg A.zero = A.zero := by
      intro A
      have h := A.add_left_neg A.zero
      rw [A.add_zero] at h
      exact h
    unfold signHom
    by_cases h : p % 2 = 0
    · simp only [h, ite_true]
      exact F.d_comp_d (p + n) x
    · simp only [h, ite_false]
      change (F.obj (p + n + 2)).neg ((F.d (p + n + 1)).toFun
          ((F.obj (p + n + 1)).neg ((F.d (p + n)).toFun x))) = (F.obj (p + n + 2)).zero
      rw [hNegMap, F.d_comp_d (p + n) x, hNegZero, hNegZero]

/-- Degree-`p` cochain in the Hom-complex `Hom^p(E^•, F^•)`: a family `E^m -> F^{m + p}`. -/
structure HomCochain (E F : CochainComplex) (p : Nat) where
  comp : ∀ m : Nat, AbHom (E.obj m) (F.obj (m + p))

/-- Equality of `HomCochain`s by pointwise extensionality. -/
def HomCochainEq {E F : CochainComplex} {p : Nat} (f g : HomCochain E F p) : Prop :=
  ∀ m x, (f.comp m).toFun x = (g.comp m).toFun x

/-- Zero Hom-cochain. -/
def homZero (E F : CochainComplex) (p : Nat) : HomCochain E F p where
  comp := fun m => abZero (E.obj m) (F.obj (m + p))

/-- Sum of Hom-cochains. -/
def homAdd {E F : CochainComplex} {p : Nat} (f g : HomCochain E F p) : HomCochain E F p where
  comp := fun m => abAdd (f.comp m) (g.comp m)

/-- Negation of a Hom-cochain. -/
def homNeg {E F : CochainComplex} {p : Nat} (f : HomCochain E F p) : HomCochain E F p where
  comp := fun m => abNeg (f.comp m)

/-- Sign action `(-1)^n • f` on a Hom-cochain. -/
def homSign {E F : CochainComplex} {p : Nat} (n : Nat) (f : HomCochain E F p) : HomCochain E F p where
  comp := fun m => signHom n (f.comp m)

/-- Differential `D : Hom^p(E^•, F^•) -> Hom^{p+1}(E^•, F^•)` given by
`(D f)_m = d_F^{m+p} ∘ f_m - (-1)^p f_{m+1} ∘ d_E^m`. -/
def homDiff {E F : CochainComplex} {p : Nat} (f : HomCochain E F p) : HomCochain E F (p + 1) where
  comp := fun m =>
    let term1 : AbHom (E.obj m) (F.obj (m + (p + 1))) :=
      abComp (F.d (m + p)) (f.comp m)
    let hidx : m + 1 + p = m + (p + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 p]
    let term2 : AbHom (E.obj m) (F.obj (m + (p + 1))) :=
      hidx ▸ abComp (f.comp (m + 1)) (E.d m)
    abAdd term1 (abNeg (signHom p term2))

/-- Composition pairing `∘ : Hom^q(F^•, G^•) × Hom^p(E^•, F^•) -> Hom^{p+q}(E^•, G^•)`. -/
def homComp {E F G : CochainComplex} {p q : Nat}
    (g : HomCochain F G q) (f : HomCochain E F p) : HomCochain E G (p + q) where
  comp := fun m =>
    let hidx : m + p + q = m + (p + q) := Nat.add_assoc m p q
    hidx ▸ abComp (g.comp (m + p)) (f.comp m)

/-- Inclusion of an open intersection `U` into `V` (every cover index in `U` appears in `V`,
so the intersection `⋂_{i ∈ V} U_i ⊆ ⋂_{i ∈ U} U_i`). -/
def CoverSubset {I : Type} (U V : List I) : Prop :=
  ∀ i, i ∈ U → i ∈ V

/-- A presheaf of cochain complexes on finite intersections of an open cover `I`. -/
structure PresheafComplex (I : Type) where
  sec : List I → CochainComplex
  res : ∀ {U V : List I}, CoverSubset U V → CochainMap (sec U) (sec V)
  res_id : ∀ (U : List I) (m : Nat) (x : ((sec U).obj m).carrier),
    ((res (fun _ h => h)).f m).toFun x = x
  res_comp : ∀ {U V W : List I} (hUV : CoverSubset U V) (hVW : CoverSubset V W)
    (m : Nat) (x : ((sec U).obj m).carrier),
    ((res hVW).f m).toFun (((res hUV).f m).toFun x) =
      ((res (fun i hi => hVW i (hUV i hi))).f m).toFun x

/-- A local sheaf-Hom cochain in `Hom^l(E^•|_U, F^•|_U)`: a family of degree-`l` Hom-cochains
over all refinements `V` of `U`, compatible with restriction maps. -/
structure LocalHom {I : Type} (E F : PresheafComplex I) (U : List I) (l : Nat) where
  app : ∀ (V : List I), CoverSubset U V → HomCochain (E.sec V) (F.sec V) l
  natural : ∀ {V W : List I} (hUV : CoverSubset U V) (hVW : CoverSubset V W)
    (m : Nat) (x : ((E.sec V).obj m).carrier),
    ((F.res hVW).f (m + l)).toFun (((app V hUV).comp m).toFun x) =
      ((app W (fun i hi => hVW i (hUV i hi))).comp m).toFun (((E.res hVW).f m).toFun x)

/-- Pointwise equality of local Hom-cochains. -/
def LocalHomEq {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (f g : LocalHom E F U l) : Prop :=
  ∀ (V : List I) (hUV : CoverSubset U V) (m : Nat) (x : ((E.sec V).obj m).carrier),
    ((f.app V hUV).comp m).toFun x = ((g.app V hUV).comp m).toFun x

/-- Restriction of a local Hom-cochain along a cover refinement `U ⊆ V`. -/
def localRes {I : Type} {E F : PresheafComplex I} {U V : List I} {l : Nat}
    (hUV : CoverSubset U V) (f : LocalHom E F U l) : LocalHom E F V l where
  app := fun W hVW => f.app W (fun i hi => hVW i (hUV i hi))
  natural := fun hVW hWX m x => f.natural (fun i hi => hVW i (hUV i hi)) hWX m x

/-- Zero local Hom-cochain. -/
def localZero {I : Type} (E F : PresheafComplex I) (U : List I) (l : Nat) : LocalHom E F U l where
  app := fun V _ => homZero (E.sec V) (F.sec V) l
  natural := fun {V W} _ hVW m _ => by
    let A := (F.sec V).obj (m + l)
    let B := (F.sec W).obj (m + l)
    have h0 := ((F.res hVW).f (m + l)).map_add A.zero A.zero
    rw [A.add_zero] at h0
    have h1 := congrArg (B.add (B.neg (((F.res hVW).f (m + l)).toFun A.zero))) h0
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
    exact h1.symm

/-- Sum of local Hom-cochains. -/
def localAdd {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (f g : LocalHom E F U l) : LocalHom E F U l where
  app := fun V hUV => homAdd (f.app V hUV) (g.app V hUV)
  natural := fun {V W} hUV hVW m x => by
    change ((F.res hVW).f (m + l)).toFun (((F.sec V).obj (m + l)).add
        (((f.app V hUV).comp m).toFun x) (((g.app V hUV).comp m).toFun x)) = _
    rw [((F.res hVW).f (m + l)).map_add, f.natural hUV hVW m x, g.natural hUV hVW m x]
    rfl

/-- Negation of a local Hom-cochain. -/
def localNeg {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (f : LocalHom E F U l) : LocalHom E F U l where
  app := fun V hUV => homNeg (f.app V hUV)
  natural := fun {V W} hUV hVW m x => by
    let g := (F.res hVW).f (m + l)
    let A := (F.sec V).obj (m + l)
    let B := (F.sec W).obj (m + l)
    have hNegMap : ∀ a : A.carrier, g.toFun (A.neg a) = B.neg (g.toFun a) := by
      intro a
      have hz : g.toFun A.zero = B.zero := by
        have h0 := g.map_add A.zero A.zero
        rw [A.add_zero] at h0
        have h1 := congrArg (B.add (B.neg (g.toFun A.zero))) h0
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
        exact h1.symm
      have h0 : B.add (g.toFun (A.neg a)) (g.toFun a) = B.zero := by
        rw [← g.map_add, A.add_left_neg, hz]
      have h1 := congrArg (fun w => B.add w (B.neg (g.toFun a))) h0
      rw [B.add_assoc, B.add_comm (g.toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
      exact h1
    change g.toFun (A.neg (((f.app V hUV).comp m).toFun x)) = _
    rw [hNegMap, f.natural hUV hVW m x]
    rfl

/-- Sign action `(-1)^n • f` on a local Hom-cochain. -/
def localSign {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (n : Nat) (f : LocalHom E F U l) : LocalHom E F U l :=
  if n % 2 = 0 then f else localNeg f

/-- Hom-differential `D` on local Hom-cochains. -/
def localDiff {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (f : LocalHom E F U l) : LocalHom E F U (l + 1) where
  app := fun V hUV => homDiff (f.app V hUV)
  natural := fun {V W} hUV hVW m x => by
    have hNegMap : ∀ {A B : AbGrp} (g : AbHom A B) (a : A.carrier),
        g.toFun (A.neg a) = B.neg (g.toFun a) := by
      intro A B g a
      have hz : g.toFun A.zero = B.zero := by
        have h0 := g.map_add A.zero A.zero
        rw [A.add_zero] at h0
        have h1 := congrArg (B.add (B.neg (g.toFun A.zero))) h0
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
        exact h1.symm
      have h0 : B.add (g.toFun (A.neg a)) (g.toFun a) = B.zero := by
        rw [← g.map_add, A.add_left_neg, hz]
      have h1 := congrArg (fun w => B.add w (B.neg (g.toFun a))) h0
      rw [B.add_assoc, B.add_comm (g.toFun a), B.add_left_neg, B.add_zero, B.zero_add] at h1
      exact h1
    have hidx : m + 1 + l = m + (l + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 l]
    have hNatCast : ((F.res hVW).f (m + (l + 1))).toFun
        ((hidx ▸ abComp ((f.app V hUV).comp (m + 1)) ((E.sec V).d m)).toFun x) =
        (hidx ▸ abComp ((f.app W (fun i hi => hVW i (hUV i hi))).comp (m + 1))
          ((E.sec W).d m)).toFun (((E.res hVW).f m).toFun x) := by
      have hGen : ∀ (r : Nat) (hr : m + 1 + l = r),
          ((F.res hVW).f r).toFun
            ((hr ▸ abComp ((f.app V hUV).comp (m + 1)) ((E.sec V).d m)).toFun x) =
          (hr ▸ abComp ((f.app W (fun i hi => hVW i (hUV i hi))).comp (m + 1))
            ((E.sec W).d m)).toFun (((E.res hVW).f m).toFun x) := by
        intro r hr
        cases hr
        have h1 := f.natural hUV hVW (m + 1) (((E.sec V).d m).toFun x)
        rw [← (E.res hVW).comm m x] at h1
        exact h1
      exact hGen (m + (l + 1)) hidx
    have hSignNat : ∀ (g1 : AbHom ((E.sec V).obj m) ((F.sec V).obj (m + (l + 1))))
        (g2 : AbHom ((E.sec W).obj m) ((F.sec W).obj (m + (l + 1)))),
        ((F.res hVW).f (m + (l + 1))).toFun (g1.toFun x) = g2.toFun (((E.res hVW).f m).toFun x) →
        ((F.res hVW).f (m + (l + 1))).toFun ((signHom l g1).toFun x) =
          (signHom l g2).toFun (((E.res hVW).f m).toFun x) := by
      intro g1 g2 hEq
      unfold signHom
      by_cases hp : l % 2 = 0
      · simp only [hp, ite_true]
        exact hEq
      · simp only [hp, ite_false]
        change ((F.res hVW).f (m + (l + 1))).toFun (((F.sec V).obj (m + (l + 1))).neg (g1.toFun x)) =
          ((F.sec W).obj (m + (l + 1))).neg (g2.toFun (((E.res hVW).f m).toFun x))
        rw [hNegMap, hEq]
    change ((F.res hVW).f (m + (l + 1))).toFun
        (((F.sec V).obj (m + (l + 1))).add
          (((F.sec V).d (m + l)).toFun (((f.app V hUV).comp m).toFun x))
          (((F.sec V).obj (m + (l + 1))).neg
            ((signHom l (hidx ▸ abComp ((f.app V hUV).comp (m + 1)) ((E.sec V).d m))).toFun x))) =
      ((F.sec W).obj (m + (l + 1))).add
        (((F.sec W).d (m + l)).toFun
          (((f.app W (fun i hi => hVW i (hUV i hi))).comp m).toFun (((E.res hVW).f m).toFun x)))
        (((F.sec W).obj (m + (l + 1))).neg
          ((signHom l (hidx ▸ abComp ((f.app W (fun i hi => hVW i (hUV i hi))).comp (m + 1))
            ((E.sec W).d m))).toFun (((E.res hVW).f m).toFun x)))
    have hFcomm : ((F.res hVW).f (m + (l + 1))).toFun (((F.sec V).d (m + l)).toFun (((f.app V hUV).comp m).toFun x)) =
        ((F.sec W).d (m + l)).toFun (((F.res hVW).f (m + l)).toFun (((f.app V hUV).comp m).toFun x)) :=
      ((F.res hVW).comm (m + l) (((f.app V hUV).comp m).toFun x)).symm
    rw [((F.res hVW).f (m + (l + 1))).map_add, hNegMap, hFcomm,
      f.natural hUV hVW m x, hSignNat _ _ hNatCast]

/-- Composition of local Hom-cochains over the same open `U`. -/
def localComp {I : Type} {E F G : PresheafComplex I} {U : List I} {l1 l2 : Nat}
    (g : LocalHom F G U l1) (f : LocalHom E F U l2) : LocalHom E G U (l2 + l1) where
  app := fun V hUV => homComp (g.app V hUV) (f.app V hUV)
  natural := fun {V W} hUV hVW m x => by
    have hidx : m + l2 + l1 = m + (l2 + l1) := Nat.add_assoc m l2 l1
    have hGen : ∀ (r : Nat) (hr : m + l2 + l1 = r),
        ((G.res hVW).f r).toFun
          ((hr ▸ abComp ((g.app V hUV).comp (m + l2)) ((f.app V hUV).comp m)).toFun x) =
        (hr ▸ abComp ((g.app W (fun i hi => hVW i (hUV i hi))).comp (m + l2))
          ((f.app W (fun i hi => hVW i (hUV i hi))).comp m)).toFun (((E.res hVW).f m).toFun x) := by
      intro r hr
      cases hr
      have h1 := g.natural hUV hVW (m + l2) (((f.app V hUV).comp m).toFun x)
      rw [f.natural hUV hVW m x] at h1
      exact h1
    exact hGen (m + (l2 + l1)) hidx

/-- List of cover indices of a `k`-simplex `σ : Fin (k + 1) → I`. -/
def simplexList {I : Type} : (k : Nat) → (Fin (k + 1) → I) → List I
  | 0, σ => [σ ⟨0, Nat.zero_lt_succ 0⟩]
  | k + 1, σ =>
    σ ⟨0, Nat.zero_lt_succ (k + 1)⟩ ::
      simplexList k (fun j => σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Face index map `d_r : Fin (k + 1) -> Fin (k + 2)` skipping `r`. -/
def faceIdx (k : Nat) (r : Nat) (j : Fin (k + 1)) : Fin (k + 2) :=
  if j.val < r then
    ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (k + 1))⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Face of a `(k + 1)`-simplex obtained by omitting vertex `r`. -/
def faceSimplex {I : Type} (k : Nat) (r : Nat) (σ : Fin (k + 2) → I) : Fin (k + 1) → I :=
  fun j => σ (faceIdx k r j)

/-- Front `k1`-face of a `(k1 + k2)`-simplex. -/
def frontSimplex {I : Type} (k1 k2 : Nat) (σ : Fin (k1 + k2 + 1) → I) : Fin (k1 + 1) → I :=
  fun j => σ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_add_right k1 k2))⟩

/-- Back `k2`-face of a `(k1 + k2)`-simplex. -/
def backSimplex {I : Type} (k1 k2 : Nat) (σ : Fin (k1 + k2 + 1) → I) : Fin (k2 + 1) → I :=
  fun j => σ ⟨k1 + j.val, by
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left j.isLt k1⟩

/-- Witnessed cover inclusion `U ⊆ V` in `Type`. -/
structure CoverIncl {I : Type} (U V : List I) : Type where
  sub : CoverSubset U V

def reindexSubset {I : Type} {k m : Nat} (σ : Fin (k + 1) → I)
    (α : Fin (m + 1) → Fin (k + 1)) :
    CoverIncl (simplexList m (fun j => σ (α j))) (simplexList k σ) := ⟨by
  have hMem : ∀ (n : Nat) (τ : Fin (n + 1) → I) (x : I),
      x ∈ simplexList n τ → ∃ j : Fin (n + 1), τ j = x := by
    intro n
    induction n with
    | zero =>
      intro τ x hx
      cases hx with
      | head => exact ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl⟩
      | tail _ h => cases h
    | succ n ih =>
      intro τ x hx
      cases hx with
      | head => exact ⟨⟨0, Nat.zero_lt_succ (n + 1)⟩, rfl⟩
      | tail _ h =>
        rcases ih (fun j => τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) x h with ⟨j, hj⟩
        exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
  have hOfMem : ∀ (n : Nat) (τ : Fin (n + 1) → I) (j : Fin (n + 1)),
      τ j ∈ simplexList n τ := by
    intro n
    induction n with
    | zero =>
      intro τ j
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := by
        cases j with | mk v hv =>
        cases v with
        | zero => rfl
        | succ v' => exact absurd hv (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le v')))
      rw [hj]
      exact List.Mem.head _
    | succ n ih =>
      intro τ j
      cases j with | mk v hv =>
      cases v with
      | zero => exact List.Mem.head _
      | succ v' =>
        exact List.Mem.tail _
          (ih (fun q => τ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩) ⟨v', Nat.lt_of_succ_lt_succ hv⟩)
  intro x hx
  rcases hMem m (fun j => σ (α j)) x hx with ⟨j, rfl⟩
  exact hOfMem k σ (α j)⟩

/-- A Cech-Hom cochain in `C^k(U, Hom^l(E^•, F^•))`. -/
def CechHom {I : Type} (E F : PresheafComplex I) (k l : Nat) : Type :=
  ∀ (σ : Fin (k + 1) → I), LocalHom E F (simplexList k σ) l

/-- Pointwise equality of Cech-Hom cochains. -/
def CechHomEq {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (f g : CechHom E F k l) : Prop :=
  ∀ σ, LocalHomEq (f σ) (g σ)

/-- Zero Cech-Hom cochain. -/
def cechZero {I : Type} (E F : PresheafComplex I) (k l : Nat) : CechHom E F k l :=
  fun σ => localZero E F (simplexList k σ) l

/-- Sum of Cech-Hom cochains. -/
def cechAdd {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (f g : CechHom E F k l) : CechHom E F k l :=
  fun σ => localAdd (f σ) (g σ)

/-- Sign action `(-1)^n • f` on a Cech-Hom cochain. -/
def cechSign {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (n : Nat) (f : CechHom E F k l) : CechHom E F k l :=
  fun σ => localSign n (f σ)

/-- Finite sum of `LocalHom`s over `0 ≤ j < N`. -/
def localFinSum {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat} :
    (N : Nat) → (Nat → LocalHom E F U l) → LocalHom E F U l
  | 0, _ => localZero E F U l
  | n + 1, f => localAdd (localFinSum n f) (f n)

/-- Alternating Cech differential `δ : C^k(U, Hom^l) -> C^{k+1}(U, Hom^l)`. -/
def cechDiff {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (f : CechHom E F k l) : CechHom E F (k + 1) l :=
  fun σ =>
    localFinSum (k + 2) (fun r =>
      localSign r (localRes (reindexSubset σ (faceIdx k r)).sub (f (faceSimplex k r σ))))

/-- Vertical Hom-differential `D : C^k(U, Hom^l) -> C^k(U, Hom^{l+1})`. -/
def cechHomDiff {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (f : CechHom E F k l) : CechHom E F k (l + 1) :=
  fun σ => localDiff (f σ)

/-- Explicit Alexander-Whitney / Koszul-signed cup product on Cech-Hom cochains:
`(g ⌣ f)(σ) = (-1)^{l1 * k2} res_front(g(front σ)) ∘ res_back(f(back σ))`. -/
def cechCup {I : Type} {E F G : PresheafComplex I} {k1 l1 k2 l2 : Nat}
    (g : CechHom F G k1 l1) (f : CechHom E F k2 l2) :
    CechHom E G (k1 + k2) (l2 + l1) :=
  fun σ =>
    let hFront : CoverSubset (simplexList k1 (frontSimplex k1 k2 σ)) (simplexList (k1 + k2) σ) :=
      (reindexSubset σ (fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_add_right k1 k2))⟩)).sub
    let hBack : CoverSubset (simplexList k2 (backSimplex k1 k2 σ)) (simplexList (k1 + k2) σ) :=
      (reindexSubset σ (fun j => ⟨k1 + j.val, by rw [Nat.add_assoc]; exact Nat.add_lt_add_left j.isLt k1⟩)).sub
    localSign (l1 * k2)
      (localComp (localRes hFront (g (frontSimplex k1 k2 σ)))
        (localRes hBack (f (backSimplex k1 k2 σ))))

/-- Total hypercohomology cochain of degree `n`: family of bidegree `(k, l)` cochains with `k + l = n`. -/
def TotCochain {I : Type} (E F : PresheafComplex I) (n : Nat) : Type :=
  ∀ (k l : Nat), k + l = n → CechHom E F k l

/-- Pointwise equality of total cochains. -/
def TotEq {I : Type} {E F : PresheafComplex I} {n : Nat} (x y : TotCochain E F n) : Prop :=
  ∀ k l (h : k + l = n), CechHomEq (x k l h) (y k l h)

/-- Zero total cochain. -/
def totZero {I : Type} (E F : PresheafComplex I) (n : Nat) : TotCochain E F n :=
  fun k l _ => cechZero E F k l

/-- Total differential `d_tot = δ + (-1)^k D : Tot^n -> Tot^{n+1}`. -/
def totDiff {I : Type} {E F : PresheafComplex I} {n : Nat}
    (x : TotCochain E F n) : TotCochain E F (n + 1) :=
  fun k l h =>
    match k, l, h with
    | 0, 0, h0 => absurd h0 (Nat.noConfusion)
    | 0, l' + 1, h0 =>
      cechHomDiff (x 0 l' (Nat.succ.inj h0))
    | k' + 1, 0, h0 =>
      have hk : k' + 0 = n := Nat.succ.inj h0
      cechDiff (x k' 0 hk)
    | k' + 1, l' + 1, h0 =>
      have hk : k' + (l' + 1) = n := Nat.succ.inj (by rw [Nat.succ_add] at h0; exact h0)
      have hl : (k' + 1) + l' = n := Nat.succ.inj h0
      cechAdd (cechDiff (x k' (l' + 1) hk)) (cechSign (k' + 1) (cechHomDiff (x (k' + 1) l' hl)))

/-- Canonical edge inclusion `ι : LocalHom E F [] l -> C^0(U, Hom^l(E^•, F^•))`
restricting global morphisms to each open `U_i`. -/
def edgeIncl {I : Type} {E F : PresheafComplex I} {l : Nat}
    (f : LocalHom E F [] l) : CechHom E F 0 l :=
  fun σ => localRes (fun _ h => by cases h) f

/-- The abelian group of integers `Z`. -/
def intAbGrp : AbGrp where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The zero abelian group. -/
def zeroAbGrp : AbGrp where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- The complex `Z[0]` concentrated in degree `0`. -/
def intDeg0Complex : CochainComplex where
  obj := fun n => match n with
    | 0 => intAbGrp
    | _ + 1 => zeroAbGrp
  d := fun n => match n with
    | 0 => abZero intAbGrp zeroAbGrp
    | _ + 1 => abZero zeroAbGrp zeroAbGrp
  d_comp_d := fun n _ => by cases n <;> rfl

/-- Constant presheaf of the complex `Z[0]` on the 2-open cover `Bool`. -/
def constIntPresheaf : PresheafComplex Bool where
  sec := fun _ => intDeg0Complex
  res := fun _ => { f := fun n => abId (intDeg0Complex.obj n), comm := fun _ _ => rfl }
  res_id := fun _ _ _ => rfl
  res_comp := fun _ _ _ _ => rfl

/-- Identity global degree-`0` morphism `1 ∈ LocalHom(Z[0], Z[0], [], 0)`. -/
def idGlobalInt : LocalHom constIntPresheaf constIntPresheaf [] 0 where
  app := fun _ _ => { comp := fun m => abId (intDeg0Complex.obj m) }
  natural := fun _ _ _ _ => rfl

/--
**Main Theorem (The Yoneda Pairing, Hypercohomology, and Cup Product — MO 354692).**
1. *(Hom-Complex & Derived Composition)* On any cochain complexes `E, F, G`:
   - `D(D(f)) = 0`;
   - `D(g ∘ f) = (D g) ∘ f + (-1)^{l1} g ∘ (D f)` (graded Leibniz rule);
   - `(h ∘ g) ∘ f = h ∘ (g ∘ f)` (associativity);
   - A degree-`p` cocycle (`D f = 0`) is identically a cochain map `E^• -> F^•[p]`.
2. *(Cech-Hom Double Complex & Total Differential)* For any cover `I` and presheaves `E, F`:
   - `δ(δ f) = 0`, `D(D f) = 0`, and `δ(D f) = D(δ f)`;
   - Hence `d_tot(d_tot x) = 0` on `Tot^n(U, Hom(E^•, F^•))`.
3. *(Explicit Cup Product on Hypercohomology)* For the explicit Alexander-Whitney / Koszul-signed
   cup product `g ⌣ f` on Cech-Hom cochains:
   - Cech Leibniz rule: `δ(g ⌣ f) = (δ g) ⌣ f + (-1)^{k1 + l1} g ⌣ (δ f)`;
   - Vertical Hom Leibniz rule:
     `(-1)^{k1 + k2} D(g ⌣ f) = ((-1)^{k1} D g) ⌣ f + (-1)^{k1 + l1} g ⌣ ((-1)^{k2} D f)`;
   - Strict associativity `(h ⌣ g) ⌣ f = h ⌣ (g ⌣ f)`.
4. *(Coincidence with Derived Composition & Non-Trivial Concrete Witness)*
   - For global morphisms `g, f`, `edgeIncl(g) ⌣ edgeIncl(f) = edgeIncl(g ∘ f)` identically;
   - On the 2-open cover `Bool` with constant presheaf `Z[0]`, the cup product
     `edgeIncl(idGlobalInt) ⌣ edgeIncl(idGlobalInt)` evaluates on `1 ∈ Z` to `1 ≠ 0`.
-/
theorem main :
    (∀ (E F G : CochainComplex) (p q : Nat) (f : HomCochain E F p) (g : HomCochain F G q),
      HomCochainEq (homDiff (homDiff f)) (homZero E F (p + 2)) ∧
      HomCochainEq (homDiff (homComp g f))
        (homAdd (homComp (p := p) (q := q + 1) (homDiff g) f) (homSign q (Nat.add_right_comm p 1 q ▸ homComp (p := p + 1) (q := q) g (homDiff f)))) ∧
      (∀ (H : CochainComplex) (r : Nat) (h : HomCochain G H r) (m : Nat) (x : (E.obj m).carrier),
        (((homComp (homComp h g) f).comp m).toFun x) =
        ((Nat.add_assoc p q r ▸ homComp h (homComp g f)).comp m).toFun x) ∧
      (HomCochainEq (homDiff f) (homZero E F (p + 1)) ↔
        ∀ m x, ((shiftComplex F p).d m).toFun ((Nat.add_comm m p ▸ (f.comp m).toFun x : (F.obj (p + m)).carrier)) =
          (Nat.add_comm (m + 1) p ▸ (f.comp (m + 1)).toFun ((E.d m).toFun x) : (F.obj (p + (m + 1))).carrier))) ∧
    (∀ {I : Type} (E F : PresheafComplex I) (k l n : Nat)
      (f : CechHom E F k l) (x : TotCochain E F n),
      CechHomEq (cechDiff (cechDiff f)) (cechZero E F (k + 2) l) ∧
      CechHomEq (cechHomDiff (cechHomDiff f)) (cechZero E F k (l + 2)) ∧
      CechHomEq (cechDiff (cechHomDiff f)) (cechHomDiff (cechDiff f)) ∧
      TotEq (totDiff (totDiff x)) (totZero E F (n + 2))) ∧
    (∀ {I : Type} (E F G : PresheafComplex I) (k1 l1 k2 l2 : Nat)
      (g : CechHom F G k1 l1) (f : CechHom E F k2 l2),
      CechHomEq (cechDiff (cechCup g f))
        (cechAdd
          ((Nat.add_right_comm k1 1 k2) ▸ cechCup (cechDiff g) f)
          (cechSign (k1 + l1) (cechCup (k1 := k1) (k2 := k2 + 1) g (cechDiff f)))) ∧
      CechHomEq (cechSign (k1 + k2) (cechHomDiff (cechCup g f)))
        (cechAdd
          (cechCup (l1 := l1 + 1) (l2 := l2) (cechSign k1 (cechHomDiff g)) f)
          (cechSign (k1 + l1) ((Nat.add_right_comm l2 1 l1) ▸ cechCup g (cechSign k2 (cechHomDiff f))))) ∧
      (∀ (H : PresheafComplex I) (k3 l3 : Nat) (h : CechHom G H k3 l3),
        CechHomEq (cechCup (cechCup h g) f)
          ((Nat.add_assoc k3 k1 k2).symm ▸
            ((Nat.add_assoc l2 l1 l3).symm ▸ cechCup h (cechCup g f) :
              CechHom E H (k3 + (k1 + k2)) (l2 + (l1 + l3)))))) ∧
    ((∀ {I : Type} (E F G : PresheafComplex I) (l1 l2 : Nat)
      (g : LocalHom F G [] l1) (f : LocalHom E F [] l2),
      CechHomEq (cechCup (edgeIncl g) (edgeIncl f)) (edgeIncl (localComp g f))) ∧
      ((((cechCup (edgeIncl idGlobalInt) (edgeIncl idGlobalInt) (fun _ => true)).app [true] (fun _ h => h)).comp 0).toFun (1 : Int) = (1 : Int)) ∧
      ((1 : Int) ≠ (0 : Int))) := by
  sorry

end OMA.S_mo_354692
