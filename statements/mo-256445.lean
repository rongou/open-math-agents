import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# mo-256445: Intrinsic Notions of Formally Étale Morphisms via 1-Categorical Adjunctions

This file formalizes the 1-categorical adjunction answer to MathOverflow 256445
("Intrinsic notions of étale?"):

1. **Benchmark adjunction (`Π₀ ⊣ H`)**: For the reflection of setoids (spaces with
   connected-component equivalence relations) onto discrete sets, a morphism's naturality
   square for the unit `X → H(Π₀ X)` is a pullback square if and only if the morphism is
   a trivial covering (bijective on each equivalence class).
2. **Reduction & de Rham adjunctions (`red ⊣ incl` and `ℑ ⊣ ι`)**: On the category `NilCommRing`
   of commutative rings with nilpotent nilradicalIdeal (containing all reduced rings, finite/Artinian/
   Noetherian rings, and square-zero extensions of reduced rings), reduction `R ↦ R / nilradicalIdeal R`
   is left adjoint to the inclusion of reduced rings. Precomposition induces the de Rham stack
   functor `(ℑ X)(R) = X(R_red)` on functor-of-points presheaves, which is left adjoint to the
   inclusion of de Rham local presheaves.
3. **Intrinsic characterization of formal étaleness**: A natural transformation `f : X → Y` of
   presheaves has a pullback naturality square for the de Rham unit `η : Id → ℑ` if and only if
   `f` satisfies unique lifting along all nilpotent thickenings `R → R / I` (`I^n = ⊥`), if and
   only if `f` satisfies Grothendieck's infinitesimal lifting criterion along all square-zero
   thickenings (`I^2 = ⊥`). Moreover, `ℑ`-étale morphisms satisfy pullback cancellation and
   composition closure.
4. **Affine specialization and non-degeneracy**: For any ring homomorphism `φ : A →+* B`,
   `Spec(φ)` is `ℑ`-étale if and only if `φ` satisfies the standard square-zero unique lifting
   criterion on `NilCommRing`. The open immersion `D(2) ↪ Spec(ℤ)` (inverting `2`) is `ℑ`-étale,
   while the affine line `𝔸¹ → Spec(ℤ)` is not `ℑ`-étale.
-/

namespace OMA.S_mo_256445

/-- A commutative square `h ∘ f = k ∘ g` of types is a pullback square when the canonical
comparison map `A → B ×_D C` is bijective (equivalently, every compatible pair `(b, c)` admits
a unique witness `a : A`). -/
def IsPullbackSquare {A B C D : Type} (f : A → B) (g : A → C) (h : B → D) (k : C → D) : Prop :=
  (∀ a : A, h (f a) = k (g a)) ∧
    ∀ (b : B) (c : C), h b = k c → ∃! a : A, f a = b ∧ g a = c

/-- A type equipped with an equivalence relation (modeling connected components). -/
structure SetoidObj where
  carrier : Type
  rel : Setoid carrier

/-- A morphism preserving the equivalence relation. -/
structure SetoidHom (X Y : SetoidObj) where
  toFun : X.carrier → Y.carrier
  map_rel : ∀ {a b : X.carrier}, X.rel.r a b → Y.rel.r (toFun a) (toFun b)

/-- Connected-components quotient `Π₀(X) = X / ~`. -/
def pi0Obj (X : SetoidObj) : Type :=
  Quotient X.rel

/-- Induced map on connected components `Π₀(f) : Π₀(X) → Π₀(Y)`. -/
def pi0Map {X Y : SetoidObj} (f : SetoidHom X Y) : pi0Obj X → pi0Obj Y :=
  Quotient.map' f.toFun (fun _ _ h => f.map_rel h)

/-- Discrete setoid `H(S) = (S, =)`. -/
def discObj (S : Type) : SetoidObj where
  carrier := S
  rel := ⟨Eq, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩

/-- Unit `η_X : X → H(Π₀ X)` of the adjunction `Π₀ ⊣ H`. -/
def pi0Unit (X : SetoidObj) : SetoidHom X (discObj (pi0Obj X)) where
  toFun := Quotient.mk X.rel
  map_rel := fun h => Quotient.sound h

/-- A morphism `f : X → Y` of setoids is a trivial covering if it restricts to a bijection
between each connected component of `X` and the corresponding connected component of `Y`. -/
def IsTrivialCovering {X Y : SetoidObj} (f : SetoidHom X Y) : Prop :=
  ∀ (x : X.carrier) (y : Y.carrier),
    Y.rel.r (f.toFun x) y → ∃! x' : X.carrier, X.rel.r x x' ∧ f.toFun x' = y

/-- The nilradicalIdeal ideal of a commutative ring `R`, consisting of all nilpotent elements. -/
def nilradicalIdeal (R : Type) [CommRing R] : Ideal R where
  carrier := { x : R | IsNilpotent x }
  add_mem' := fun hx hy => (Commute.all _ _).isNilpotent_add hx hy
  zero_mem' := IsNilpotent.zero
  smul_mem' := fun c _ hx => (Commute.all c _).isNilpotent_mul_left hx

/-- Commutative rings whose nilradicalIdeal is nilpotent (`(nilradicalIdeal R)^n = ⊥` for some `n`).
This class contains all reduced rings, all finite/Artinian/Noetherian commutative rings,
and all square-zero extensions of reduced rings. -/
structure NilCommRing where
  carrier : Type
  ring : CommRing carrier
  nilpotent_nilradicalIdeal : ∃ n : ℕ, (nilradicalIdeal carrier) ^ n = ⊥

instance (R : NilCommRing) : CommRing R.carrier := R.ring

/-- Reduced commutative rings (no nonzero nilpotent elements). -/
structure RedCommRing where
  carrier : Type
  ring : CommRing carrier
  isReduced : ∀ x : carrier, IsNilpotent x → x = 0

instance (S : RedCommRing) : CommRing S.carrier := S.ring

/-- Inclusion of reduced commutative rings into `NilCommRing`. -/
abbrev RedCommRing.toNil (S : RedCommRing) : NilCommRing where
  carrier := S.carrier
  ring := S.ring
  nilpotent_nilradicalIdeal := ⟨1, by
    rw [pow_one, eq_bot_iff]
    intro x hx
    exact S.isReduced x hx⟩

/-- Reduction functor `R ↦ R / nilradicalIdeal R` from `NilCommRing` to `RedCommRing`. -/
def NilCommRing.red (R : NilCommRing) : RedCommRing where
  carrier := R.carrier ⧸ nilradicalIdeal R.carrier
  ring := inferInstance
  isReduced := fun x hx => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rcases hx with ⟨n, hn⟩
    have hq : Ideal.Quotient.mk (nilradicalIdeal R.carrier) (r ^ n) = 0 := by
      rw [map_pow]; exact hn
    have hmem : r ^ n ∈ nilradicalIdeal R.carrier := Ideal.Quotient.eq_zero_iff_mem.1 hq
    rcases hmem with ⟨m, hm⟩
    have hrnil : r ∈ nilradicalIdeal R.carrier := ⟨n * m, by rwa [pow_mul]⟩
    exact Ideal.Quotient.eq_zero_iff_mem.2 hrnil

/-- Quotient homomorphism `q_R : R →+* R_red`. -/
def NilCommRing.redMap (R : NilCommRing) : R.carrier →+* R.red.toNil.carrier :=
  Ideal.Quotient.mk (nilradicalIdeal R.carrier)

/-- Functorial action of reduction on ring homomorphisms. -/
def NilCommRing.mapRed {R S : NilCommRing} (φ : R.carrier →+* S.carrier) :
    R.red.toNil.carrier →+* S.red.toNil.carrier :=
  Ideal.Quotient.lift (nilradicalIdeal R.carrier) (S.redMap.comp φ) (fun r hr => by
    rcases hr with ⟨n, hn⟩
    apply Ideal.Quotient.eq_zero_iff_mem.2
    exact ⟨n, by rw [← map_pow, hn, map_zero]⟩)

/-- Quotient of a `NilCommRing` by a nilpotent ideal remains a `NilCommRing`. -/
def quotNilCommRing (R : NilCommRing) (I : Ideal R.carrier) (_hI : ∃ n : ℕ, I ^ n = ⊥) :
    NilCommRing where
  carrier := R.carrier ⧸ I
  ring := inferInstance
  nilpotent_nilradicalIdeal := by
    rcases R.nilpotent_nilradicalIdeal with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [eq_bot_iff]
    intro x hx
    have hsub : nilradicalIdeal (R.carrier ⧸ I) ≤ Ideal.map (Ideal.Quotient.mk I) (nilradicalIdeal R.carrier) := by
      intro y hy
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      rcases hy with ⟨k, hk⟩
      have hmemI : r ^ k ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_pow]; exact hk)
      rcases _hI with ⟨n, hn⟩
      have hrnil : r ∈ nilradicalIdeal R.carrier := by
        refine ⟨k * n, ?_⟩
        rw [pow_mul]
        have hpow : (r ^ k) ^ n ∈ I ^ n := Ideal.pow_mem_pow hmemI n
        rw [hn] at hpow
        exact hpow
      exact Ideal.mem_map_of_mem _ hrnil
    have hx' : x ∈ (Ideal.map (Ideal.Quotient.mk I) (nilradicalIdeal R.carrier)) ^ m :=
      Ideal.pow_right_mono hsub m hx
    rw [← Ideal.map_pow, hm, Ideal.map_bot] at hx'
    exact hx'

/-- Functor-of-points presheaf on `Aff_N = NilCommRing^op` (covariant functor `NilCommRing → Type`). -/
structure AlgPresheaf where
  obj : NilCommRing → Type
  map : ∀ {R S : NilCommRing}, (R.carrier →+* S.carrier) → obj R → obj S
  map_id : ∀ (R : NilCommRing) (x : obj R), map (RingHom.id R.carrier) x = x
  map_comp : ∀ {R S T : NilCommRing} (g : S.carrier →+* T.carrier) (f : R.carrier →+* S.carrier)
    (x : obj R), map (g.comp f) x = map g (map f x)

/-- Natural transformation between functor-of-points presheaves. -/
structure AlgNatTrans (X Y : AlgPresheaf) where
  app : ∀ R : NilCommRing, X.obj R → Y.obj R
  naturality : ∀ {R S : NilCommRing} (φ : R.carrier →+* S.carrier) (x : X.obj R),
    app S (X.map φ x) = Y.map φ (app R x)

/-- Composition of natural transformations. -/
def AlgNatTrans.comp {X Y Z : AlgPresheaf} (g : AlgNatTrans Y Z) (f : AlgNatTrans X Y) :
    AlgNatTrans X Z where
  app := fun R x => g.app R (f.app R x)
  naturality := fun φ x => by rw [f.naturality, g.naturality]

/-- The de Rham stack functor `(ℑ X)(R) = X(R_red)`. -/
def deRham (X : AlgPresheaf) : AlgPresheaf where
  obj := fun R => X.obj R.red.toNil
  map := fun φ => X.map (NilCommRing.mapRed φ)
  map_id := fun R x => by
    have hid : NilCommRing.mapRed (RingHom.id R.carrier) = RingHom.id R.red.toNil.carrier := by
      apply Ideal.Quotient.ringHom_ext
      ext r
      rfl
    rw [hid, X.map_id]
  map_comp := fun g f x => by
    have hcomp : NilCommRing.mapRed (g.comp f) =
        (NilCommRing.mapRed g).comp (NilCommRing.mapRed f) := by
      apply Ideal.Quotient.ringHom_ext
      ext r
      rfl
    rw [hcomp, X.map_comp]

/-- Unit natural transformation `η_X : X → ℑ X` induced by `q_R : R →+* R_red`. -/
def deRhamUnit (X : AlgPresheaf) : AlgNatTrans X (deRham X) where
  app := fun R => X.map R.redMap
  naturality := fun {R S} φ x => by
    change X.map S.redMap (X.map φ x) = X.map (NilCommRing.mapRed φ) (X.map R.redMap x)
    rw [← X.map_comp, ← X.map_comp]
    congr 1

/-- Functorial action `ℑ f : ℑ X → ℑ Y`. -/
def deRhamMap {X Y : AlgPresheaf} (f : AlgNatTrans X Y) :
    AlgNatTrans (deRham X) (deRham Y) where
  app := fun R => f.app R.red.toNil
  naturality := fun φ x => f.naturality (NilCommRing.mapRed φ) x

/-- A presheaf `Y` is de Rham local (in the reflective subcategory of formally étale objects
over the point) if `η_Y : Y(R) → Y(R_red)` is bijective for every `R : NilCommRing`. -/
def IsDeRhamLocal (Y : AlgPresheaf) : Prop :=
  ∀ R : NilCommRing, Function.Bijective ((deRhamUnit Y).app R)

/-- A morphism `f : X → Y` is `ℑ`-étale if its naturality square for `η : Id → ℑ` is a pullback
square at every test ring `R : NilCommRing`. -/
def IsDeRhamEtale {X Y : AlgPresheaf} (f : AlgNatTrans X Y) : Prop :=
  ∀ R : NilCommRing,
    IsPullbackSquare (f.app R) ((deRhamUnit X).app R) ((deRhamUnit Y).app R) ((deRhamMap f).app R)

/-- Unique lifting along all nilpotent thickenings `R → R / I` (`I^n = ⊥`) in `NilCommRing`. -/
def IsNilpotentFormallyEtale {X Y : AlgPresheaf} (f : AlgNatTrans X Y) : Prop :=
  ∀ (R : NilCommRing) (I : Ideal R.carrier) (hI : ∃ n : ℕ, I ^ n = ⊥),
    IsPullbackSquare (f.app R) (X.map (Ideal.Quotient.mk I))
      (Y.map (Ideal.Quotient.mk I)) (f.app (quotNilCommRing R I hI))

/-- Grothendieck's infinitesimal lifting criterion: unique lifting along all square-zero
thickenings `R → R / I` (`I^2 = ⊥`) in `NilCommRing`. -/
def IsSquareZeroFormallyEtale {X Y : AlgPresheaf} (f : AlgNatTrans X Y) : Prop :=
  ∀ (R : NilCommRing) (I : Ideal R.carrier) (hI : I ^ 2 = ⊥),
    IsPullbackSquare (f.app R) (X.map (Ideal.Quotient.mk I))
      (Y.map (Ideal.Quotient.mk I)) (f.app (quotNilCommRing R I ⟨2, hI⟩))

/-- Representable affine scheme presheaf `Spec(A)(R) = (A →+* R)`. -/
def specPresheaf (A : Type) [CommRing A] : AlgPresheaf where
  obj := fun R => A →+* R.carrier
  map := fun φ g => φ.comp g
  map_id := fun _ g => by ext a; rfl
  map_comp := fun _ _ _ => by ext a; rfl

/-- Morphism `Spec(φ) : Spec(B) → Spec(A)` induced by a ring homomorphism `φ : A →+* B`. -/
def specMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    AlgNatTrans (specPresheaf B) (specPresheaf A) where
  app := fun _ h => h.comp φ
  naturality := fun _ _ => RingHom.ext (fun _ => rfl)

/-- Standard ring-theoretic formal étaleness on `NilCommRing`: unique lifting along every
square-zero ideal `I^2 = ⊥`. -/
def RingHomFormallyEtaleOnNil {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  ∀ (R : NilCommRing) (I : Ideal R.carrier), I ^ 2 = ⊥ →
    ∀ (g : A →+* R.carrier) (hBar : B →+* (R.carrier ⧸ I)),
      hBar.comp φ = (Ideal.Quotient.mk I).comp g →
      ∃! h : B →+* R.carrier, h.comp φ = g ∧ (Ideal.Quotient.mk I).comp h = hBar

/-- Terminal presheaf `Spec(ℤ)` (`R ↦ PUnit`). -/
def terminalPresheaf : AlgPresheaf where
  obj := fun _ => PUnit
  map := fun _ _ => PUnit.unit
  map_id := fun _ x => by cases x; rfl
  map_comp := fun _ _ _ => rfl

/-- Open subscheme `D(2) = Spec(ℤ[1/2])` (`R ↦ { u : R // 2 * u = 1 }`). -/
def invertTwoPresheaf : AlgPresheaf where
  obj := fun R => { u : R.carrier // (2 : R.carrier) * u = 1 }
  map := fun φ u => ⟨φ u.1, by rw [← map_ofNat φ 2, ← map_mul, u.2, map_one]⟩
  map_id := fun _ u => by cases u; rfl
  map_comp := fun _ _ u => by cases u; rfl

/-- Canonical morphism `D(2) → Spec(ℤ)`. -/
def invertTwoToTerminal : AlgNatTrans invertTwoPresheaf terminalPresheaf where
  app := fun _ _ => PUnit.unit
  naturality := fun _ _ => rfl

/-- Affine line `𝔸¹ = Spec(ℤ[X])` (`R ↦ R`). -/
def affineLinePresheaf : AlgPresheaf where
  obj := fun R => R.carrier
  map := fun φ x => φ x
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Canonical morphism `𝔸¹ → Spec(ℤ)`. -/
def affineLineToTerminal : AlgNatTrans affineLinePresheaf terminalPresheaf where
  app := fun _ _ => PUnit.unit
  naturality := fun _ _ => rfl

/-- Main theorem for `mo-256445` ("Intrinsic notions of étale?"):

1. **Benchmark `Π₀ ⊣ H`**: `Π₀` is left adjoint to the discrete embedding `H`, and a setoid
   morphism `f : X → Y` has a pullback naturality square for `η : Id → H ∘ Π₀` iff `f` is
   a trivial covering.
2. **1-categorical adjunctions `red ⊣ incl` and `ℑ ⊣ ι`**: Reduction `R ↦ R_red` is left
   adjoint to `RedCommRing ↪ NilCommRing`; precomposition yields the de Rham functor `ℑ`,
   which lands in de Rham local presheaves and is left adjoint to their full subcategory
   inclusion `ι`.
3. **Intrinsic characterization of formal étaleness**: For any presheaf morphism `f : X → Y`,
   having a pullback naturality square for `η : Id → ℑ` is equivalent to unique lifting along
   all nilpotent ideals `I^n = ⊥` and equivalent to Grothendieck's square-zero lifting
   criterion `I^2 = ⊥`. Moreover, `ℑ`-étale morphisms are closed under composition and
   satisfy pullback cancellation.
4. **Affine specialization and non-triviality**: For `φ : A →+* B`, `Spec(φ)` is `ℑ`-étale
   iff `φ` is formally étale on `NilCommRing`; the open immersion `D(2) ↪ Spec(ℤ)` is
   `ℑ`-étale, whereas the affine line `𝔸¹ → Spec(ℤ)` is not `ℑ`-étale. -/
theorem main :
    -- (1) Benchmark Π₀ ⊣ H adjunction and trivial covering characterization
    ((∀ (X : SetoidObj) (S : Type),
        Function.Bijective (fun (g : pi0Obj X → S) =>
          (⟨fun x => g ((pi0Unit X).toFun x), fun h => congrArg g ((pi0Unit X).map_rel h)⟩ :
            SetoidHom X (discObj S)))) ∧
      (∀ (X Y : SetoidObj) (f : SetoidHom X Y),
        IsPullbackSquare f.toFun (pi0Unit X).toFun (pi0Unit Y).toFun (pi0Map f) ↔
          IsTrivialCovering f)) ∧
    -- (2) Reduction adjunction red ⊣ incl and de Rham adjunction ℑ ⊣ ι
    ((∀ (R : NilCommRing) (S : RedCommRing),
        Function.Bijective (fun (g : R.red.carrier →+* S.carrier) => g.comp R.redMap)) ∧
      (∀ X : AlgPresheaf, IsDeRhamLocal (deRham X)) ∧
      (∀ (X Y : AlgPresheaf), IsDeRhamLocal Y →
        Function.Bijective (fun (g : AlgNatTrans (deRham X) Y) => g.comp (deRhamUnit X)))) ∧
    -- (3) Intrinsic characterization: ℑ-étale ↔ nilpotent-lifting ↔ square-zero formally étale
    ((∀ (X Y : AlgPresheaf) (f : AlgNatTrans X Y),
        (IsDeRhamEtale f ↔ IsNilpotentFormallyEtale f) ∧
        (IsNilpotentFormallyEtale f ↔ IsSquareZeroFormallyEtale f)) ∧
      (∀ (X Y Z : AlgPresheaf) (f : AlgNatTrans X Y) (g : AlgNatTrans Y Z),
        IsDeRhamEtale f → IsDeRhamEtale g → IsDeRhamEtale (g.comp f)) ∧
      (∀ (X Y Z : AlgPresheaf) (f : AlgNatTrans X Y) (g : AlgNatTrans Y Z),
        IsDeRhamEtale g → IsDeRhamEtale (g.comp f) → IsDeRhamEtale f)) ∧
    -- (4) Affine specialization + positive (D(2)) and negative (𝔸¹) examples
    ((∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B),
        IsDeRhamEtale (specMap φ) ↔ RingHomFormallyEtaleOnNil φ) ∧
      IsDeRhamEtale invertTwoToTerminal ∧
      ¬ IsDeRhamEtale affineLineToTerminal) := by
  sorry

end OMA.S_mo_256445
