import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Prod

/-!
# K-Projective and K-Injective Dimensions for Differential Graded Algebras and Koszul Complexes (mo-280285)

Formalizes the core theory behind MathOverflow 280285
(*Is there a notion of injective, projective, flat, dimension for a differential graded algebra?
For example, does the Koszul complex `K•_R(M; f₁, ..., f_k)` have computable K-dimensions?*):
1. **DG-Algebras, DG-Modules, Shifts, and Mapping Cones**:
   Over any differential graded algebra `(A, d, ε)` (with parity involution `ε` encoding
   `(-1)^deg` and graded Leibniz rule `d (a * b) = d a * b + ε a * d b`), defines
   DG-modules `DGMod D`, DG-morphisms `DGMor D M N`, degree-`-1` chain homotopies
   `DGHomotopy D M N`, shifts `shiftDG M`, mapping cones `coneDG φ`, acyclicity
   `IsAcyclic M`, and quasi-isomorphisms `IsQuasiIso φ` (via acyclicity of `coneDG φ`).
2. **K-Projective & K-Injective Closure and Lifting/Extension**:
   - Both `IsKProjective` and `IsKInjective` are closed under shifts `shiftDG` and
     mapping cones `coneDG`.
   - **K-projective lifting**: if `P` is K-projective and `q : X → Y` is a quasi-isomorphism,
     every DG-morphism `u : P → Y` lifts up to homotopy to a DG-morphism `v : P → X`.
   - **K-injective extension**: dually, if `I` is K-injective and `q : X → Y` is a
     quasi-isomorphism, every DG-morphism `u : X → I` extends up to homotopy to `v : Y → I`.
3. **Iterated Cone Length (`HasKProjConeLen`) & Collapse to K-Projectivity**:
   Every DG-module built by `n` iterated mapping cones from K-projectives has
   `HasKProjConeLen D M n` and is itself K-projective (`IsKProjective D M`).
4. **Koszul Complex `K•_R(R; f₁, ..., f_k)`**:
   For any commutative ring `R` and any sequence `fs : List R`, the inductively defined
   Koszul complex `koszulDG R fs` (iterated mapping cone of multiplication by each `fᵢ`
   starting from `freeDG R`) has `HasKProjConeLen (ringDGA R) (koszulDG R fs) fs.length`,
   is K-projective, and for a single non-zero-divisor `f : R`, every cocycle `z` of
   `koszulDG R [f]` satisfies `z.1 = 0` (vanishing top cohomology).
-/

namespace OMA.S_mo_280285

/-- A differential graded algebra `(A, d, ε)` where `ε` is the parity involution `(-1)^deg`. -/
structure DGAlg (A : Type) [Ring A] where
  d : A → A
  ε : A → A
  d_add : ∀ a b : A, d (a + b) = d a + d b
  d_sq : ∀ a : A, d (d a) = 0
  ε_add : ∀ a b : A, ε (a + b) = ε a + ε b
  ε_one : ε 1 = 1
  ε_mul : ∀ a b : A, ε (a * b) = ε a * ε b
  ε_invol : ∀ a : A, ε (ε a) = a
  ε_d : ∀ a : A, ε (d a) = -d (ε a)
  d_mul : ∀ a b : A, d (a * b) = d a * b + ε a * d b

/-- A left differential graded module over a DG-algebra `D` on `A`. -/
structure DGMod {A : Type} [Ring A] (D : DGAlg A) where
  carrier : Type
  instAddCommGroup : AddCommGroup carrier
  smul : A → carrier → carrier
  d : carrier → carrier
  smul_add : ∀ (a : A) (x y : carrier), smul a (x + y) = smul a x + smul a y
  add_smul : ∀ (a b : A) (x : carrier), smul (a + b) x = smul a x + smul b x
  one_smul : ∀ x : carrier, smul 1 x = x
  mul_smul : ∀ (a b : A) (x : carrier), smul (a * b) x = smul a (smul b x)
  d_add : ∀ x y : carrier, d (x + y) = d x + d y
  d_sq : ∀ x : carrier, d (d x) = 0
  d_smul : ∀ (a : A) (x : carrier), d (smul a x) = smul (D.d a) x + smul (D.ε a) (d x)

instance {A : Type} [Ring A] {D : DGAlg A} (M : DGMod D) : AddCommGroup M.carrier :=
  M.instAddCommGroup

/-- A morphism of DG-modules over `D`. -/
structure DGMor {A : Type} [Ring A] (D : DGAlg A) (M N : DGMod D) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y : M.carrier, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (a : A) (x : M.carrier), toFun (M.smul a x) = N.smul a (toFun x)
  map_d : ∀ x : M.carrier, toFun (M.d x) = N.d (toFun x)

/-- A degree-`-1` chain homotopy `h : M → N` between DG-morphisms. -/
structure DGHomotopy {A : Type} [Ring A] (D : DGAlg A) (M N : DGMod D) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y : M.carrier, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (a : A) (x : M.carrier), toFun (M.smul a x) = N.smul (D.ε a) (toFun x)

/-- `f` and `g` are chain-homotopic: `f x - g x = d (h x) + h (d x)`. -/
def Homotopic {A : Type} [Ring A] {D : DGAlg A} {M N : DGMod D} (f g : DGMor D M N) : Prop :=
  ∃ h : DGHomotopy D M N, ∀ x : M.carrier, f.toFun x - g.toFun x = N.d (h.toFun x) + h.toFun (M.d x)

/-- `f` is null-homotopic: `f x = d (h x) + h (d x)`. -/
def NullHomotopic {A : Type} [Ring A] {D : DGAlg A} {M N : DGMod D} (f : DGMor D M N) : Prop :=
  ∃ h : DGHomotopy D M N, ∀ x : M.carrier, f.toFun x = N.d (h.toFun x) + h.toFun (M.d x)

/-- Composition of DG-morphisms. -/
def compDGMor {A : Type} [Ring A] {D : DGAlg A} {L M N : DGMod D}
    (g : DGMor D M N) (f : DGMor D L M) : DGMor D L N where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul a x := by rw [f.map_smul, g.map_smul]
  map_d x := by rw [f.map_d, g.map_d]

/-- Acyclicity of a DG-module: every cocycle is a coboundary. -/
def IsAcyclic {A : Type} [Ring A] {D : DGAlg A} (E : DGMod D) : Prop :=
  ∀ e : E.carrier, E.d e = 0 → ∃ y : E.carrier, E.d y = e

/-- A DG-module `P` is K-projective if every DG-morphism `P → E` to an acyclic `E` is null-homotopic. -/
def IsKProjective {A : Type} [Ring A] (D : DGAlg A) (P : DGMod D) : Prop :=
  ∀ (E : DGMod D), IsAcyclic E → ∀ f : DGMor D P E, NullHomotopic f

/-- A DG-module `I` is K-injective if every DG-morphism `E → I` from an acyclic `E` is null-homotopic. -/
def IsKInjective {A : Type} [Ring A] (D : DGAlg A) (I : DGMod D) : Prop :=
  ∀ (E : DGMod D), IsAcyclic E → ∀ f : DGMor D E I, NullHomotopic f

/-- Suspension / degree shift `M[1]` of a DG-module. -/
def shiftDG {A : Type} [Ring A] {D : DGAlg A} (M : DGMod D) : DGMod D where
  carrier := M.carrier
  instAddCommGroup := M.instAddCommGroup
  smul a x := M.smul (D.ε a) x
  d x := -M.d x
  smul_add a x y := M.smul_add (D.ε a) x y
  add_smul a b x := by rw [D.ε_add, M.add_smul]
  one_smul x := by rw [D.ε_one, M.one_smul]
  mul_smul a b x := by rw [D.ε_mul, M.mul_smul]
  d_add x y := by rw [M.d_add, neg_add]
  d_sq x := by
    have hneg : M.d (-M.d x) = -M.d (M.d x) := by
      have h0 : M.d (0 : M.carrier) = 0 := by
        have h := M.d_add (0 : M.carrier) 0
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have h := M.d_add (-M.d x) (M.d x)
      rw [neg_add_cancel, h0] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    rw [hneg, M.d_sq, neg_neg]
  d_smul a x := by
    have hneg : ∀ y : M.carrier, M.smul (-D.d (D.ε a)) y = -M.smul (D.d (D.ε a)) y := by
      intro y
      have h0 : M.smul (0 : A) y = 0 := by
        have h := M.add_smul (0 : A) 0 y
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have h := M.add_smul (-D.d (D.ε a)) (D.d (D.ε a)) y
      rw [neg_add_cancel, h0] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hsmul_neg : ∀ (b : A) (y : M.carrier), M.smul b (-y) = -M.smul b y := by
      intro b y
      have h0 : M.smul b (0 : M.carrier) = 0 := by
        have h := M.smul_add b (0 : M.carrier) 0
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have h := M.smul_add b (-y) y
      rw [neg_add_cancel, h0] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    rw [M.d_smul, D.ε_d, hneg, D.ε_invol, hsmul_neg, neg_add]

/-- Mapping cone `Cone(φ)` of a DG-morphism `φ : M → N`. -/
def coneDG {A : Type} [Ring A] {D : DGAlg A} {M N : DGMod D} (φ : DGMor D M N) : DGMod D where
  carrier := M.carrier × N.carrier
  instAddCommGroup := inferInstance
  smul a p := (M.smul (D.ε a) p.1, N.smul a p.2)
  d p := (-M.d p.1, φ.toFun p.1 + N.d p.2)
  smul_add a p q := Prod.ext (M.smul_add (D.ε a) p.1 q.1) (N.smul_add a p.2 q.2)
  add_smul a b p := Prod.ext (by rw [D.ε_add, M.add_smul]; rfl) (N.add_smul a b p.2)
  one_smul p := Prod.ext (by rw [D.ε_one, M.one_smul]) (N.one_smul p.2)
  mul_smul a b p := Prod.ext (by rw [D.ε_mul, M.mul_smul]) (N.mul_smul a b p.2)
  d_add p q := Prod.ext (by show -M.d (p.1 + q.1) = -M.d p.1 + -M.d q.1; rw [M.d_add, neg_add])
    (by
      show φ.toFun (p.1 + q.1) + N.d (p.2 + q.2) =
        (φ.toFun p.1 + N.d p.2) + (φ.toFun q.1 + N.d q.2)
      rw [φ.map_add, N.d_add, add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (φ.toFun q.1), add_comm (φ.toFun q.1) (N.d p.2), add_assoc])
  d_sq p := by
    have hMneg : M.d (-M.d p.1) = -M.d (M.d p.1) := by
      have h0 : M.d (0 : M.carrier) = 0 := by
        have h := M.d_add (0 : M.carrier) 0
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have h := M.d_add (-M.d p.1) (M.d p.1)
      rw [neg_add_cancel, h0] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hφneg : φ.toFun (-M.d p.1) = -φ.toFun (M.d p.1) := by
      have h0 : φ.toFun (0 : M.carrier) = 0 := by
        have h := φ.map_add (0 : M.carrier) 0
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have h := φ.map_add (-M.d p.1) (M.d p.1)
      rw [neg_add_cancel, h0] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    refine Prod.ext ?_ ?_
    · show -M.d (-M.d p.1) = 0
      rw [hMneg, M.d_sq, neg_neg]
    · show φ.toFun (-M.d p.1) + N.d (φ.toFun p.1 + N.d p.2) = 0
      rw [hφneg, N.d_add, N.d_sq, add_zero, φ.map_d, neg_add_cancel]
  d_smul a p := by
    refine Prod.ext ?_ ?_
    · exact (shiftDG M).d_smul a p.1
    · show φ.toFun (M.smul (D.ε a) p.1) + N.d (N.smul a p.2) =
        N.smul (D.d a) p.2 + N.smul (D.ε a) (φ.toFun p.1 + N.d p.2)
      rw [φ.map_smul, N.d_smul, N.smul_add, add_comm (N.smul (D.ε a) (φ.toFun p.1)),
        add_assoc, add_comm (N.smul (D.ε a) (N.d p.2))]

/-- A DG-morphism is a quasi-isomorphism if its mapping cone is acyclic. -/
def IsQuasiIso {A : Type} [Ring A] {D : DGAlg A} {M N : DGMod D} (φ : DGMor D M N) : Prop :=
  IsAcyclic (coneDG φ)

/-- Iterated mapping-cone K-projective length of a DG-module. -/
inductive HasKProjConeLen {A : Type} [Ring A] (D : DGAlg A) : DGMod D → Nat → Prop
  | base {P : DGMod D} : IsKProjective D P → HasKProjConeLen D P 0
  | cone {M N : DGMod D} {n : Nat} (φ : DGMor D M N) :
      HasKProjConeLen D M n → HasKProjConeLen D N n → HasKProjConeLen D (coneDG φ) (n + 1)

/-- A commutative ring `R` viewed as a DG-algebra concentrated in degree `0`. -/
def ringDGA (R : Type) [CommRing R] : DGAlg R where
  d _ := 0
  ε a := a
  d_add _ _ := (add_zero 0).symm
  d_sq _ := rfl
  ε_add _ _ := rfl
  ε_one := rfl
  ε_mul _ _ := rfl
  ε_invol _ := rfl
  ε_d _ := neg_zero.symm
  d_mul _ _ := by rw [zero_mul, mul_zero, add_zero]

/-- The free rank-1 DG-module `R` over `ringDGA R`. -/
def freeDG (R : Type) [CommRing R] : DGMod (ringDGA R) where
  carrier := R
  instAddCommGroup := inferInstance
  smul a x := a * x
  d _ := 0
  smul_add := mul_add
  add_smul := add_mul
  one_smul := one_mul
  mul_smul := mul_assoc
  d_add _ _ := (add_zero 0).symm
  d_sq _ := rfl
  d_smul a x := by dsimp [ringDGA]; rw [zero_mul, mul_zero, add_zero]

/-- Multiplication by `f : R` as a DG-endomorphism of any DG-module over `ringDGA R`. -/
def smulEndo {R : Type} [CommRing R] (f : R) (M : DGMod (ringDGA R)) :
    DGMor (ringDGA R) M M where
  toFun x := M.smul f x
  map_add x y := M.smul_add f x y
  map_smul a x := by
    show M.smul f (M.smul a x) = M.smul a (M.smul f x)
    rw [← M.mul_smul, ← M.mul_smul, mul_comm]
  map_d x := by
    have h0 : M.smul (0 : R) x = 0 := by
      have h := M.add_smul (0 : R) 0 x
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have hd := M.d_smul f x
    show M.smul f (M.d x) = M.d (M.smul f x)
    rw [hd]
    show M.smul f (M.d x) = M.smul (0 : R) x + M.smul f (M.d x)
    rw [h0, zero_add]

/-- The Koszul complex `K•_R(R; f₁, ..., f_k)` constructed inductively as iterated mapping cones. -/
def koszulDG (R : Type) [CommRing R] : List R → DGMod (ringDGA R)
  | [] => freeDG R
  | f :: fs => coneDG (smulEndo f (koszulDG R fs))

/-- K-projective/K-injective closure, lifting/extension, cone-length collapse, and Koszul complex K-dimensions. -/
theorem main :
    (∀ {A : Type} [Ring A] (D : DGAlg A) (P Q : DGMod D) (φ : DGMor D P Q),
      IsKProjective D P → IsKProjective D Q →
        IsKProjective D (shiftDG P) ∧ IsKProjective D (coneDG φ)) ∧
    (∀ {A : Type} [Ring A] (D : DGAlg A) (I J : DGMod D) (φ : DGMor D I J),
      IsKInjective D I → IsKInjective D J →
        IsKInjective D (shiftDG I) ∧ IsKInjective D (coneDG φ)) ∧
    (∀ {A : Type} [Ring A] (D : DGAlg A) (P X Y : DGMod D) (q : DGMor D X Y) (u : DGMor D P Y),
      IsKProjective D P → IsQuasiIso q →
        ∃ v : DGMor D P X, Homotopic u (compDGMor q v)) ∧
    (∀ {A : Type} [Ring A] (D : DGAlg A) (I X Y : DGMod D) (q : DGMor D X Y) (u : DGMor D X I),
      IsKInjective D I → IsQuasiIso q →
        ∃ v : DGMor D Y I, Homotopic u (compDGMor v q)) ∧
    (∀ {A : Type} [Ring A] (D : DGAlg A) (M : DGMod D) (n : Nat),
      HasKProjConeLen D M n → IsKProjective D M) ∧
    (∀ (R : Type) [CommRing R] (fs : List R),
      HasKProjConeLen (ringDGA R) (koszulDG R fs) fs.length ∧
      IsKProjective (ringDGA R) (koszulDG R fs)) ∧
    (∀ (R : Type) [CommRing R] (f : R),
      (∀ x : R, f * x = 0 → x = 0) →
      ∀ z : (koszulDG R [f]).carrier, (koszulDG R [f]).d z = 0 → z.1 = 0) := by
  sorry

end OMA.S_mo_280285
