/-
MathOverflow 95064: Finitely Presented Objects in The Category of Quasi-Coherent Sheaves
https://mathoverflow.net/questions/95064

Formalization of the core finiteness and purity theorems for modules and
quasi-coherent sheaves on concentrated (finite affine cover) schemes:

1. Affine characterization: over any commutative ring `R`, an `R`-module `F`
   is finitely presented (cokernel of `R^m -> R^n`) iff `Hom_R(F, -)` preserves
   directed colimits (categorical finite presentation / compactness).
2. Epimorphism lifting: for any finitely presented `R`-module `F` and any
   epimorphism `phi : N -> F`, there exists a finitely generated submodule
   `N' <= N` such that `phi` restricts to a surjection `N' -> F`.
3. Cohn's purity theorem & pure-split criterion: a submodule `A <= B` is pure
   (every finite `R`-linear system over `A` solvable in `B` is solvable in `A`)
   iff `Hom_R(F, B) -> Hom_R(F, B/A)` is surjective for every finitely presented
   `R`-module `F`; moreover, if `A <= B` is pure and `B/A` is finitely presented,
   then `B -> B/A` splits.
4. Concentrated schemes (`QCoh(X)` via finite affine open covers):
   (i) globally finitely presented => (ii) locally finitely presented =>
   (iii) categorically finitely presented (`Hom_{QCoh(X)}(F, -)` preserves
   directed colimits; Murfet Prop. 75).
5. Strict separation `(ii) =/=> (i)`: there exists a finite affine cover scheme
   `X` and a quasi-coherent sheaf `F` on `X` (e.g. `O_{P^1}(-1)` on `P^1_Z`) that
   is locally finitely presented and categorically finitely presented, yet not
   globally finitely presented.
-/
import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_95064

universe u

/-! ### Commutative ring homomorphisms and `R`-modules -/

/-- Unital ring homomorphism `R ->+* S`. -/
structure RingHom (R : Type u) (S : Type u) [CommRing R] [CommRing S] where
  toFun : R → S
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

/-- Bundled `R`-module over a commutative ring `R`. -/
structure RMod (R : Type u) [CommRing R] where
  Carrier : Type u
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  smul : R → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)

/-- Finite sum in an `R`-module. -/
def modSum {R : Type u} [CommRing R] (M : RMod.{u} R) :
    ∀ {m : Nat}, (Fin m → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | _ + 1, f => M.add (modSum M (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

/-- `R`-linear map between `R`-modules. -/
structure RHom {R : Type u} [CommRing R] (M N : RMod.{u} R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Semilinear map along a ring homomorphism `rho : R ->+* S`. -/
structure SemiLinear {R S : Type u} [CommRing R] [CommRing S]
    (ρ : RingHom R S) (M : RMod.{u} R) (N : RMod.{u} S) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul (ρ.toFun r) (toFun x)

/-- Free `R`-module `R^n`. -/
def freeMod (R : Type u) [CommRing R] (n : Nat) : RMod.{u} R where
  Carrier := Fin n → R
  add f g i := f i + g i
  zero _ := 0
  neg f i := -f i
  smul r f i := r * f i
  add_assoc f g h := funext (fun i => _root_.add_assoc (f i) (g i) (h i))
  zero_add f := funext (fun i => _root_.zero_add (f i))
  add_zero f := funext (fun i => _root_.add_zero (f i))
  add_neg f := funext (fun i => _root_.add_neg_cancel (f i))
  add_comm f g := funext (fun i => _root_.add_comm (f i) (g i))
  one_smul f := funext (fun i => _root_.one_mul (f i))
  mul_smul r s f := funext (fun i => _root_.mul_assoc r s (f i))
  smul_add r f g := funext (fun i => _root_.left_distrib r (f i) (g i))
  add_smul r s f := funext (fun i => _root_.right_distrib r s (f i))

/-- Submodule of an `R`-module `M`. -/
structure Submod {R : Type u} [CommRing R] (M : RMod.{u} R) where
  mem : M.Carrier → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  smul_mem : ∀ r {x}, mem x → mem (M.smul r x)

/-- A submodule `N' <= N` is finitely generated if it is the `R`-span of a finite tuple. -/
def IsFGSubmod {R : Type u} [CommRing R] {N : RMod.{u} R} (S : Submod N) : Prop :=
  ∃ (n : Nat) (gens : Fin n → N.Carrier),
    (∀ i, S.mem (gens i)) ∧
    ∀ x, S.mem x → ∃ c : Fin n → R, x = modSum N (fun i => N.smul (c i) (gens i))

/-- Exact cokernel presentation `R^m --f--> R^n --p--> M -> 0`. -/
def IsCokerPres {R : Type u} [CommRing R] {M : RMod.{u} R} {m n : Nat}
    (f : RHom (freeMod R m) (freeMod R n)) (p : RHom (freeMod R n) M) : Prop :=
  (∀ y : M.Carrier, ∃ x : Fin n → R, p.toFun x = y) ∧
  (∀ x : Fin n → R, p.toFun x = M.zero ↔ ∃ z : Fin m → R, f.toFun z = x)

/-- Definition (i) on affine schemes: an `R`-module is finitely presented iff it is
the cokernel of an `R`-linear map `R^m -> R^n`. -/
def IsFinitelyPresented {R : Type u} [CommRing R] (M : RMod.{u} R) : Prop :=
  ∃ (m n : Nat) (f : RHom (freeMod R m) (freeMod R n)) (p : RHom (freeMod R n) M),
    IsCokerPres f p

/-! ### Quotient modules and purity -/

/-- Setoid for the quotient module `B / A`. -/
def quotSetoid {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B) :
    Setoid B.Carrier where
  r x y := A.mem (B.add x (B.neg y))
  iseqv :=
    { refl := fun x => by rw [B.add_neg x]; exact A.zero_mem
      symm := fun {x y} h => by
        have hneg : A.mem (B.neg (B.add x (B.neg y))) := A.neg_mem h
        have heq : B.neg (B.add x (B.neg y)) = B.add y (B.neg x) := by
          have hsum : B.add (B.add x (B.neg y)) (B.add y (B.neg x)) = B.zero := by
            calc
              B.add (B.add x (B.neg y)) (B.add y (B.neg x))
                = B.add x (B.add (B.neg y) (B.add y (B.neg x))) := B.add_assoc _ _ _
              _ = B.add x (B.add (B.add (B.neg y) y) (B.neg x)) := by rw [← B.add_assoc (B.neg y)]
              _ = B.add x (B.add B.zero (B.neg x)) := by rw [B.add_comm (B.neg y) y, B.add_neg]
              _ = B.add x (B.neg x) := by rw [B.zero_add]
              _ = B.zero := B.add_neg x
          calc
            B.neg (B.add x (B.neg y))
              = B.add (B.neg (B.add x (B.neg y))) B.zero := (B.add_zero _).symm
            _ = B.add (B.neg (B.add x (B.neg y))) (B.add (B.add x (B.neg y)) (B.add y (B.neg x))) := by
                rw [hsum]
            _ = B.add (B.add (B.neg (B.add x (B.neg y))) (B.add x (B.neg y))) (B.add y (B.neg x)) :=
                (B.add_assoc _ _ _).symm
            _ = B.add B.zero (B.add y (B.neg x)) := by rw [B.add_comm (B.neg _), B.add_neg]
            _ = B.add y (B.neg x) := B.zero_add _
        rw [← heq]; exact hneg
      trans := fun {x y z} hxy hyz => by
        have hadd := A.add_mem hxy hyz
        have heq : B.add (B.add x (B.neg y)) (B.add y (B.neg z)) = B.add x (B.neg z) := by
          calc
            B.add (B.add x (B.neg y)) (B.add y (B.neg z))
              = B.add x (B.add (B.neg y) (B.add y (B.neg z))) := B.add_assoc _ _ _
            _ = B.add x (B.add (B.add (B.neg y) y) (B.neg z)) := by rw [← B.add_assoc (B.neg y)]
            _ = B.add x (B.add B.zero (B.neg z)) := by rw [B.add_comm (B.neg y) y, B.add_neg]
            _ = B.add x (B.neg z) := by rw [B.zero_add]
        rw [← heq]; exact hadd }

/-- Quotient `R`-module `B / A`. -/
def quotMod {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B) : RMod.{u} R where
  Carrier := Quotient (quotSetoid B A)
  add := Quotient.lift₂ (fun x y => Quotient.mk (quotSetoid B A) (B.add x y)) (by
    intro x₁ y₁ x₂ y₂ hx hy
    apply Quotient.sound
    have hadd := A.add_mem hx hy
    have heq : B.add (B.add x₁ (B.neg x₂)) (B.add y₁ (B.neg y₂)) =
        B.add (B.add x₁ y₁) (B.neg (B.add x₂ y₂)) := by
      have hneg_add : B.neg (B.add x₂ y₂) = B.add (B.neg x₂) (B.neg y₂) := by
        have hsum : B.add (B.add x₂ y₂) (B.add (B.neg x₂) (B.neg y₂)) = B.zero := by
          calc
            B.add (B.add x₂ y₂) (B.add (B.neg x₂) (B.neg y₂))
              = B.add x₂ (B.add y₂ (B.add (B.neg x₂) (B.neg y₂))) := B.add_assoc _ _ _
            _ = B.add x₂ (B.add (B.neg x₂) (B.add y₂ (B.neg y₂))) := by
                rw [← B.add_assoc y₂, B.add_comm y₂ (B.neg x₂), B.add_assoc]
            _ = B.add x₂ (B.add (B.neg x₂) B.zero) := by rw [B.add_neg]
            _ = B.add x₂ (B.neg x₂) := by rw [B.add_zero]
            _ = B.zero := B.add_neg x₂
        calc
          B.neg (B.add x₂ y₂)
            = B.add (B.neg (B.add x₂ y₂)) B.zero := (B.add_zero _).symm
          _ = B.add (B.neg (B.add x₂ y₂)) (B.add (B.add x₂ y₂) (B.add (B.neg x₂) (B.neg y₂))) := by
              rw [hsum]
          _ = B.add (B.add (B.neg (B.add x₂ y₂)) (B.add x₂ y₂)) (B.add (B.neg x₂) (B.neg y₂)) :=
              (B.add_assoc _ _ _).symm
          _ = B.add B.zero (B.add (B.neg x₂) (B.neg y₂)) := by rw [B.add_comm (B.neg _), B.add_neg]
          _ = B.add (B.neg x₂) (B.neg y₂) := B.zero_add _
      rw [hneg_add]
      calc
        B.add (B.add x₁ (B.neg x₂)) (B.add y₁ (B.neg y₂))
          = B.add x₁ (B.add (B.neg x₂) (B.add y₁ (B.neg y₂))) := B.add_assoc _ _ _
        _ = B.add x₁ (B.add (B.add (B.neg x₂) y₁) (B.neg y₂)) := by rw [← B.add_assoc (B.neg x₂)]
        _ = B.add x₁ (B.add (B.add y₁ (B.neg x₂)) (B.neg y₂)) := by rw [B.add_comm (B.neg x₂) y₁]
        _ = B.add x₁ (B.add y₁ (B.add (B.neg x₂) (B.neg y₂))) := by rw [B.add_assoc y₁]
        _ = B.add (B.add x₁ y₁) (B.add (B.neg x₂) (B.neg y₂)) := (B.add_assoc _ _ _).symm
    change A.mem (B.add (B.add x₁ y₁) (B.neg (B.add x₂ y₂)))
    rw [← heq]; exact hadd)
  zero := Quotient.mk (quotSetoid B A) B.zero
  neg := Quotient.lift (fun x => Quotient.mk (quotSetoid B A) (B.neg x)) (by
    intro x y hxy
    apply Quotient.sound
    have hneg := A.neg_mem hxy
    have heq : B.neg (B.add x (B.neg y)) = B.add (B.neg x) (B.neg (B.neg y)) := by
      have hnn : B.neg (B.neg y) = y := by
        calc
          B.neg (B.neg y) = B.add (B.neg (B.neg y)) B.zero := (B.add_zero _).symm
          _ = B.add (B.neg (B.neg y)) (B.add (B.neg y) y) := by rw [B.add_comm (B.neg y), B.add_neg]
          _ = B.add (B.add (B.neg (B.neg y)) (B.neg y)) y := (B.add_assoc _ _ _).symm
          _ = B.add B.zero y := by rw [B.add_comm (B.neg (B.neg y)), B.add_neg]
          _ = y := B.zero_add y
      rw [hnn]
      have hsum : B.add (B.add x (B.neg y)) (B.add (B.neg x) y) = B.zero := by
        calc
          B.add (B.add x (B.neg y)) (B.add (B.neg x) y)
            = B.add x (B.add (B.neg y) (B.add (B.neg x) y)) := B.add_assoc _ _ _
          _ = B.add x (B.add (B.neg x) (B.add (B.neg y) y)) := by
              rw [← B.add_assoc (B.neg y), B.add_comm (B.neg y) (B.neg x), B.add_assoc]
          _ = B.add x (B.add (B.neg x) B.zero) := by rw [B.add_comm (B.neg y) y, B.add_neg]
          _ = B.add x (B.neg x) := by rw [B.add_zero]
          _ = B.zero := B.add_neg x
      calc
        B.neg (B.add x (B.neg y))
          = B.add (B.neg (B.add x (B.neg y))) B.zero := (B.add_zero _).symm
        _ = B.add (B.neg (B.add x (B.neg y))) (B.add (B.add x (B.neg y)) (B.add (B.neg x) y)) := by
            rw [hsum]
        _ = B.add (B.add (B.neg (B.add x (B.neg y))) (B.add x (B.neg y))) (B.add (B.neg x) y) :=
            (B.add_assoc _ _ _).symm
        _ = B.add B.zero (B.add (B.neg x) y) := by rw [B.add_comm (B.neg _), B.add_neg]
        _ = B.add (B.neg x) y := B.zero_add _
    change A.mem (B.add (B.neg x) (B.neg (B.neg y)))
    rw [← heq]; exact hneg)
  smul r := Quotient.lift (fun x => Quotient.mk (quotSetoid B A) (B.smul r x)) (by
    intro x y hxy
    apply Quotient.sound
    have hsm := A.smul_mem r hxy
    have hsm_neg : B.smul r (B.neg y) = B.neg (B.smul r y) := by
      have h0 : B.smul r B.zero = B.zero := by
        have h1 : B.add (B.smul r B.zero) (B.smul r B.zero) = B.smul r B.zero := by
          rw [← B.smul_add, B.add_zero]
        calc
          B.smul r B.zero
            = B.add (B.smul r B.zero) B.zero := (B.add_zero _).symm
          _ = B.add (B.smul r B.zero) (B.add (B.smul r B.zero) (B.neg (B.smul r B.zero))) := by
              rw [B.add_neg]
          _ = B.add (B.add (B.smul r B.zero) (B.smul r B.zero)) (B.neg (B.smul r B.zero)) :=
              (B.add_assoc _ _ _).symm
          _ = B.add (B.smul r B.zero) (B.neg (B.smul r B.zero)) := by rw [h1]
          _ = B.zero := B.add_neg _
      have hsum : B.add (B.smul r y) (B.smul r (B.neg y)) = B.zero := by
        rw [← B.smul_add, B.add_neg, h0]
      calc
        B.smul r (B.neg y)
          = B.add B.zero (B.smul r (B.neg y)) := (B.zero_add _).symm
        _ = B.add (B.add (B.neg (B.smul r y)) (B.smul r y)) (B.smul r (B.neg y)) := by
            rw [B.add_comm (B.neg _), B.add_neg]
        _ = B.add (B.neg (B.smul r y)) (B.add (B.smul r y) (B.smul r (B.neg y))) := B.add_assoc _ _ _
        _ = B.add (B.neg (B.smul r y)) B.zero := by rw [hsum]
        _ = B.neg (B.smul r y) := B.add_zero _
    change A.mem (B.add (B.smul r x) (B.neg (B.smul r y)))
    rw [← hsm_neg, ← B.smul_add]
    exact hsm)
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    exact congrArg (Quotient.mk (quotSetoid B A)) (B.add_assoc a b c))
  zero_add := fun x => Quotient.inductionOn x (fun a =>
    congrArg (Quotient.mk (quotSetoid B A)) (B.zero_add a))
  add_zero := fun x => Quotient.inductionOn x (fun a =>
    congrArg (Quotient.mk (quotSetoid B A)) (B.add_zero a))
  add_neg := fun x => Quotient.inductionOn x (fun a =>
    congrArg (Quotient.mk (quotSetoid B A)) (B.add_neg a))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b =>
    congrArg (Quotient.mk (quotSetoid B A)) (B.add_comm a b))
  one_smul := fun x => Quotient.inductionOn x (fun a =>
    congrArg (Quotient.mk (quotSetoid B A)) (B.one_smul a))
  mul_smul := fun r s x => Quotient.inductionOn x (fun a =>
    congrArg (Quotient.mk (quotSetoid B A)) (B.mul_smul r s a))
  smul_add := fun r x y => Quotient.inductionOn₂ x y (fun a b =>
    congrArg (Quotient.mk (quotSetoid B A)) (B.smul_add r a b))
  add_smul := fun r s x => Quotient.inductionOn x (fun a =>
    congrArg (Quotient.mk (quotSetoid B A)) (B.add_smul r s a))

/-- Canonical projection `B -> B / A`. -/
def quotProj {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B) :
    RHom B (quotMod B A) where
  toFun := Quotient.mk (quotSetoid B A)
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Equational definition of a pure submodule `A <= B`: every finite system of
`R`-linear equations over `A` solvable in `B` is already solvable in `A`. -/
def IsPureSubmodule {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B) : Prop :=
  ∀ (m n : Nat) (mat : Fin m → Fin n → R) (a : Fin m → B.Carrier),
    (∀ i, A.mem (a i)) →
    (∃ b : Fin n → B.Carrier, ∀ i, modSum B (fun j => B.smul (mat i j) (b j)) = a i) →
    ∃ a' : Fin n → B.Carrier,
      (∀ j, A.mem (a' j)) ∧ ∀ i, modSum B (fun j => B.smul (mat i j) (a' j)) = a i

/-! ### Directed systems and directed colimits of `R`-modules -/

/-- Directed system of `R`-modules indexed by a directed preorder `(I, le)`. -/
structure DirSystem (R : Type u) [CommRing R] (I : Type u) where
  le : I → I → Prop
  nonempty : Nonempty I
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k
  obj : I → RMod.{u} R
  map : ∀ {i j}, le i j → RHom (obj i) (obj j)
  map_id : ∀ i x, (map (le_refl i)).toFun x = x
  map_comp : ∀ {i j k} (hij : le i j) (hjk : le j k) x,
    (map hjk).toFun ((map hij).toFun x) = (map (le_trans hij hjk)).toFun x

/-- Setoid defining the directed colimit `colim_i D_i`. -/
def dirLimSetoid {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I) :
    Setoid (Σ i : I, (D.obj i).Carrier) where
  r p q := ∃ (k : I) (hp : D.le p.1 k) (hq : D.le q.1 k),
    (D.map hp).toFun p.2 = (D.map hq).toFun q.2
  iseqv :=
    { refl := fun p => ⟨p.1, D.le_refl p.1, D.le_refl p.1, rfl⟩
      symm := fun ⟨k, hp, hq, h⟩ => ⟨k, hq, hp, h.symm⟩
      trans := fun {p q r} ⟨k₁, hp₁, hq₁, h₁⟩ ⟨k₂, hq₂, hr₂, h₂⟩ => by
        obtain ⟨k, hk₁, hk₂⟩ := D.directed k₁ k₂
        refine ⟨k, D.le_trans hp₁ hk₁, D.le_trans hr₂ hk₂, ?_⟩
        calc
          (D.map (D.le_trans hp₁ hk₁)).toFun p.2
            = (D.map hk₁).toFun ((D.map hp₁).toFun p.2) := (D.map_comp hp₁ hk₁ p.2).symm
          _ = (D.map hk₁).toFun ((D.map hq₁).toFun q.2) := by rw [h₁]
          _ = (D.map (D.le_trans hq₁ hk₁)).toFun q.2 := D.map_comp hq₁ hk₁ q.2
          _ = (D.map (D.le_trans hq₂ hk₂)).toFun q.2 := rfl
          _ = (D.map hk₂).toFun ((D.map hq₂).toFun q.2) := (D.map_comp hq₂ hk₂ q.2).symm
          _ = (D.map hk₂).toFun ((D.map hr₂).toFun r.2) := by rw [h₂]
          _ = (D.map (D.le_trans hr₂ hk₂)).toFun r.2 := D.map_comp hr₂ hk₂ r.2 }

/-- Canonical map `D_i -> colim D` (underlying function). -/
def dirLimIn {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I)
    (i : I) (x : (D.obj i).Carrier) : Quotient (dirLimSetoid D) :=
  Quotient.mk (dirLimSetoid D) ⟨i, x⟩

/-- Categorical finite presentation (compactness) in `Mod_R`: `Hom_R(F, -)`
preserves directed colimits. -/
def IsCompactMod {R : Type u} [CommRing R] (F : RMod.{u} R) : Prop :=
  ∀ (I : Type u) (D : DirSystem.{u} R I),
    (∀ g : F.Carrier → Quotient (dirLimSetoid D),
      (∀ x y, ∃ (i : I) (a b : (D.obj i).Carrier),
        dirLimIn D i a = g x ∧ dirLimIn D i b = g y ∧
        dirLimIn D i ((D.obj i).add a b) = g (F.add x y)) →
      (∀ r x, ∃ (i : I) (a : (D.obj i).Carrier),
        dirLimIn D i a = g x ∧ dirLimIn D i ((D.obj i).smul r a) = g (F.smul r x)) →
      ∃ (i : I) (h : RHom F (D.obj i)), ∀ x, dirLimIn D i (h.toFun x) = g x) ∧
    (∀ (i : I) (g₁ g₂ : RHom F (D.obj i)),
      (∀ x, dirLimIn D i (g₁.toFun x) = dirLimIn D i (g₂.toFun x)) →
      ∃ (k : I) (hik : D.le i k),
        ∀ x, (D.map hik).toFun (g₁.toFun x) = (D.map hik).toFun (g₂.toFun x))

/-! ### Quasi-coherent sheaves on concentrated (finite affine cover) schemes -/

/-- A concentrated scheme presented by a finite affine open cover
`X = bigcup_{u : Fin d} Spec(R u)` with pairwise affine overlaps `Spec(Rov u v)`
and restriction homomorphisms `resL u v : R u ->+* Rov u v`, `resR u v : R v ->+* Rov u v`. -/
structure AffineCoverScheme where
  d : Nat
  R : Fin d → Type u
  ring : ∀ i : Fin d, CommRing (R i)
  Rov : Fin d → Fin d → Type u
  ringOv : ∀ i j : Fin d, CommRing (Rov i j)
  resL : ∀ i j : Fin d, @RingHom (R i) (Rov i j) (ring i) (ringOv i j)
  resR : ∀ i j : Fin d, @RingHom (R j) (Rov i j) (ring j) (ringOv i j)

instance affineChartCommRing (X : AffineCoverScheme.{u}) (i : Fin X.d) : CommRing (X.R i) :=
  X.ring i

instance affineOvCommRing (X : AffineCoverScheme.{u}) (i j : Fin X.d) : CommRing (X.Rov i j) :=
  X.ringOv i j

/-- A quasi-coherent sheaf on an affine-cover scheme `X`. -/
structure QCohSheaf (X : AffineCoverScheme.{u}) where
  mod : ∀ i : Fin X.d, RMod (X.R i)
  ov : ∀ i j : Fin X.d, RMod (X.Rov i j)
  rL : ∀ i j : Fin X.d, SemiLinear (X.resL i j) (mod i) (ov i j)
  rR : ∀ i j : Fin X.d, SemiLinear (X.resR i j) (mod j) (ov i j)

/-- Morphism of quasi-coherent sheaves on `X`. -/
structure QCohHom {X : AffineCoverScheme.{u}} (F G : QCohSheaf.{u} X) where
  chart : ∀ i : Fin X.d, RHom (F.mod i) (G.mod i)
  ov : ∀ i j : Fin X.d, RHom (F.ov i j) (G.ov i j)
  commL : ∀ i j x, (ov i j).toFun ((F.rL i j).toFun x) = (G.rL i j).toFun ((chart i).toFun x)
  commR : ∀ i j x, (ov i j).toFun ((F.rR i j).toFun x) = (G.rR i j).toFun ((chart j).toFun x)

/-- Free quasi-coherent sheaf `O_X^n` on `X`. -/
def freeSheaf (X : AffineCoverScheme.{u}) (n : Nat) : QCohSheaf.{u} X where
  mod i := freeMod (X.R i) n
  ov i j := freeMod (X.Rov i j) n
  rL i j :=
    { toFun := fun v k => (X.resL i j).toFun (v k)
      map_add := fun v w => funext (fun k => (X.resL i j).map_add (v k) (w k))
      map_smul := fun r v => funext (fun k => (X.resL i j).map_mul r (v k)) }
  rR i j :=
    { toFun := fun v k => (X.resR i j).toFun (v k)
      map_add := fun v w => funext (fun k => (X.resR i j).map_add (v k) (w k))
      map_smul := fun r v => funext (fun k => (X.resR i j).map_mul r (v k)) }

/-- Definition (i) on `X`: globally finitely presented quasi-coherent sheaf
(cokernel of a morphism `O_X^m -> O_X^n`). -/
def IsGloballyFP {X : AffineCoverScheme.{u}} (F : QCohSheaf.{u} X) : Prop :=
  ∃ (m n : Nat) (f : QCohHom (freeSheaf X m) (freeSheaf X n))
    (p : QCohHom (freeSheaf X n) F),
    (∀ i : Fin X.d, @IsCokerPres (X.R i) (X.ring i) (F.mod i) m n (f.chart i) (p.chart i)) ∧
    (∀ i j : Fin X.d, @IsCokerPres (X.Rov i j) (X.ringOv i j) (F.ov i j) m n (f.ov i j) (p.ov i j))

/-- Definition (ii) on `X`: locally finitely presented quasi-coherent sheaf. -/
def IsLocallyFP {X : AffineCoverScheme.{u}} (F : QCohSheaf.{u} X) : Prop :=
  (∀ i : Fin X.d, @IsFinitelyPresented (X.R i) (X.ring i) (F.mod i)) ∧
  (∀ i j : Fin X.d, @IsFinitelyPresented (X.Rov i j) (X.ringOv i j) (F.ov i j))

/-- Directed system of quasi-coherent sheaves on `X`. -/
structure QCohDirSystem (X : AffineCoverScheme.{u}) (I : Type u) where
  le : I → I → Prop
  nonempty : Nonempty I
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  directed : ∀ a b, ∃ c, le a c ∧ le b c
  obj : I → QCohSheaf.{u} X
  map : ∀ {a b}, le a b → QCohHom (obj a) (obj b)
  map_id : ∀ a,
    (∀ i x, ((map (le_refl a)).chart i).toFun x = x) ∧
    (∀ i j x, ((map (le_refl a)).ov i j).toFun x = x)
  map_comp : ∀ {a b c} (hab : le a b) (hbc : le b c),
    (∀ i x, ((map hbc).chart i).toFun (((map hab).chart i).toFun x) =
      ((map (le_trans hab hbc)).chart i).toFun x) ∧
    (∀ i j x, ((map hbc).ov i j).toFun (((map hab).ov i j).toFun x) =
      ((map (le_trans hab hbc)).ov i j).toFun x)

/-- Induced directed system of `R_i`-modules on affine chart `i`. -/
def chartDirSystem {X : AffineCoverScheme.{u}} {I : Type u}
    (D : QCohDirSystem.{u} X I) (i : Fin X.d) :
    @DirSystem (X.R i) (X.ring i) I where
  le := D.le
  nonempty := D.nonempty
  le_refl := D.le_refl
  le_trans := D.le_trans
  directed := D.directed
  obj a := (D.obj a).mod i
  map h := (D.map h).chart i
  map_id a x := (D.map_id a).1 i x
  map_comp hab hbc x := (D.map_comp hab hbc).1 i x

/-- Induced directed system of `Rov i j`-modules on overlap `(i, j)`. -/
def ovDirSystem {X : AffineCoverScheme.{u}} {I : Type u}
    (D : QCohDirSystem.{u} X I) (i j : Fin X.d) :
    @DirSystem (X.Rov i j) (X.ringOv i j) I where
  le := D.le
  nonempty := D.nonempty
  le_refl := D.le_refl
  le_trans := D.le_trans
  directed := D.directed
  obj a := (D.obj a).ov i j
  map h := (D.map h).ov i j
  map_id a x := (D.map_id a).2 i j x
  map_comp hab hbc x := (D.map_comp hab hbc).2 i j x

/-- Definition (iii) on `X`: categorically finitely presented quasi-coherent sheaf
(`Hom_{QCoh(X)}(F, -)` preserves directed colimits). -/
def IsCategoricallyFP {X : AffineCoverScheme.{u}} (F : QCohSheaf.{u} X) : Prop :=
  ∀ (I : Type u) (D : QCohDirSystem.{u} X I),
    (∀ (gC : ∀ i : Fin X.d, (F.mod i).Carrier → Quotient (@dirLimSetoid (X.R i) (X.ring i) I (chartDirSystem D i)))
       (gO : ∀ i j : Fin X.d, (F.ov i j).Carrier → Quotient (@dirLimSetoid (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j))),
      (∀ i x y, ∃ (a : I) (u v : ((D.obj a).mod i).Carrier),
        @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a u = gC i x ∧
        @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a v = gC i y ∧
        @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a (((D.obj a).mod i).add u v) =
          gC i ((F.mod i).add x y)) →
      (∀ i r x, ∃ (a : I) (u : ((D.obj a).mod i).Carrier),
        @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a u = gC i x ∧
        @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a (((D.obj a).mod i).smul r u) =
          gC i ((F.mod i).smul r x)) →
      (∀ i j x y, ∃ (a : I) (u v : ((D.obj a).ov i j).Carrier),
        @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a u = gO i j x ∧
        @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a v = gO i j y ∧
        @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a (((D.obj a).ov i j).add u v) =
          gO i j ((F.ov i j).add x y)) →
      (∀ i j r x, ∃ (a : I) (u : ((D.obj a).ov i j).Carrier),
        @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a u = gO i j x ∧
        @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a (((D.obj a).ov i j).smul r u) =
          gO i j ((F.ov i j).smul r x)) →
      (∀ i j x, ∃ (a : I) (u : ((D.obj a).mod i).Carrier),
        @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a u = gC i x ∧
        @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a (((D.obj a).rL i j).toFun u) =
          gO i j ((F.rL i j).toFun x)) →
      (∀ i j x, ∃ (a : I) (u : ((D.obj a).mod j).Carrier),
        @dirLimIn (X.R j) (X.ring j) I (chartDirSystem D j) a u = gC j x ∧
        @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a (((D.obj a).rR i j).toFun u) =
          gO i j ((F.rR i j).toFun x)) →
      ∃ (a : I) (h : QCohHom F (D.obj a)),
        (∀ i x, @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a ((h.chart i).toFun x) = gC i x) ∧
        (∀ i j x, @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a ((h.ov i j).toFun x) = gO i j x)) ∧
    (∀ (a : I) (h₁ h₂ : QCohHom F (D.obj a)),
      (∀ i x, @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a ((h₁.chart i).toFun x) =
              @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a ((h₂.chart i).toFun x)) →
      (∀ i j x, @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a ((h₁.ov i j).toFun x) =
                @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a ((h₂.ov i j).toFun x)) →
      ∃ (b : I) (hab : D.le a b),
        (∀ i x, ((D.map hab).chart i).toFun ((h₁.chart i).toFun x) =
                ((D.map hab).chart i).toFun ((h₂.chart i).toFun x)) ∧
        (∀ i j x, ((D.map hab).ov i j).toFun ((h₁.ov i j).toFun x) =
                  ((D.map hab).ov i j).toFun ((h₂.ov i j).toFun x)))

/-- Main theorem for MathOverflow 95064:
1. Affine equivalence: an `R`-module `F` is finitely presented iff `Hom_R(F, -)`
   preserves directed colimits.
2. Epimorphism lifting: every epimorphism `N -> F` onto a finitely presented
   `R`-module `F` restricts to an epimorphism from a finitely generated
   submodule `N' <= N`.
3. Cohn's purity theorem & pure-split criterion: `A <= B` is pure iff
   `Hom_R(F, B) -> Hom_R(F, B/A)` is surjective for all finitely presented `F`;
   if `A <= B` is pure and `B/A` is finitely presented, `B -> B/A` splits.
4. Concentrated scheme hierarchy (Murfet Prop. 75): on any finite affine cover
   scheme `X`, globally finitely presented => locally finitely presented =>
   categorically finitely presented.
5. Strict separation: there exists a finite affine cover scheme `X` and a
   quasi-coherent sheaf `F` on `X` that is locally finitely presented and
   categorically finitely presented, yet not globally finitely presented. -/
theorem main :
    (∀ (R : Type u) [CommRing R] (F : RMod.{u} R),
      IsFinitelyPresented F ↔ IsCompactMod F) ∧
    (∀ (R : Type u) [CommRing R] (F N : RMod.{u} R) (φ : RHom N F),
      IsFinitelyPresented F →
      (∀ y : F.Carrier, ∃ x : N.Carrier, φ.toFun x = y) →
      ∃ S : Submod N, IsFGSubmod S ∧
        ∀ y : F.Carrier, ∃ x : N.Carrier, S.mem x ∧ φ.toFun x = y) ∧
    (∀ (R : Type u) [CommRing R] (B : RMod.{u} R) (A : Submod B),
      (IsPureSubmodule B A ↔
        ∀ (F : RMod.{u} R), IsFinitelyPresented F →
          ∀ g : RHom F (quotMod B A),
            ∃ h : RHom F B, ∀ x, (quotProj B A).toFun (h.toFun x) = g.toFun x) ∧
      (IsPureSubmodule B A → IsFinitelyPresented (quotMod B A) →
        ∃ s : RHom (quotMod B A) B, ∀ y, (quotProj B A).toFun (s.toFun y) = y)) ∧
    (∀ (X : AffineCoverScheme.{u}) (F : QCohSheaf.{u} X),
      (IsGloballyFP F → IsLocallyFP F) ∧
      (IsLocallyFP F → IsCategoricallyFP F)) ∧
    (∃ (X : AffineCoverScheme.{0}) (F : QCohSheaf.{0} X),
      IsLocallyFP F ∧ IsCategoricallyFP F ∧ ¬ IsGloballyFP F) := by
  sorry

end OMA.S_mo_95064
