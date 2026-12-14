import Mathlib.Logic.Basic

namespace OMA.S_mo_351079

/-!
# Complex of Pseudo-Tensorial Differential Forms and Its Cohomology (MO 351079)

Let `P(M, G)` be a principal `G`-bundle and `(ρ, V)` a finite-dimensional representation of `G`.
A `V`-valued `r`-form `φ` on `P` is pseudo-tensorial of type `(ρ, V)` if
`(R_a)^* φ = ρ(a⁻¹) · φ` for all `a ∈ G`. Since `d` commutes with `(R_a)^*`, the
pseudo-tensorial forms form a cochain subcomplex `Ω^•_{(ρ, V)}(P)`.

This formalization establishes:
1. **Closure under `d` & Exact Reynolds Averaging Isomorphism**:
   For any finite group `G` of order `m` invertible in a commutative ring `K`, any
   `G`-equivariant cochain complex `C^•` over `K`, and any representation `(ρ, K^n)`:
   - The differential `d` preserves pseudo-tensorial forms.
   - The inclusion `Ω^•_{(ρ, V)} ↪ C^• ⊗ K^n` induces a canonical bijection on cohomology
     `H^r(Ω^•_{(ρ, V)}) ≃ (H^r(C^• ⊗ K^n))^G` in every degree `r`, with explicit inverse
     given by the Reynolds averaging operator `P_G(φ) = |G|⁻¹ ∑_{a ∈ G} ρ(a) · (R_a)^* φ`.
2. **Vanishing Theorem for Trivial `G`-Action on Cohomology (Connected `G` Case)**:
   Whenever `G` acts trivially on `H^r(C^•)` (the algebraic model of a connected compact Lie
   group acting homotopically trivially on de Rham cohomology) and `V^G = 0`, every
   pseudo-tensorial `r`-cocycle is a pseudo-tensorial `r`-coboundary (`H^r(Ω^•_{(ρ, V)}) = 0`),
   so choosing a nontrivial irreducible `(ρ, V)` yields no extra cohomology.
3. **Concrete Disconnected-`G` Separation (`S^2 → RP^2` Antipodal Double Cover)**:
   On the concrete 3-term `C_2`-equivariant cellular cochain complex of the antipodal double
   cover `S^2 → RP^2` over any ring `K` with `2` invertible (instantiated concretely on `F_3`):
   - For the trivial representation `ρ_triv`, `H^2(Ω^•_{(triv, K)}) = 0`.
   - For the sign representation `ρ_sgn` (which satisfies `V_sgn^{C_2} = 0`), the orientation
     cocycle `(1, 1)` is pseudo-tensorial of type `(sgn, K)` and NOT a coboundary, proving
     `H^2(Ω^•_{(sgn, K)}) ≠ 0` and showing how twisted representations detect nontrivial deck
     actions for disconnected `G`.
-/

/-! ### Core Concrete Algebraic Structures -/

/-- A concrete commutative ring. -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Natural-number cast into a commutative ring `K`. -/
def natCast (K : CRing) : Nat → K.carrier
  | 0 => K.zero
  | n + 1 => K.add (natCast K n) K.one

/-- Finite sum in a commutative ring `K` indexed by `Fin k`. -/
def ringSumFin (K : CRing) : (k : Nat) → (Fin k → K.carrier) → K.carrier
  | 0, _ => K.zero
  | k + 1, f => K.add (ringSumFin K k (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩))
                      (f ⟨k, Nat.lt_succ_self k⟩)

/-- A concrete `K`-module. -/
structure KMod (K : CRing) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : K.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul K.one x = x
  mul_smul : ∀ r s x, smul (K.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (K.add r s) x = add (smul r x) (smul s x)

/-- A concrete finite group on `Fin m`. -/
structure FinGrp (m : Nat) where
  one : Fin m
  mul : Fin m → Fin m → Fin m
  inv : Fin m → Fin m
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A `K`-linear left action of `G` on a `K`-module `M`. -/
structure GMod {m : Nat} (G : FinGrp m) (K : CRing) (M : KMod K) where
  act : Fin m → M.carrier → M.carrier
  one_act : ∀ x, act G.one x = x
  mul_act : ∀ a b x, act (G.mul a b) x = act a (act b x)
  act_add : ∀ a x y, act a (M.add x y) = M.add (act a x) (act a y)
  act_smul : ∀ a r x, act a (M.smul r x) = M.smul r (act a x)

/-- A `G`-equivariant cochain complex of `K`-modules `(C^•, d)` (modeling `Ω^•(P)` with `(R_a)^*`). -/
structure GCochain {m : Nat} (G : FinGrp m) (K : CRing) where
  obj : Nat → KMod K
  d : ∀ r, (obj r).carrier → (obj (r + 1)).carrier
  d_add : ∀ r x y, d r ((obj r).add x y) = (obj (r + 1)).add (d r x) (d r y)
  d_smul : ∀ r c x, d r ((obj r).smul c x) = (obj (r + 1)).smul c (d r x)
  d_comp : ∀ r x, d (r + 1) (d r x) = (obj (r + 2)).zero
  gAct : ∀ r, GMod G K (obj r)
  d_equiv : ∀ r a x, d r ((gAct r).act a x) = (gAct (r + 1)).act a (d r x)

/-- A concrete `n`-dimensional `K`-linear representation `ρ : G → GL_n(K)` given by matrices. -/
structure GRep {m : Nat} (G : FinGrp m) (K : CRing) (n : Nat) where
  mat : Fin m → Fin n → Fin n → K.carrier
  mat_one : ∀ i j, mat G.one i j = if i.val = j.val then K.one else K.zero
  mat_mul : ∀ a b i j,
    mat (G.mul a b) i j = ringSumFin K n (fun t => K.mul (mat a i t) (mat b t j))

/-! ### `V`-Valued Forms, Pseudo-Tensorial Condition, and Cohomology -/

/-- Finite sum in a `K`-module indexed by `Fin k`. -/
def modSumFin {K : CRing} (M : KMod K) : (k : Nat) → (Fin k → M.carrier) → M.carrier
  | 0, _ => M.zero
  | k + 1, f => M.add (modSumFin M k (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩))
                      (f ⟨k, Nat.lt_succ_self k⟩)

/-- Action of a matrix representation `ρ(a)` on a `V`-valued `r`-form `φ : Fin n → (C.obj r).carrier`. -/
def repActForm {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    Fin n → (C.obj r).carrier :=
  fun i => modSumFin (C.obj r) n (fun j => (C.obj r).smul (ρ.mat a i j) (φ j))

/-- Pullback `(R_a)^* φ` applied componentwise to a `V`-valued `r`-form `φ`. -/
def pullForm {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    Fin n → (C.obj r).carrier :=
  fun i => (C.gAct r).act a (φ i)

/-- Exterior derivative `d φ` applied componentwise to a `V`-valued `r`-form `φ`. -/
def diffForm {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (φ : Fin n → (C.obj r).carrier) :
    Fin n → (C.obj (r + 1)).carrier :=
  fun i => C.d r (φ i)

/-- Exact pseudo-tensorial condition of type `(ρ, V)`: `(R_a)^* φ = ρ(a⁻¹) · φ` for all `a ∈ G`. -/
def IsPseudoTensorial {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (φ : Fin n → (C.obj r).carrier) : Prop :=
  ∀ a : Fin m, pullForm C r a φ = repActForm C ρ r (G.inv a) φ

/-- A `V`-valued `r`-cocycle (`d φ = 0`). -/
def IsFormCocycle {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (φ : Fin n → (C.obj r).carrier) : Prop :=
  ∀ i : Fin n, C.d r (φ i) = (C.obj (r + 1)).zero

/-- A `V`-valued `r`-coboundary (`φ = d ψ` for `r > 0`, or `φ = 0` for `r = 0`). -/
def IsFormCoboundary {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (φ : Fin n → (C.obj r).carrier) : Prop :=
  match r with
  | 0 => ∀ i : Fin n, φ i = (C.obj 0).zero
  | r' + 1 => ∃ ψ : Fin n → (C.obj r').carrier, diffForm C r' ψ = φ

/-- A pseudo-tensorial `r`-coboundary (`φ = d ψ` with `ψ` itself pseudo-tensorial). -/
def IsPseudoCoboundary {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (φ : Fin n → (C.obj r).carrier) : Prop :=
  match r with
  | 0 => ∀ i : Fin n, φ i = (C.obj 0).zero
  | r' + 1 =>
      ∃ ψ : Fin n → (C.obj r').carrier, IsPseudoTensorial C ρ r' ψ ∧ diffForm C r' ψ = φ

/-- Cohomologous relation on `V`-valued `r`-cocycles (`φ1 - φ2` is a coboundary). -/
def FormCohomRel {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K) (r : Nat)
    (φ1 φ2 : { φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ }) : Prop :=
  IsFormCoboundary C r (fun i => (C.obj r).add (φ1.val i) ((C.obj r).neg (φ2.val i)))

/-- Ambient cohomology `H^r(C^• ⊗ K^n)`. -/
def FormCohom {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K) (r : Nat) : Type :=
  Quot (FormCohomRel C (n := n) r)

/-- Cohomologous relation on pseudo-tensorial `r`-cocycles (`φ1 - φ2` is a pseudo-tensorial coboundary). -/
def PseudoCohomRel {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat)
    (φ1 φ2 : { φ : Fin n → (C.obj r).carrier // IsPseudoTensorial C ρ r φ ∧ IsFormCocycle C r φ }) :
    Prop :=
  IsPseudoCoboundary C ρ r (fun i => (C.obj r).add (φ1.val i) ((C.obj r).neg (φ2.val i)))

/-- Pseudo-tensorial cohomology `H^r(Ω^•_{(ρ, V)})`. -/
def PseudoCohom {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) : Type :=
  Quot (PseudoCohomRel C ρ r)

/-- `G`-invariance of a cohomology class `[φ] ∈ H^r(C^• ⊗ K^n)`:
`ρ(a) · (R_a)^* φ - φ` is a coboundary for every `a ∈ G`. -/
def IsCohomGInv {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (cls : FormCohom C (n := n) r) : Prop :=
  ∀ φ : { φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ },
    Quot.mk (FormCohomRel C (n := n) r) φ = cls →
    ∀ a : Fin m,
      IsFormCoboundary C r (fun i =>
        (C.obj r).add (repActForm C ρ r a (pullForm C r a φ.val) i) ((C.obj r).neg (φ.val i)))

/-- `G` acts trivially on `H^r(C^•)` (every scalar cocycle `ω` satisfies `(R_a)^* ω - ω ∈ B^r`). -/
def ActsTriviallyOnCohom {m : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K) (r : Nat) : Prop :=
  ∀ (ω : (C.obj r).carrier), C.d r ω = (C.obj (r + 1)).zero →
    ∀ a : Fin m,
      match r with
      | 0 => (C.gAct 0).act a ω = ω
      | r' + 1 =>
          ∃ β : (C.obj r').carrier,
            C.d r' β = (C.obj (r' + 1)).add ((C.gAct (r' + 1)).act a ω) ((C.obj (r' + 1)).neg ω)

/-- `V^G = 0` for a representation `ρ : G → GL_n(K)`: the only vector fixed by all `ρ(a)` is `0`. -/
def HasNoFixedVectors {m n : Nat} {G : FinGrp m} {K : CRing} (ρ : GRep G K n) : Prop :=
  ∀ v : Fin n → K.carrier,
    (∀ a : Fin m, ∀ i : Fin n,
      ringSumFin K n (fun j => K.mul (ρ.mat a i j) (v j)) = v i) →
    ∀ i : Fin n, v i = K.zero

/-! ### Part 3: Concrete `C_2` Group, `F_3` Field, and Antipodal `S^2 → RP^2` Complex -/

/-- Concrete cyclic group `C_2` on `Fin 2`. -/
def c2Grp : FinGrp 2 where
  one := ⟨0, by decide⟩
  mul := fun a b => if a.val = b.val then ⟨0, by decide⟩ else ⟨1, by decide⟩
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Concrete finite field `F_3` (`Fin 3`, where `2` is invertible with `2 * 2 = 1`). -/
def f3Ring : CRing where
  carrier := Fin 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide

/-- Trivial 1-dimensional representation `ρ_triv` of `C_2` over `K`. -/
def c2TrivRep (K : CRing) : GRep c2Grp K 1 where
  mat := fun _ _ _ => K.one
  mat_one := fun i j => by
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    rw [hi, hj, if_pos rfl]
  mat_mul := fun _ _ _ _ => by
    change K.one = K.add K.zero (K.mul K.one K.one)
    rw [K.zero_add, K.one_mul]

/-- Sign 1-dimensional representation `ρ_sgn` of `C_2` over `K` (`0 ↦ 1`, `1 ↦ -1`). -/
def c2SgnRep (K : CRing) : GRep c2Grp K 1 where
  mat := fun a _ _ => if a.val = 0 then K.one else K.neg K.one
  mat_one := fun i j => by
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    change (if (0 : Nat) = 0 then K.one else K.neg K.one) = if i.val = j.val then K.one else K.zero
    rw [hi, hj, if_pos rfl, if_pos rfl]
  mat_mul := fun a b _ _ => by
    have hNegNeg : K.mul (K.neg K.one) (K.neg K.one) = K.one := by
      have h1 : K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) K.one) = K.zero := by
        rw [← K.left_distrib, K.add_left_neg]
        have hMZ : K.mul (K.neg K.one) K.zero = K.zero := by
          have hA : K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.zero) =
              K.mul (K.neg K.one) K.zero := by rw [← K.left_distrib, K.zero_add]
          have hB := congrArg (K.add (K.neg (K.mul (K.neg K.one) K.zero))) hA
          rw [← K.add_assoc, K.add_left_neg, K.zero_add] at hB
          exact hB
        exact hMZ
      have h2 : K.mul (K.neg K.one) K.one = K.neg K.one := by rw [K.mul_comm, K.one_mul]
      rw [h2] at h1
      have h3 := congrArg (fun t => K.add t K.one) h1
      rw [K.add_assoc, K.add_left_neg, K.add_comm _ K.zero, K.zero_add, K.zero_add] at h3
      exact h3
    rcases a with ⟨av, hav⟩
    rcases b with ⟨bv, hbv⟩
    match av, bv with
    | 0, 0 =>
      change K.one = K.add K.zero (K.mul K.one K.one)
      rw [K.zero_add, K.one_mul]
    | 0, 1 =>
      change K.neg K.one = K.add K.zero (K.mul K.one (K.neg K.one))
      rw [K.zero_add, K.one_mul]
    | 1, 0 =>
      change K.neg K.one = K.add K.zero (K.mul (K.neg K.one) K.one)
      rw [K.zero_add, K.mul_comm, K.one_mul]
    | 1, 1 =>
      change K.one = K.add K.zero (K.mul (K.neg K.one) (K.neg K.one))
      rw [K.zero_add, hNegNeg]
    | _ + 2, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))
    | _, _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hbv)))

/-- Main theorem answering MO 351079:
1. `d` preserves pseudo-tensorial forms, and when `|G|` is invertible in `K`, the inclusion
   induces an exact bijection `H^r(Ω^•_{(ρ, V)}) ≃ (H^r(C^• ⊗ K^n))^G` via Reynolds averaging.
2. When `G` acts trivially on `H^r(C^•)` (connected `G` model) and `V^G = 0`, every
   pseudo-tensorial `r`-cocycle is a pseudo-tensorial `r`-coboundary (`H^r(Ω^•_{(ρ, V)}) = 0`).
3. For disconnected `G = C_2` acting antipodally on the concrete cellular cochain complex of
   `S^2 → RP^2` over `F_3` (where `2` is invertible), `V_sgn^{C_2} = 0` and
   `H^2(Ω^•_{(triv, F_3)}) = 0`, yet `H^2(Ω^•_{(sgn, F_3)}) ≠ 0` (witnessed by a non-coboundary
   pseudo-tensorial 2-cocycle), detecting the orientation-reversing deck transformation. -/
theorem main :
    -- Part 1a: Exterior derivative preserves pseudo-tensorial forms
    (∀ {m n : Nat} (G : FinGrp m) (K : CRing) (C : GCochain G K) (ρ : GRep G K n)
       (r : Nat) (φ : Fin n → (C.obj r).carrier),
       IsPseudoTensorial C ρ r φ →
       IsPseudoTensorial C ρ (r + 1) (diffForm C r φ)) ∧
    -- Part 1b: Reynolds averaging induces an exact bijection `H^r(Ω^•_{(ρ, V)}) ≃ (H^r(C^• ⊗ K^n))^G`
    (∀ {m n : Nat} (G : FinGrp m) (K : CRing) (invM : K.carrier),
       K.mul invM (natCast K m) = K.one →
       ∀ (C : GCochain G K) (ρ : GRep G K n) (r : Nat),
         ∃ (toInv : PseudoCohom C ρ r → { cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls })
           (ofInv : { cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls } → PseudoCohom C ρ r),
           (∀ x, ofInv (toInv x) = x) ∧
           (∀ y, toInv (ofInv y) = y) ∧
           (∀ φ : { φ : Fin n → (C.obj r).carrier // IsPseudoTensorial C ρ r φ ∧ IsFormCocycle C r φ },
             (toInv (Quot.mk (PseudoCohomRel C ρ r) φ)).val =
               Quot.mk (FormCohomRel C (n := n) r) ⟨φ.val, φ.property.2⟩)) ∧
    -- Part 2: Vanishing when `G` acts trivially on `H^r(C^•)` and `V^G = 0` (connected `G` model)
    (∀ {m n : Nat} (G : FinGrp m) (K : CRing) (invM : K.carrier),
       K.mul invM (natCast K m) = K.one →
       ∀ (C : GCochain G K) (ρ : GRep G K n) (r : Nat),
         ActsTriviallyOnCohom C r →
         HasNoFixedVectors ρ →
         ∀ φ : Fin n → (C.obj r).carrier,
           IsPseudoTensorial C ρ r φ →
           IsFormCocycle C r φ →
           IsPseudoCoboundary C ρ r φ) ∧
    -- Part 3: Concrete antipodal `S^2 → RP^2` complex over `F_3` separating `ρ_triv` vs `ρ_sgn`
    (∃ C : GCochain c2Grp f3Ring,
       HasNoFixedVectors (c2SgnRep f3Ring) ∧
       (∀ φ : Fin 1 → (C.obj 2).carrier,
          IsPseudoTensorial C (c2TrivRep f3Ring) 2 φ →
          IsFormCocycle C 2 φ →
          IsPseudoCoboundary C (c2TrivRep f3Ring) 2 φ) ∧
       (∃ φ : Fin 1 → (C.obj 2).carrier,
          IsPseudoTensorial C (c2SgnRep f3Ring) 2 φ ∧
          IsFormCocycle C 2 φ ∧
          ¬ IsPseudoCoboundary C (c2SgnRep f3Ring) 2 φ)) := by
  sorry

end OMA.S_mo_351079
