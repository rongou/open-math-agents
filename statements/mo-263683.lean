import Mathlib.Logic.Basic

/-!
# MathOverflow 263683: When is the fundamental group of a fibration a semi-direct product?

This file formalizes both the forward implication and the negative answer to MO 263683
(*if `f : S → B` is a fibration with no multiple fibers and `π₁(S) ≅ V_f ⋊ π₁(B)`,
does `f` necessarily admit a section `B → S`?*):

1. **Forward Implication & Exact Group-Theoretic Splitting Lemma**:
   - In any category with `π₁` and `π₂` functors into groups, a section `s : B → S` of
     `f : S → B` induces group-theoretic sections of `f_* : π₁(S) → π₁(B)` and
     `f_* : π₂(S) → π₂(B)`.
   - For any short exact sequence `1 → N → G → Q → 1` of groups, admitting a splitting
     `σ : Q → G` (`p ∘ σ = id_Q`) is **equivalent** to `G` being isomorphic (compatibly
     with `N` and `Q`) to the semidirect product `N ⋊_φ Q` for a group action `φ : Q → Aut(N)`.

2. **Negative Answer — Algebraic-Geometric Obstruction (Multisection Index ≥ 2)**:
   - On a projective fibration `f : S → B` equipped with an additive fiber-intersection
     degree `degF : NS → ℤ`, any algebraic section `s : B → S` yields a divisor class
     `D_s ∈ NS` with `degF(D_s) = 1`.
   - Whenever `d ≥ 2` divides `degF(D)` for all `D ∈ NS`, no algebraic section exists,
     even when `π₁(B) = ℤ` and `π₁(S) ≅ ℤ ⋊_(-1) ℤ` is a non-trivial twisted semidirect
     product.

3. **Negative Answer — Topological (`π₂`) Obstruction (Hopf Surface `S³ × S¹ → S²` Model)**:
   - A continuous section `s : B → S` forces `f_* : π₂(S) → π₂(B)` to be split surjective.
   - We exhibit a concrete fibration datum modeling the Hopf surface `S³ × S¹ → S²`
     (fiber `T²`): `π₁(F) = ℤ² ↠ π₁(S) = ℤ → π₁(B) = 1` is exact and splits as
     `V_f ⋊ π₁(B)`, yet `π₂(S) = 1` while `π₂(B) = ℤ`, obstructing even any
     continuous section `B → S`.

4. **Sharp Positive Converse (Aspherical / `K(π, 1)` Fibrations)**:
   - When `S` and `B` satisfy the `K(π, 1)` lifting/faithfulness property (`IsAsphericalTarget`),
     a compatible semidirect product decomposition `π₁(S) ≅ V_f ⋊ π₁(B)` **does** yield a
     section `B → S` of `f`.
-/

namespace OMA.S_mo_263683

/-! ## Section 1: Groups, Homomorphisms, Exact Sequences, and Semidirect Products -/

/-- A group. -/
structure Grp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.carrier → H.carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)
  map_one : toFun G.one = H.one

/-- Identity group homomorphism. -/
def grpId (G : Grp) : GrpHom G G where
  toFun := fun x => x
  map_mul := fun _ _ => rfl
  map_one := rfl

/-- Group isomorphism. -/
structure GrpIso (G H : Grp) where
  toHom : GrpHom G H
  invHom : GrpHom H G
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- A group action of `Q` on `N` by group automorphisms (`φ : Q → Aut(N)`). -/
structure GrpAction (Q N : Grp) where
  act : Q.carrier → N.carrier → N.carrier
  act_one : ∀ n, act Q.one n = n
  act_mul : ∀ q₁ q₂ n, act (Q.mul q₁ q₂) n = act q₁ (act q₂ n)
  act_map_mul : ∀ q n₁ n₂, act q (N.mul n₁ n₂) = N.mul (act q n₁) (act q n₂)
  act_map_one : ∀ q, act q N.one = N.one

/-- Semidirect product `N ⋊_φ Q` with multiplication `(n₁, q₁) * (n₂, q₂) = (n₁ * φ(q₁)(n₂), q₁ * q₂)`. -/
def semidirectGrp (N Q : Grp) (φ : GrpAction Q N) : Grp where
  carrier := N.carrier × Q.carrier
  one := (N.one, Q.one)
  mul := fun x y => (N.mul x.1 (φ.act x.2 y.1), Q.mul x.2 y.2)
  inv := fun x => (φ.act (Q.inv x.2) (N.inv x.1), Q.inv x.2)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · dsimp only
      rw [φ.act_map_mul, φ.act_mul, N.mul_assoc]
    · exact Q.mul_assoc a.2 b.2 c.2
  one_mul := fun a => by
    apply Prod.ext
    · dsimp only
      rw [φ.act_one, N.one_mul]
    · exact Q.one_mul a.2
  mul_one := fun a => by
    apply Prod.ext
    · dsimp only
      rw [φ.act_map_one, N.mul_one]
    · exact Q.mul_one a.2
  inv_mul := fun a => by
    apply Prod.ext
    · dsimp only
      rw [← φ.act_map_mul, N.inv_mul, φ.act_map_one]
    · exact Q.inv_mul a.2
  mul_inv := fun a => by
    apply Prod.ext
    · dsimp only
      rw [← φ.act_mul, Q.mul_inv, φ.act_one, N.mul_inv]
    · exact Q.mul_inv a.2

/-- Canonical inclusion `N ↪ N ⋊_φ Q`. -/
def semidirectInl (N Q : Grp) (φ : GrpAction Q N) : GrpHom N (semidirectGrp N Q φ) where
  toFun := fun n => (n, Q.one)
  map_mul := fun a b => by
    apply Prod.ext
    · dsimp only [semidirectGrp]
      rw [φ.act_one]
    · exact (Q.one_mul Q.one).symm
  map_one := rfl

/-- Canonical projection `N ⋊_φ Q ↠ Q`. -/
def semidirectProj (N Q : Grp) (φ : GrpAction Q N) : GrpHom (semidirectGrp N Q φ) Q where
  toFun := fun x => x.2
  map_mul := fun _ _ => rfl
  map_one := rfl

/-- Short exact sequence `1 → N ─ι→ G ─p→ Q → 1`:
    `ι` is injective, `p` is surjective, and `im(ι) = ker(p)`. -/
def IsShortExact {N G Q : Grp} (ι : GrpHom N G) (p : GrpHom G Q) : Prop :=
  (∀ n₁ n₂, ι.toFun n₁ = ι.toFun n₂ → n₁ = n₂) ∧
  (∀ q, ∃ g, p.toFun g = q) ∧
  (∀ g, p.toFun g = Q.one ↔ ∃ n, ι.toFun n = g)

/-- Right-exact sequence `π₁(F) ─j→ π₁(S) ─p→ π₁(B) → 1` (no multiple fibers):
    `p` is surjective and `ker(p) = im(j)`. -/
def IsNoMultipleFiberExact {F G Q : Grp} (j : GrpHom F G) (p : GrpHom G Q) : Prop :=
  (∀ q, ∃ g, p.toFun g = q) ∧
  (∀ g, p.toFun g = Q.one ↔ ∃ x, j.toFun x = g)

/-- A group-theoretic splitting of `p : G → Q`. -/
def HasGrpSection {G Q : Grp} (p : GrpHom G Q) : Prop :=
  ∃ σ : GrpHom Q G, ∀ q, p.toFun (σ.toFun q) = q

/-- `G` decomposes compatibly as a semidirect product `N ⋊_φ Q` along `ι : N → G` and `p : G → Q`. -/
def IsCompatibleSemidirect {N G Q : Grp} (ι : GrpHom N G) (p : GrpHom G Q) : Prop :=
  ∃ (φ : GrpAction Q N) (e : GrpIso (semidirectGrp N Q φ) G),
    (∀ n, e.toHom.toFun (semidirectInl N Q φ |>.toFun n) = ι.toFun n) ∧
    (∀ x, p.toFun (e.toHom.toFun x) = (semidirectProj N Q φ).toFun x)

/-! ## Section 2: Concrete Groups (`1`, `ℤ`, `ℤ²`) and Fibration Models -/

/-- Trivial group `1`. -/
def trivialGrp : Grp where
  carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl

/-- Additive group `(ℤ, +, 0)`. -/
def intGrp : Grp where
  carrier := Int
  one := 0
  mul := fun a b => a + b
  inv := fun a => -a
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

/-- Direct product group `ℤ × ℤ`. -/
def int2Grp : Grp where
  carrier := Int × Int
  one := (0, 0)
  mul := fun a b => (a.1 + b.1, a.2 + b.2)
  inv := fun a => (-a.1, -a.2)
  mul_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  mul_one := fun a => Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  inv_mul := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  mul_inv := fun a => Prod.ext (Int.add_right_neg a.1) (Int.add_right_neg a.2)

/-- Sign action of `ℤ` on `ℤ`: `q · n = (-1)^q * n` (even `q` fixes `n`, odd `q` negates `n`). -/
def signAction : GrpAction intGrp intGrp where
  act := fun (q n : Int) => if q % 2 == 0 then n else -n
  act_one := fun (_ : Int) => rfl
  act_mul := fun (q₁ q₂ n : Int) => by
    have hpar : ∀ a b : Int, ((a + b) % 2 == 0) = ((a % 2 == 0) == (b % 2 == 0)) := by
      intro a b
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [Int.add_emod, ha, hb]
    simp only [intGrp, hpar q₁ q₂]
    cases (q₁ % 2 == 0) <;> cases (q₂ % 2 == 0) <;> simp
  act_map_mul := fun (q n₁ n₂ : Int) => by
    dsimp only [intGrp]
    cases (q % 2 == 0) <;> simp [Int.neg_add]
  act_map_one := fun (q : Int) => by
    dsimp only [intGrp]
    cases (q % 2 == 0) <;> rfl

/-- An algebraic/topological fibration category with a `π₁` functor into `Grp`
    and a `π₂` functor into `Grp`. -/
structure FibrationCat where
  Space : Type
  Map : Space → Space → Type
  idMap : ∀ X, Map X X
  compMap : ∀ {X Y Z}, Map Y Z → Map X Y → Map X Z
  id_comp : ∀ {X Y} (f : Map X Y), compMap (idMap Y) f = f
  comp_id : ∀ {X Y} (f : Map X Y), compMap f (idMap X) = f
  pi1Obj : Space → Grp
  pi1Map : ∀ {X Y}, Map X Y → GrpHom (pi1Obj X) (pi1Obj Y)
  pi1_id : ∀ X x, (pi1Map (idMap X)).toFun x = x
  pi1_comp : ∀ {X Y Z} (g : Map Y Z) (f : Map X Y) x,
    (pi1Map (compMap g f)).toFun x = (pi1Map g).toFun ((pi1Map f).toFun x)
  pi2Obj : Space → Grp
  pi2Map : ∀ {X Y}, Map X Y → GrpHom (pi2Obj X) (pi2Obj Y)
  pi2_id : ∀ X x, (pi2Map (idMap X)).toFun x = x
  pi2_comp : ∀ {X Y Z} (g : Map Y Z) (f : Map X Y) x,
    (pi2Map (compMap g f)).toFun x = (pi2Map g).toFun ((pi2Map f).toFun x)

/-- A section of `f : S → B` in `C`. -/
def HasSection {C : FibrationCat} {S B : C.Space} (f : C.Map S B) : Prop :=
  ∃ s : C.Map B S, C.compMap f s = C.idMap B

/-- Algebraic intersection-degree data for a projective surface fibration `f : S → B`:
    every algebraic section `s : B → S` determines a divisor class `D_s ∈ NS` with
    fiber intersection number `degF(D_s) = 1`. -/
structure FibrationIntersectionData (C : FibrationCat) (S B : C.Space) (f : C.Map S B) where
  NS : Type
  degF : NS → Int
  sectionClass : ∀ s : C.Map B S, C.compMap f s = C.idMap B → NS
  section_degF : ∀ (s : C.Map B S) (hs : C.compMap f s = C.idMap B),
    degF (sectionClass s hs) = 1

/-- Multisection index divisibility: `d ≥ 2` divides `degF(D)` for every `D ∈ NS`. -/
def HasMultisectionIndexDiv {C : FibrationCat} {S B : C.Space} {f : C.Map S B}
    (I : FibrationIntersectionData C S B f) (d : Nat) : Prop :=
  2 ≤ d ∧ ∀ D : I.NS, ∃ k : Int, I.degF D = Int.ofNat d * k

/-- Aspherical (`K(π, 1)`) lifting and faithfulness property for maps from `B` to `S` and `B`:
    every homomorphism `π₁(B) → π₁(S)` is realized by a map `B → S`, and endomorphisms of `B`
    are determined by their induced maps on `π₁(B)`. -/
def IsAsphericalTarget {C : FibrationCat} (S B : C.Space) : Prop :=
  (∀ σ : GrpHom (C.pi1Obj B) (C.pi1Obj S),
    ∃ s : C.Map B S, ∀ q, (C.pi1Map s).toFun q = σ.toFun q) ∧
  (∀ (g₁ g₂ : C.Map B B),
    (∀ q, (C.pi1Map g₁).toFun q = (C.pi1Map g₂).toFun q) → g₁ = g₂)

/-! ## Section 3: Main Theorem -/

/-- **Main Theorem (MO 263683 — Fundamental Group Semidirect Product vs. Existence of a Section)**:
    1. **Forward Implication & Exact Semidirect Product Characterization**:
       - If `f : S → B` admits a section in `C`, then `f_* : π₁(S) → π₁(B)` admits a
         group-theoretic section (and so does `f_* : π₂(S) → π₂(B)`).
       - For any short exact sequence `1 → N ─ι→ G ─p→ Q → 1` of groups,
         `HasGrpSection p ↔ IsCompatibleSemidirect ι p`.
    2. **Negative Answer — Algebraic-Geometric Multisection Index Obstruction**:
       - For any fibration `f : S → B` with `FibrationIntersectionData` whose multisection
         index is divisible by `d ≥ 2`, `¬ HasSection f`.
       - Concrete twisted non-trivial witness: there exist a `FibrationCat`, a fibration
         `f : S → B` with no-multiple-fiber exact sequence
         `π₁(F) = ℤ → π₁(S) = ℤ ⋊_(-1) ℤ → π₁(B) = ℤ → 1` (compatible semidirect product!),
         and `FibrationIntersectionData` with multisection index `d = 2`, so `¬ HasSection f`.
    3. **Negative Answer — Topological `π₂` Obstruction (Hopf Surface `S³ × S¹ → S²` Model)**:
       - There exist a `FibrationCat` and a fibration `f : S → B` with
         `π₁(F) = ℤ² ↠ π₁(S) = ℤ → π₁(B) = 1` (exact, `V_f = π₁(S) = ℤ`, compatible
         semidirect product `ℤ ⋊ 1`), yet `π₂(S) = 1` and `π₂(B) = ℤ`, so `f_* : π₂(S) → π₂(B)`
         has no section and `¬ HasSection f`.
    4. **Sharp Positive Converse (Aspherical / `K(π, 1)` Fibrations)**:
       - Whenever `S` and `B` satisfy `IsAsphericalTarget S B` and
         `1 → V ─ι→ π₁(S) ─f_*→ π₁(B) → 1` is short exact with `IsCompatibleSemidirect ι (C.pi1Map f)`,
         `f` DOES admit a section `HasSection f`. -/
theorem main :
    -- Part 1: Forward implication & exact semidirect product characterization
    ((∀ (C : FibrationCat) (S B : C.Space) (f : C.Map S B),
        HasSection f → HasGrpSection (C.pi1Map f) ∧ HasGrpSection (C.pi2Map f)) ∧
     (∀ (N G Q : Grp) (ι : GrpHom N G) (p : GrpHom G Q),
        IsShortExact ι p → (HasGrpSection p ↔ IsCompatibleSemidirect ι p))) ∧
    -- Part 2: Algebraic multisection-index obstruction & twisted ℤ ⋊ ℤ counterexample
    ((∀ (C : FibrationCat) (S B : C.Space) (f : C.Map S B)
        (I : FibrationIntersectionData C S B f) (d : Nat),
        HasMultisectionIndexDiv I d → ¬ HasSection f) ∧
     (∃ (C : FibrationCat) (F S B : C.Space) (j : C.Map F S) (f : C.Map S B)
        (I : FibrationIntersectionData C S B f),
        C.pi1Obj F = intGrp ∧
        C.pi1Obj B = intGrp ∧
        C.pi1Obj S = semidirectGrp intGrp intGrp signAction ∧
        IsNoMultipleFiberExact (C.pi1Map j) (C.pi1Map f) ∧
        IsShortExact (C.pi1Map j) (C.pi1Map f) ∧
        IsCompatibleSemidirect (C.pi1Map j) (C.pi1Map f) ∧
        HasMultisectionIndexDiv I 2 ∧
        ¬ HasSection f)) ∧
    -- Part 3: Topological π₂ obstruction (Hopf surface S³ × S¹ → S² model)
    (∃ (C : FibrationCat) (F S B : C.Space) (j : C.Map F S) (f : C.Map S B),
        C.pi1Obj F = int2Grp ∧
        C.pi1Obj S = intGrp ∧
        C.pi1Obj B = trivialGrp ∧
        C.pi2Obj S = trivialGrp ∧
        C.pi2Obj B = intGrp ∧
        IsNoMultipleFiberExact (C.pi1Map j) (C.pi1Map f) ∧
        IsCompatibleSemidirect (grpId (C.pi1Obj S)) (C.pi1Map f) ∧
        ¬ HasGrpSection (C.pi2Map f) ∧
        ¬ HasSection f) ∧
    -- Part 4: Sharp positive converse for aspherical fibrations
    (∀ (C : FibrationCat) (S B : C.Space) (f : C.Map S B) (V : Grp) (ι : GrpHom V (C.pi1Obj S)),
        IsAsphericalTarget S B →
        IsShortExact ι (C.pi1Map f) →
        IsCompatibleSemidirect ι (C.pi1Map f) →
        HasSection f) := by
  sorry

end OMA.S_mo_263683
