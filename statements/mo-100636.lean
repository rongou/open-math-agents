import Mathlib.Logic.Basic

/-!
# Hodge numbers of a Calabi-Yau 3-fold via deformation theory (MO 100636)

Formalization of the three deformation-theoretic claims in Gross-Popescu
(*Calabi-Yau 3-folds and Moduli of Abelian Surfaces I*, Remark 4.11) for a
complete intersection Calabi-Yau 3-fold `X = V(f_1, ..., f_n) subset P^{n+3}`
of `n` homogeneous degree-`d` polynomials with only ordinary double points
(ODPs) and a projective small resolution `pi : X_tilde -> X`:

1. **Jacobian quotient description of `T^1_X` (Question 1)**:
   From the conormal-to-Ext exact sequence `H^0(T_P|_X) --df--> H^0(N_{X/P}) --delta--> T^1_X -> 0`
   (with `H^1(T_P|_X) = 0`), `delta` induces a canonical linear bijection
   `Coker(df) = H^0(N_{X/P}) / im(df) -> T^1_X`. Moreover, precomposing with
   the Euler-sequence surjection `pi_E : S_1^{n+4} -> H^0(T_P|_X)` preserves
   `im(df)`, yielding `T^1_X ~ (S^n)_d / <(df_1/dx_i, ..., df_n/dx_i)>`.
2. **Small-resolution deformations as `ker(T^1_X -> T^1_loc)` (Question 2)**:
   Combining the local-to-global Ext exact sequence
   `0 -> H^1(X, T_X) --alpha--> T^1_X --rho--> T^1_loc` with the Leray
   isomorphism `H^1(X_tilde, T_{X_tilde}) ~ H^1(X, T_X)` (from
   `pi_* T_{X_tilde} ~ T_X` and `R^1 pi_* T_{X_tilde} = 0` for a small
   resolution of ODPs), we obtain a canonical linear bijection
   `H^1(X_tilde, T_{X_tilde}) -> ker(rho : T^1_X -> T^1_loc)`.
3. **Augmented Jacobian rank-`< n` criterion at ODP nodes (Question 3)**:
   At any corank-1 (ODP) singular point `p`, the Jacobian `J_p : U -> V` has
   hyperplane image `im(J_p) = ker(lambda_p)` for a nonzero linear functional
   `lambda_p : V -> K`. For every vector `v in V`,
   `v in im(J_p) <-> lambda_p(v) = 0 <-> not Surjective(augMap J_p v)`.
   Consequently, for a family of ODP points `{p in I}` with evaluations `ev_p`
   carrying `im(df)` into `im(J_p)`, a deformation class `[g] in Coker(df)`
   lies in `ker(T^1_X -> T^1_loc)` iff `augMap J_p (ev_p g)` is non-surjective
   (rank `< n`) at every `p in I`.
4. **Concrete `F_3^2` witnesses (corank-1 ODP vs. corank-2 sharpness)**:
   Over `F_3`, a rank-1 Jacobian `J_1 : F_3^2 -> F_3^2` satisfies the exact
   equivalence (`g_in = (1, 0)` in `im(J_1)` gives non-surjective augmented map;
   `g_out = (0, 1)` outside `im(J_1)` gives surjective augmented map), whereas
   for the corank-2 Jacobian `J_0 = 0`, `g_in = (1, 0)` lies outside `im(J_0)`
   yet `augMap J_0 g_in` remains non-surjective, showing necessity of corank 1.
-/

namespace OMA.S_mo_100636

/-- Concrete field structure on a type `K`. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Concrete vector space over a field `K`. -/
structure VSpace {K : Type} (F : FieldData K) (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : K → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  one_smul : ∀ x, smul F.one x = x
  mul_smul : ∀ a b x, smul (F.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (F.add a b) x = add (smul a x) (smul b x)

/-- `K`-linear map between vector spaces `U` and `V`. -/
structure LinMap {K U V : Type} {F : FieldData K}
    (VU : VSpace F U) (VV : VSpace F V) where
  toFun : U → V
  map_add : ∀ x y, toFun (VU.add x y) = VV.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (VU.smul a x) = VV.smul a (toFun x)

/-- Composition of linear maps. -/
def compLin {K U V W : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} {VW : VSpace F W}
    (g : LinMap VV VW) (f : LinMap VU VV) : LinMap VU VW where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun a x => by rw [f.map_smul, g.map_smul]

/-- Image predicate of a linear map `f : U -> V`. -/
def InIm {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) (v : V) : Prop :=
  ∃ u, f.toFun u = v

/-- Kernel predicate of a linear map `f : U -> V`. -/
def InKer {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) (u : U) : Prop :=
  f.toFun u = VV.zero

/-- Equivalence relation `b1 - b2 in im(f)` defining the cokernel `V / im(f)`. -/
def CokerRel {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) (v₁ v₂ : V) : Prop :=
  InIm f (VV.add v₁ (VV.neg v₂))

/-- Cokernel quotient type `V / im(f)`. -/
def Coker {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) : Type :=
  Quot (CokerRel f)

/-- Kernel subtype `{x : U // f x = 0}`. -/
def KerSub {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) : Type :=
  { u : U // InKer f u }

/-- A linear map is a linear bijection (injective and surjective). -/
def IsLinBij {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (f : LinMap VU VV) : Prop :=
  Function.Injective f.toFun ∧ Function.Surjective f.toFun

/-- A linear functional `lambda : V -> K`. -/
structure LinFunc {K V : Type} {F : FieldData K} (VV : VSpace F V) where
  toFun : V → K
  map_add : ∀ x y, toFun (VV.add x y) = F.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (VV.smul a x) = F.mul a (toFun x)

/-- Corank-1 (ODP) condition: `im(J) = ker(lambda)` for a nonzero functional `lambda : V -> K`. -/
def HasCorankOne {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (J : LinMap VU VV) (lam : LinFunc VV) : Prop :=
  (∃ v₀, lam.toFun v₀ ≠ F.zero) ∧ ∀ v, InIm J v ↔ lam.toFun v = F.zero

/-- Augmented Jacobian map `[J | v] : U x K -> V` sending `(u, t) |-> J(u) + t * v`. -/
def augMap {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V} (J : LinMap VU VV) (v : V) : U × K → V :=
  fun p => VV.add (J.toFun p.1) (VV.smul p.2 v)

/-! ### Concrete `F_3` and `F_3^2` Witnesses (Corank-1 ODP vs. Corank-2 Sharpness) -/

/-- Addition on `Fin 3`. -/
def f3Add (a b : Fin 3) : Fin 3 :=
  match a, b with
  | ⟨0, _⟩, y => y
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 1

/-- Negation on `Fin 3`. -/
def f3Neg (a : Fin 3) : Fin 3 :=
  match a with
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1

/-- Multiplication on `Fin 3`. -/
def f3Mul (a b : Fin 3) : Fin 3 :=
  match a, b with
  | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, y => y
  | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 1

/-- Multiplicative inverse on `Fin 3` (`0 |-> 0`, `1 |-> 1`, `2 |-> 2`). -/
def f3Inv (a : Fin 3) : Fin 3 := a

/-- The finite field `F_3`. -/
def F3Field : FieldData (Fin 3) where
  zero := 0
  one := 1
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := f3Inv
  zero_ne_one := fun h => by cases h
  add_assoc := fun a b c => by
    match a, b, c with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
  zero_add := fun a => by match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  add_zero := fun a => by match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  add_left_neg := fun a => by match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  add_comm := fun a b => by
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
  mul_assoc := fun a b c => by
    match a, b, c with
    | ⟨0, _⟩, _, _ => rfl
    | ⟨1, _⟩, _, _ => rfl
    | ⟨2, _⟩, ⟨0, _⟩, _ => rfl
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
  one_mul := fun a => by match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  mul_one := fun a => by match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  mul_comm := fun a b => by
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
  left_distrib := fun a b c => by
    match a, b, c with
    | ⟨0, _⟩, _, _ => rfl
    | ⟨1, _⟩, _, _ => rfl
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
  mul_inv_cancel := fun a ha => by
    match a with
    | ⟨0, _⟩ => exact False.elim (ha rfl)
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- The 2-dimensional vector space `F_3^2`. -/
def F3Vec2 : VSpace F3Field (Fin 3 × Fin 3) where
  zero := (0, 0)
  add := fun x y => (f3Add x.1 y.1, f3Add x.2 y.2)
  neg := fun x => (f3Neg x.1, f3Neg x.2)
  smul := fun a x => (f3Mul a x.1, f3Mul a x.2)
  add_assoc := fun x y z => by
    cases x; cases y; cases z
    exact Prod.ext (F3Field.add_assoc _ _ _) (F3Field.add_assoc _ _ _)
  zero_add := fun x => by
    cases x
    exact Prod.ext (F3Field.zero_add _) (F3Field.zero_add _)
  add_zero := fun x => by
    cases x
    exact Prod.ext (F3Field.add_zero _) (F3Field.add_zero _)
  add_left_neg := fun x => by
    cases x
    exact Prod.ext (F3Field.add_left_neg _) (F3Field.add_left_neg _)
  add_comm := fun x y => by
    cases x; cases y
    exact Prod.ext (F3Field.add_comm _ _) (F3Field.add_comm _ _)
  one_smul := fun x => by
    cases x
    exact Prod.ext (F3Field.one_mul _) (F3Field.one_mul _)
  mul_smul := fun a b x => by
    cases x
    exact Prod.ext (F3Field.mul_assoc _ _ _) (F3Field.mul_assoc _ _ _)
  smul_add := fun a x y => by
    cases x; cases y
    exact Prod.ext (F3Field.left_distrib _ _ _) (F3Field.left_distrib _ _ _)
  add_smul := fun a b x => by
    cases x with
    | mk x₁ x₂ =>
      have rd : ∀ c, F3Field.mul (F3Field.add a b) c = F3Field.add (F3Field.mul a c) (F3Field.mul b c) := fun c => by
        rw [F3Field.mul_comm, F3Field.left_distrib, F3Field.mul_comm c a, F3Field.mul_comm c b]
      exact Prod.ext (rd x₁) (rd x₂)

/-- Rank-1 (corank-1 ODP) Jacobian `J_1(x, y) = (x, 0)` on `F_3^2`. -/
def J_rank1 : LinMap F3Vec2 F3Vec2 where
  toFun := fun p => (p.1, 0)
  map_add := fun _ _ => rfl
  map_smul := fun a _ => by
    dsimp [F3Vec2]
    have h0 : f3Mul a 0 = 0 := by
      match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [h0]

/-- Second-coordinate functional `lambda(x, y) = y` cutting out `im(J_rank1)`. -/
def lam_proj2 : LinFunc F3Vec2 where
  toFun := fun p => p.2
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Corank-2 (zero) Jacobian `J_0(x, y) = (0, 0)` on `F_3^2`. -/
def J_rank0 : LinMap F3Vec2 F3Vec2 where
  toFun := fun _ => (0, 0)
  map_add := fun _ _ => rfl
  map_smul := fun a _ => by
    dsimp [F3Vec2]
    have h0 : f3Mul a 0 = 0 := by
      match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [h0]

/-- Main theorem for MO 100636 (*Hodge numbers of a Calabi-Yau 3-fold via deformation theory*):
    1. Canonical linear bijection `Coker(df) -> T^1` and invariance under Euler surjection `pi_E`;
    2. Canonical linear bijection `H^1(X_tilde, T_{X_tilde}) -> ker(rho : T^1 -> T^1_loc)`
       via local-to-global Ext and Leray isomorphism;
    3. Exact augmented-Jacobian rank-`< n` criterion at corank-1 (ODP) singular points,
       both locally (`v in im(J) <-> lambda(v) = 0 <-> not Surjective(augMap J v)`)
       and globally on `ker(T^1 -> T^1_loc)`;
    4. Concrete `F_3^2` witnesses for corank-1 ODP equivalence and corank-2 necessity. -/
theorem main :
    -- Part 1: Jacobian quotient description of T^1_X (Question 1)
    (∀ {K A B T1 : Type} {F : FieldData K}
        {VA : VSpace F A} {VB : VSpace F B} {VT : VSpace F T1}
        (df : LinMap VA VB) (delta : LinMap VB VT),
      Function.Surjective delta.toFun →
      (∀ b, InKer delta b ↔ InIm df b) →
      ∃ (VC : VSpace F (Coker df)) (φ : LinMap VC VT),
        IsLinBij φ ∧ ∀ b, φ.toFun (Quot.mk (CokerRel df) b) = delta.toFun b) ∧
    (∀ {K E A B : Type} {F : FieldData K}
        {VE : VSpace F E} {VA : VSpace F A} {VB : VSpace F B}
        (piE : LinMap VE VA) (df : LinMap VA VB),
      Function.Surjective piE.toFun →
      ∀ b, InIm (compLin df piE) b ↔ InIm df b) ∧
    -- Part 2: Small-resolution deformations as ker(T^1_X -> T^1_loc) (Question 2)
    (∀ {K H1X H1T T1 Tloc : Type} {F : FieldData K}
        {VHX : VSpace F H1X} {VHT : VSpace F H1T} {VT : VSpace F T1} {VL : VSpace F Tloc}
        (lerayInv : LinMap VHX VHT) (alpha : LinMap VHT VT) (rho : LinMap VT VL),
      IsLinBij lerayInv →
      Function.Injective alpha.toFun →
      (∀ t, InIm alpha t ↔ InKer rho t) →
      ∃ (VK : VSpace F (KerSub rho)) (ψ : LinMap VHX VK),
        IsLinBij ψ ∧ ∀ ξ, (ψ.toFun ξ).val = alpha.toFun (lerayInv.toFun ξ)) ∧
    -- Part 3: Augmented Jacobian rank-< n criterion at ODP nodes (Question 3)
    (∀ {K U V : Type} {F : FieldData K}
        {VU : VSpace F U} {VV : VSpace F V}
        (J : LinMap VU VV) (lam : LinFunc VV),
      HasCorankOne J lam →
      ∀ v, (InIm J v ↔ lam.toFun v = F.zero) ∧
           (InIm J v ↔ ¬ Function.Surjective (augMap J v))) ∧
    (∀ {K A B I U V : Type} {F : FieldData K}
        {VA : VSpace F A} {VB : VSpace F B} {VU : VSpace F U} {VV : VSpace F V}
        (df : LinMap VA VB) (ev : I → LinMap VB VV)
        (J : I → LinMap VU VV) (lam : I → LinFunc VV),
      (∀ p, HasCorankOne (J p) (lam p)) →
      (∀ p a, InIm (J p) ((ev p).toFun (df.toFun a))) →
      ∃ rhoLoc : Coker df → (I → K),
        (∀ b p, rhoLoc (Quot.mk (CokerRel df) b) p = (lam p).toFun ((ev p).toFun b)) ∧
        ∀ b, (∀ p, rhoLoc (Quot.mk (CokerRel df) b) p = F.zero) ↔
          ∀ p, ¬ Function.Surjective (augMap (J p) ((ev p).toFun b))) ∧
    -- Part 4: Concrete F_3^2 witnesses (corank-1 ODP vs. corank-2 sharpness)
    (HasCorankOne J_rank1 lam_proj2 ∧
      InIm J_rank1 (1, 0) ∧ ¬ Function.Surjective (augMap J_rank1 (1, 0)) ∧
      ¬ InIm J_rank1 (0, 1) ∧ Function.Surjective (augMap J_rank1 (0, 1)) ∧
      ¬ InIm J_rank0 (1, 0) ∧ ¬ Function.Surjective (augMap J_rank0 (1, 0))) := by
  sorry

end OMA.S_mo_100636
