import Mathlib.Init

namespace OMA.S_mo_487908

/-!
# G-Abelian vs. G-Central Invariant States on *-Algebras (MO 487908)

Source: https://mathoverflow.net/questions/487908/doubt-on-invariant-states-on-c-algebras

Following Bratteli and Robinson, Operator Algebras and Quantum Statistical Mechanics 1,
Section 4.3.1 (Definitions 4.3.6 and 4.3.10, Propositions 4.3.7 and 4.3.11):
given a group G acting by *-automorphisms on a unital *-algebra A and a G-invariant state
with covariant GNS representation (H, pi, omega, U) and orthogonal projection E onto the
G-invariant subspace H^G:
- The state is G-ergodic if H^G is one-dimensional (spanned by omega).
- The state is G-central if pi(A)' cap U(G)' subset pi(A)'' (equivalently, into the center).
- The state is G-abelian if E pi(A) E is an abelian family of operators on H.

We establish the general structural hierarchy
  G-ergodic => G-central => (pi(A)' cap U(G)' abelian) <=> G-abelian (under cyclicity)
together with explicit faithful finite-dimensional *-algebra witnesses over Z[1/2]
separating every level strictly:
  G-ergodic < G-central < G-abelian < G-invariant.
-/

/-- A commutative unital ring equipped with an involutive ring automorphism (conjugation). -/
structure StarCommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  star : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star a) (star b)
  star_one : star one = one
  star_star : ∀ a, star (star a) = a

/-- A unital associative *-algebra over a StarCommRing K. -/
structure StarAlg (K : StarCommRing) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  star : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (K.add c d) a = add (smul c a) (smul d a)
  mul_smul : ∀ c d a, smul (K.mul c d) a = smul c (smul d a)
  one_smul : ∀ a, smul K.one a = a
  smul_mul_assoc : ∀ c a b, mul (smul c a) b = smul c (mul a b)
  mul_smul_comm : ∀ c a b, mul a (smul c b) = smul c (mul a b)
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_smul : ∀ c a, star (smul c a) = smul (K.star c) (star a)
  star_one : star one = one
  star_star : ∀ a, star (star a) = a

/-- A left K-module equipped with a positive-definite Hermitian inner product (linear in the second argument). -/
structure InnerSpace (K : StarCommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  ip : Carrier → Carrier → K.Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (K.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (K.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul K.one x = x
  ip_add_right : ∀ x y z, ip x (add y z) = K.add (ip x y) (ip x z)
  ip_smul_right : ∀ x c y, ip x (smul c y) = K.mul c (ip x y)
  ip_symm : ∀ x y, ip x y = K.star (ip y x)
  ip_pos_def : ∀ x, ip x x = K.zero → x = zero

/-- An adjointable K-linear operator on an InnerSpace H. -/
structure LinOp (K : StarCommRing) (H : InnerSpace K) where
  toFun : H.Carrier → H.Carrier
  adj : H.Carrier → H.Carrier
  map_add : ∀ x y, toFun (H.add x y) = H.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (H.smul c x) = H.smul c (toFun x)
  adj_add : ∀ x y, adj (H.add x y) = H.add (adj x) (adj y)
  adj_smul : ∀ c x, adj (H.smul c x) = H.smul c (adj x)
  adj_spec : ∀ x y, H.ip (toFun x) y = H.ip x (adj y)

/-- Composition of adjointable linear operators on H. -/
def compOp {K : StarCommRing} {H : InnerSpace K} (T S : LinOp K H) : LinOp K H where
  toFun := fun x => T.toFun (S.toFun x)
  adj := fun x => S.adj (T.adj x)
  map_add := fun x y => by rw [S.map_add, T.map_add]
  map_smul := fun c x => by rw [S.map_smul, T.map_smul]
  adj_add := fun x y => by rw [T.adj_add, S.adj_add]
  adj_smul := fun c x => by rw [T.adj_smul, S.adj_smul]
  adj_spec := fun x y => by rw [T.adj_spec, S.adj_spec]

/-- Pointwise equality of linear operators (extensionality of action on H). -/
def OpEq {K : StarCommRing} {H : InnerSpace K} (T S : LinOp K H) : Prop :=
  ∀ x : H.Carrier, T.toFun x = S.toFun x

/-- A group structure on a type G. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  one_mul : ∀ g, mul one g = g
  mul_one : ∀ g, mul g one = g
  inv_mul : ∀ g, mul (inv g) g = one
  mul_inv : ∀ g, mul g (inv g) = one

/-- A *-automorphism of a StarAlg A. -/
structure StarAut {K : StarCommRing} (A : StarAlg K) where
  toFun : A.Carrier → A.Carrier
  invFun : A.Carrier → A.Carrier
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ a, toFun (invFun a) = a
  map_add : ∀ a b, toFun (A.add a b) = A.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = A.mul (toFun a) (toFun b)
  map_one : toFun A.one = A.one
  map_smul : ∀ c a, toFun (A.smul c a) = A.smul c (toFun a)
  map_star : ∀ a, toFun (A.star a) = A.star (toFun a)

/-- An action of a group G by *-automorphisms of A. -/
structure GroupAction {K : StarCommRing} (A : StarAlg K) (G : Type) (grp : GroupData G) where
  act : G → StarAut A
  act_one : ∀ a, (act grp.one).toFun a = a
  act_mul : ∀ g h a, (act (grp.mul g h)).toFun a = (act g).toFun ((act h).toFun a)

/-- A covariant GNS representation (H, pi, omega, U, E) of a G-invariant state on (A, G, tau). -/
structure CovariantGNS (K : StarCommRing) (A : StarAlg K) (G : Type)
    (grp : GroupData G) (tau : GroupAction A G grp) where
  H : InnerSpace K
  pi : A.Carrier → LinOp K H
  pi_add : ∀ a b x, (pi (A.add a b)).toFun x = H.add ((pi a).toFun x) ((pi b).toFun x)
  pi_mul : ∀ a b x, (pi (A.mul a b)).toFun x = (pi a).toFun ((pi b).toFun x)
  pi_one : ∀ x, (pi A.one).toFun x = x
  pi_smul : ∀ c a x, (pi (A.smul c a)).toFun x = H.smul c ((pi a).toFun x)
  pi_star : ∀ a x, (pi (A.star a)).toFun x = (pi a).adj x
  omega : H.Carrier
  omega_unit : H.ip omega omega = K.one
  omega_cyclic : ∀ x y : H.Carrier,
    (∀ a : A.Carrier, H.ip ((pi a).toFun omega) x = H.ip ((pi a).toFun omega) y) → x = y
  U : G → LinOp K H
  U_one : ∀ x, (U grp.one).toFun x = x
  U_mul : ∀ g h x, (U (grp.mul g h)).toFun x = (U g).toFun ((U h).toFun x)
  U_unitary : ∀ g x, (U g).adj x = (U (grp.inv g)).toFun x
  U_omega : ∀ g, (U g).toFun omega = omega
  covariant : ∀ g a x, (U g).toFun ((pi a).toFun x) = (pi ((tau.act g).toFun a)).toFun ((U g).toFun x)
  E : LinOp K H
  E_idem : ∀ x, E.toFun (E.toFun x) = E.toFun x
  E_selfAdj : ∀ x, E.adj x = E.toFun x
  E_fixed_iff : ∀ x, E.toFun x = x ↔ ∀ g : G, (U g).toFun x = x

/-- Membership in the commutant pi(A)'. -/
def InCommutant {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) (T : LinOp K S.H) : Prop :=
  ∀ a : A.Carrier, OpEq (compOp T (S.pi a)) (compOp (S.pi a) T)

/-- Membership in the bicommutant pi(A)''. -/
def InBicommutant {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) (T : LinOp K S.H) : Prop :=
  ∀ R : LinOp K S.H, InCommutant S R → OpEq (compOp T R) (compOp R T)

/-- Membership in the G-invariant commutant pi(A)' cap U(G)'. -/
def InFixedCommutant {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) (T : LinOp K S.H) : Prop :=
  InCommutant S T ∧ ∀ g : G, OpEq (compOp T (S.U g)) (compOp (S.U g) T)

/-- A state is G-ergodic if the G-invariant subspace H^G is spanned by omega. -/
def IsGErgodic {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) : Prop :=
  ∀ x : S.H.Carrier, (∀ g : G, (S.U g).toFun x = x) → ∃ c : K.Carrier, x = S.H.smul c S.omega

/-- A state is G-central (Bratteli-Robinson Def. 4.3.10) if pi(A)' cap U(G)' subset pi(A)''. -/
def IsGCentral {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) : Prop :=
  ∀ T : LinOp K S.H, InFixedCommutant S T → InBicommutant S T

/-- A state is G-abelian (Bratteli-Robinson Def. 4.3.6) if E pi(A) E is an abelian family. -/
def IsGAbelian {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) : Prop :=
  ∀ a b : A.Carrier,
    OpEq (compOp (compOp S.E (S.pi a)) (compOp S.E (compOp (S.pi b) S.E)))
         (compOp (compOp S.E (S.pi b)) (compOp S.E (compOp (S.pi a) S.E)))

/-- Abelianness of the fixed commutant pi(A)' cap U(G)'. -/
def FixedCommutantAbelian {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) : Prop :=
  ∀ T1 T2 : LinOp K S.H, InFixedCommutant S T1 → InFixedCommutant S T2 →
    OpEq (compOp T1 T2) (compOp T2 T1)

/-- Algebraic cyclicity of omega in H^G under E pi(A) E (automatic in finite dimension). -/
def HasFixedCyclic {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) : Prop :=
  ∀ x : S.H.Carrier, S.E.toFun x = x → ∃ a : A.Carrier, S.E.toFun ((S.pi a).toFun S.omega) = x

/-- Dual cyclicity: every E pi(a) omega is realized by some operator in pi(A)' cap U(G)'. -/
def HasFixedCommutantCyclic {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau) : Prop :=
  ∀ a : A.Carrier, ∃ T : LinOp K S.H, InFixedCommutant S T ∧ T.toFun S.omega = S.E.toFun ((S.pi a).toFun S.omega)

/-- Main theorem (MO 487908): Characterization and strict separation of G-abelian and G-central
invariant states in covariant GNS representations.
1. General structural theory:
   - omega is separating for the commutant pi(A)'.
   - Every operator in pi(A)' cap U(G)' commutes with the invariant projection E.
   - G-ergodic => G-central => FixedCommutantAbelian.
   - Under cyclicity: G-abelian => FixedCommutantAbelian; under dual cyclicity: FixedCommutantAbelian => G-abelian.
2. Strict four-level separation via concrete covariant GNS systems over the same scalar ring K:
   - Non-G-abelian invariant state (neither G-abelian nor G-central).
   - G-abelian invariant state that is strictly NOT G-central (answering MO 487908 directly).
   - G-central (and G-abelian) invariant state that is strictly NOT G-ergodic.
   - G-ergodic (hence G-central and G-abelian) invariant state. -/
theorem main :
    (∀ (K : StarCommRing) (A : StarAlg K) (G : Type) (grp : GroupData G)
        (tau : GroupAction A G grp) (S : CovariantGNS K A G grp tau),
      (∀ T1 T2 : LinOp K S.H, InCommutant S T1 → InCommutant S T2 →
        T1.toFun S.omega = T2.toFun S.omega → OpEq T1 T2) ∧
      (∀ T : LinOp K S.H, InFixedCommutant S T → OpEq (compOp T S.E) (compOp S.E T)) ∧
      (IsGErgodic S → IsGCentral S) ∧
      (IsGCentral S → FixedCommutantAbelian S) ∧
      (HasFixedCyclic S → IsGAbelian S → FixedCommutantAbelian S) ∧
      (HasFixedCommutantCyclic S → FixedCommutantAbelian S → IsGAbelian S)) ∧
    (∃ (K : StarCommRing),
      (∃ (A : StarAlg K) (G : Type) (grp : GroupData G) (tau : GroupAction A G grp)
          (S : CovariantGNS K A G grp tau),
        HasFixedCyclic S ∧ ¬ IsGAbelian S ∧ ¬ FixedCommutantAbelian S ∧ ¬ IsGCentral S ∧ ¬ IsGErgodic S) ∧
      (∃ (A : StarAlg K) (G : Type) (grp : GroupData G) (tau : GroupAction A G grp)
          (S : CovariantGNS K A G grp tau),
        HasFixedCyclic S ∧ IsGAbelian S ∧ FixedCommutantAbelian S ∧ ¬ IsGCentral S ∧ ¬ IsGErgodic S) ∧
      (∃ (A : StarAlg K) (G : Type) (grp : GroupData G) (tau : GroupAction A G grp)
          (S : CovariantGNS K A G grp tau),
        HasFixedCyclic S ∧ IsGCentral S ∧ IsGAbelian S ∧ FixedCommutantAbelian S ∧ ¬ IsGErgodic S) ∧
      (∃ (A : StarAlg K) (G : Type) (grp : GroupData G) (tau : GroupAction A G grp)
          (S : CovariantGNS K A G grp tau),
        HasFixedCyclic S ∧ IsGErgodic S ∧ IsGCentral S ∧ IsGAbelian S ∧ FixedCommutantAbelian S)) := by
  sorry

end OMA.S_mo_487908
