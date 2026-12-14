import Mathlib.Logic.Equiv.Defs

/-!
# Formalization of MathOverflow 331236: Homotopy quotient of groups in DGAs

Original question (https://mathoverflow.net/questions/331236):
Suppose `0 -> A -> B -> C -> 0` is a short exact sequence of groups, with induced
map `k[iota] : k[A] -> k[B]` of group algebras over a field `k`. What is the
homotopy quotient of `k[B]` by `k[A]` computed in differential graded algebras
(the homotopy coequalizer of `k[iota]` and the augmentation-unit map `1 : k[A] -> k[B]`),
and can this homotopy coequalizer be equivalent to `k[C]` (even when `A` is free)?

Mathematical resolution formalized here for EVERY field `k`:
1. In `DGA_k`, the homotopy coequalizer of `(k[iota], 1) : k[A] => k[B]` is the
   homotopy pushout `k[B] ∐^L_{k[A]} k`. When `A = Z` (free on one generator `a`),
   replacing `k[Z] -> k` cofibrantly by freely adjoining a degree-1 generator `h`
   with `d h = a - 1` models `hocoeq(k[iota], 1)` by the universal free-attachment
   DGA `Q(k[B], a - 1) = k[B] ∐ k<h>` with `d h = a - 1`.
   - When `A = B = Z` and `C = 1`, this homotopy coequalizer `Q(k[Z], t - 1)` IS
     quasi-isomorphic to `k[1] = k` via the canonical augmentation `t^m |-> 1, h |-> 0`.
2. Even when `A = Z` is free and `0 -> Z -> Z x Z -> Z -> 0` is split exact, the
   homotopy coequalizer `Q(k[Z x Z], a - 1)` is NOT equivalent to `k[Z]` in `DGA_k`:
   - Its `H_0` is canonically isomorphic to `k[Z]` via `a^m b^n |-> t^n, h |-> 0`.
   - However, the degree-1 commutator `z = b*h - h*b` is a cycle (`d z = 0`) that is
     not a boundary (`forall y, d y != z`), so `H_1(Q) != 0` while `H_1(k[Z]) = 0`.
   - Consequently, no finite zig-zag of DGA quasi-isomorphisms connects `Q` and `k[Z]`.
-/

namespace OMA.S_mo_331236

/-- Self-contained axiomatization of a field. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A `k`-vector space (module over `k`). -/
structure KMod (k : FieldData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (k.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (k.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul k.one x = x

/-- Dependent transport along an equality of `Nat` indices. -/
def shiftN {C : Nat → Type} {m n : Nat} (h : m = n) (x : C m) : C n :=
  h ▸ x

/-- Sign action `(-1)^m · x` in a `k`-module. -/
def signN {k : FieldData} (M : KMod k) (m : Nat) (x : M.Carrier) : M.Carrier :=
  if m % 2 = 0 then x else M.neg x

/-- Non-negatively graded homological differential graded associative unital `k`-algebra. -/
structure DGA (k : FieldData) where
  mod : Nat → KMod k
  one : (mod 0).Carrier
  mul : ∀ {p q : Nat}, (mod p).Carrier → (mod q).Carrier → (mod (p + q)).Carrier
  d : ∀ (n : Nat), (mod (n + 1)).Carrier → (mod n).Carrier
  mul_add_left : ∀ {p q} (x₁ x₂ : (mod p).Carrier) (y : (mod q).Carrier),
    mul ((mod p).add x₁ x₂) y = (mod (p + q)).add (mul x₁ y) (mul x₂ y)
  mul_add_right : ∀ {p q} (x : (mod p).Carrier) (y₁ y₂ : (mod q).Carrier),
    mul x ((mod q).add y₁ y₂) = (mod (p + q)).add (mul x y₁) (mul x y₂)
  mul_smul_left : ∀ {p q} (c : k.Carrier) (x : (mod p).Carrier) (y : (mod q).Carrier),
    mul ((mod p).smul c x) y = (mod (p + q)).smul c (mul x y)
  mul_smul_right : ∀ {p q} (c : k.Carrier) (x : (mod p).Carrier) (y : (mod q).Carrier),
    mul x ((mod q).smul c y) = (mod (p + q)).smul c (mul x y)
  one_mul : ∀ {n} (x : (mod n).Carrier),
    shiftN (C := fun m => (mod m).Carrier) (Nat.zero_add n) (mul one x) = x
  mul_one : ∀ {n} (x : (mod n).Carrier),
    mul x one = x
  mul_assoc : ∀ {p q r} (x : (mod p).Carrier) (y : (mod q).Carrier) (z : (mod r).Carrier),
    shiftN (C := fun m => (mod m).Carrier) (Nat.add_assoc p q r) (mul (mul x y) z) =
      mul x (mul y z)
  d_add : ∀ n (x y : (mod (n + 1)).Carrier),
    d n ((mod (n + 1)).add x y) = (mod n).add (d n x) (d n y)
  d_smul : ∀ n (c : k.Carrier) (x : (mod (n + 1)).Carrier),
    d n ((mod (n + 1)).smul c x) = (mod n).smul c (d n x)
  d_sq : ∀ n (x : (mod (n + 2)).Carrier),
    d n (d (n + 1) x) = (mod n).zero
  d_mul_0_r : ∀ {q} (x : (mod 0).Carrier) (y : (mod (q + 1)).Carrier),
    d (0 + q) (@mul 0 (q + 1) x y) = @mul 0 q x (d q y)
  d_mul_l_0 : ∀ {p} (x : (mod (p + 1)).Carrier) (y : (mod 0).Carrier),
    d p (@mul (p + 1) 0 x y) = @mul p 0 (d p x) y
  d_mul_pos : ∀ {p q} (x : (mod (p + 1)).Carrier) (y : (mod (q + 1)).Carrier),
    d (p + q + 1)
      (shiftN (C := fun m => (mod m).Carrier)
        (congrArg (· + 1) (Nat.add_right_comm p 1 q))
        (@mul (p + 1) (q + 1) x y)) =
      (mod (p + q + 1)).add
        (@mul p (q + 1) (d p x) y)
        (signN (mod (p + q + 1)) (p + 1)
          (shiftN (C := fun m => (mod m).Carrier)
            (Nat.add_right_comm p 1 q)
            (@mul (p + 1) q x (d q y))))

/-- A morphism of differential graded algebras over `k`. -/
structure DgaHom {k : FieldData} (R S : DGA k) where
  toFun : ∀ n, (R.mod n).Carrier → (S.mod n).Carrier
  map_add : ∀ n x y, toFun n ((R.mod n).add x y) = (S.mod n).add (toFun n x) (toFun n y)
  map_smul : ∀ n c x, toFun n ((R.mod n).smul c x) = (S.mod n).smul c (toFun n x)
  map_one : toFun 0 R.one = S.one
  map_mul : ∀ {p q} (x : (R.mod p).Carrier) (y : (R.mod q).Carrier),
    toFun (p + q) (R.mul x y) = S.mul (toFun p x) (toFun q y)
  map_d : ∀ n (x : (R.mod (n + 1)).Carrier),
    toFun n (R.d n x) = S.d n (toFun (n + 1) x)

/-- Cycle predicate in degree `n` (every element in degree `0` is a cycle). -/
def IsCycle {k : FieldData} (R : DGA k) : ∀ n, (R.mod n).Carrier → Prop
  | 0, _ => True
  | n + 1, x => R.d n x = (R.mod n).zero

/-- Boundary predicate in degree `n`. -/
def IsBoundary {k : FieldData} (R : DGA k) (n : Nat) (x : (R.mod n).Carrier) : Prop :=
  ∃ y : (R.mod (n + 1)).Carrier, R.d n y = x

/-- Homology equivalence relation: `x` and `y` differ by a boundary. -/
def Homologous {k : FieldData} (R : DGA k) (n : Nat) (x y : (R.mod n).Carrier) : Prop :=
  IsBoundary R n ((R.mod n).add x ((R.mod n).neg y))

/-- A DGA morphism induces an isomorphism on `H_0`. -/
structure IsH0Iso {k : FieldData} {R S : DGA k} (f : DgaHom R S) : Prop where
  surj : ∀ y : (S.mod 0).Carrier, ∃ x : (R.mod 0).Carrier, Homologous S 0 (f.toFun 0 x) y
  inj : ∀ x : (R.mod 0).Carrier, IsBoundary S 0 (f.toFun 0 x) → IsBoundary R 0 x

/-- A DGA morphism is a quasi-isomorphism (induces a bijection on `H_n` for all `n`). -/
structure IsQuasiIso {k : FieldData} {R S : DGA k} (f : DgaHom R S) : Prop where
  surj : ∀ n (y : (S.mod n).Carrier), IsCycle S n y →
    ∃ x : (R.mod n).Carrier, IsCycle R n x ∧ Homologous S n (f.toFun n x) y
  inj : ∀ n (x : (R.mod n).Carrier), IsCycle R n x →
    IsBoundary S n (f.toFun n x) → IsBoundary R n x

/-- Equivalence of DGAs: finite zig-zag of quasi-isomorphisms. -/
inductive DgaEquiv {k : FieldData} : DGA k → DGA k → Prop where
  | refl (R : DGA k) : DgaEquiv R R
  | fwd {R S T : DGA k} (f : DgaHom R S) : IsQuasiIso f → DgaEquiv S T → DgaEquiv R T
  | bwd {R S T : DGA k} (f : DgaHom S R) : IsQuasiIso f → DgaEquiv S T → DgaEquiv R T

/-- Specification of the ground field `k` viewed as a DGA concentrated in degree `0`. -/
structure IsGroundFieldDga (k : FieldData) (K : DGA k) where
  deg0Equiv : (K.mod 0).Carrier ≃ k.Carrier
  deg0_zero : deg0Equiv (K.mod 0).zero = k.zero
  deg0_one : deg0Equiv K.one = k.one
  deg0_add : ∀ x y, deg0Equiv ((K.mod 0).add x y) = k.add (deg0Equiv x) (deg0Equiv y)
  deg0_smul : ∀ c x, deg0Equiv ((K.mod 0).smul c x) = k.mul c (deg0Equiv x)
  deg0_mul : ∀ x y, deg0Equiv (K.mul x y) = k.mul (deg0Equiv x) (deg0Equiv y)
  higher_trivial : ∀ n (x : (K.mod (n + 1)).Carrier), x = (K.mod (n + 1)).zero

/-- Specification of the group algebra `k[Z]` viewed as a DGA concentrated in degree `0`. -/
structure IsGroupAlgZ (k : FieldData) (R : DGA k) where
  basis : Int → (R.mod 0).Carrier
  coeff : (R.mod 0).Carrier → Int → k.Carrier
  basis_zero : basis 0 = R.one
  basis_mul : ∀ m n, R.mul (basis m) (basis n) = basis (m + n)
  coeff_add : ∀ x y m, coeff ((R.mod 0).add x y) m = k.add (coeff x m) (coeff y m)
  coeff_smul : ∀ c x m, coeff ((R.mod 0).smul c x) m = k.mul c (coeff x m)
  coeff_basis : ∀ m n, coeff (basis m) n = if m = n then k.one else k.zero
  coeff_inj : ∀ x y, (∀ m, coeff x m = coeff y m) → x = y
  higher_trivial : ∀ n (x : (R.mod (n + 1)).Carrier), x = (R.mod (n + 1)).zero

/-- Specification of the group algebra `k[Z x Z]` viewed as a DGA concentrated in degree `0`. -/
structure IsGroupAlgZ2 (k : FieldData) (R : DGA k) where
  basis : Int × Int → (R.mod 0).Carrier
  coeff : (R.mod 0).Carrier → Int × Int → k.Carrier
  basis_zero : basis (0, 0) = R.one
  basis_mul : ∀ p q, R.mul (basis p) (basis q) = basis (p.1 + q.1, p.2 + q.2)
  coeff_add : ∀ x y p, coeff ((R.mod 0).add x y) p = k.add (coeff x p) (coeff y p)
  coeff_smul : ∀ c x p, coeff ((R.mod 0).smul c x) p = k.mul c (coeff x p)
  coeff_basis : ∀ p q, coeff (basis p) q = if p = q then k.one else k.zero
  coeff_inj : ∀ x y, (∀ p, coeff x p = coeff y p) → x = y
  higher_trivial : ∀ n (x : (R.mod (n + 1)).Carrier), x = (R.mod (n + 1)).zero

/-- Universal property of freely adjoining a degree-1 generator `h` with `d h = a` to a DGA `R`.
    For `R = k[B]` and `a = iota(1) - 1`, this is the cofibrant homotopy pushout `k[B] ∐^L_{k[Z]} k`
    modeling the homotopy coequalizer of `(k[iota], 1) : k[Z] => k[B]` in `DGA_k`. -/
structure IsFreeAttach {k : FieldData} (R : DGA k) (a : (R.mod 0).Carrier) (Q : DGA k) where
  incl : DgaHom R Q
  genH : (Q.mod 1).Carrier
  d_genH : Q.d 0 genH = incl.toFun 0 a
  universal : ∀ (T : DGA k) (φ : DgaHom R T) (t₁ : (T.mod 1).Carrier),
    T.d 0 t₁ = φ.toFun 0 a →
    ∃ Φ : DgaHom Q T,
      (∀ n x, Φ.toFun n (incl.toFun n x) = φ.toFun n x) ∧
      Φ.toFun 1 genH = t₁ ∧
      (∀ Ψ : DgaHom Q T,
        (∀ n x, Ψ.toFun n (incl.toFun n x) = φ.toFun n x) →
        Ψ.toFun 1 genH = t₁ →
        ∀ n y, Ψ.toFun n y = Φ.toFun n y)

/-- Main theorem for MathOverflow 331236 over an arbitrary field `k`:
    1. Affirmative case (`0 -> Z -> Z -> 1 -> 0`): the homotopy coequalizer `Q_Z = k[Z] ∐ k<h>`
       (`d h = t - 1`) is quasi-isomorphic to `k[1] = k` via the canonical augmentation `ε`.
    2. Negative obstruction (`0 -> Z -> Z x Z -> Z -> 0`, with `A = Z` free and sequence split):
       the homotopy coequalizer `Q_{Z^2} = k[Z x Z] ∐ k<h>` (`d h = a - 1`) has `H_0 ≅ k[Z]`
       via the canonical projection `π`, yet its degree-1 commutator `z = b*h - h*b` is a
       non-bounding cycle (`d z = 0` and `forall y, d y != z`), so `H_1 != 0` and no zig-zag
       of DGA quasi-isomorphisms connects `Q_{Z^2}` and `k[Z]`. -/
theorem main :
    ∀ (k : FieldData),
      (∃ (R_Z K Q_Z : DGA k)
         (hR_Z : IsGroupAlgZ k R_Z)
         (hK : IsGroundFieldDga k K)
         (hQ_Z : IsFreeAttach R_Z ((R_Z.mod 0).add (hR_Z.basis 1) ((R_Z.mod 0).neg R_Z.one)) Q_Z)
         (ε : DgaHom Q_Z K),
         (∀ m, hK.deg0Equiv (ε.toFun 0 (hQ_Z.incl.toFun 0 (hR_Z.basis m))) = k.one) ∧
         ε.toFun 1 hQ_Z.genH = (K.mod 1).zero ∧
         IsQuasiIso ε ∧
         DgaEquiv Q_Z K) ∧
      (∃ (R_Z2 R_Z Q_Z2 : DGA k)
         (hR_Z2 : IsGroupAlgZ2 k R_Z2)
         (hR_Z : IsGroupAlgZ k R_Z)
         (hQ_Z2 : IsFreeAttach R_Z2
           ((R_Z2.mod 0).add (hR_Z2.basis (1, 0)) ((R_Z2.mod 0).neg R_Z2.one)) Q_Z2)
         (π : DgaHom Q_Z2 R_Z),
         (∀ m n, π.toFun 0 (hQ_Z2.incl.toFun 0 (hR_Z2.basis (m, n))) = hR_Z.basis n) ∧
         π.toFun 1 hQ_Z2.genH = (R_Z.mod 1).zero ∧
         IsH0Iso π ∧
         (let b := hQ_Z2.incl.toFun 0 (hR_Z2.basis (0, 1))
          let h := hQ_Z2.genH
          let z : (Q_Z2.mod 1).Carrier :=
            (Q_Z2.mod 1).add
              (shiftN (C := fun m => (Q_Z2.mod m).Carrier) (Nat.zero_add 1) (Q_Z2.mul b h))
              ((Q_Z2.mod 1).neg (Q_Z2.mul h b))
          Q_Z2.d 0 z = (Q_Z2.mod 0).zero ∧
          (∀ y : (Q_Z2.mod 2).Carrier, Q_Z2.d 1 y ≠ z)) ∧
         (DgaEquiv Q_Z2 R_Z → False)) := by
  sorry

end OMA.S_mo_331236
