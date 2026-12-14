import Mathlib.Logic.Basic

/-!
# MO-468373: Vanishing differential of Brown–Gersten–Quillen spectral sequence

Formalizes the vanishing of the Brown–Gersten–Quillen (BGQ) differential
`d_2 : E_2^{0,-1}(X) → E_2^{2,-2}(X)` and the resulting computation of the
diagonal infinity-page terms `E_∞^{2,-2}(X) ≅ E_2^{2,-2}(X)` and
`E_∞^{3,-3}(X) = 0` for an affine simplicial toric 3-fold `X = Spec k[S_σ]`:

1. **Sharpness and constant units of `k[S_σ]`**: For any full-dimensional
   simplicial cone `σ = Cone(v_1, v_2, v_3) ⊂ ℝ³` (`det(v_1, v_2, v_3) ≠ 0`),
   the dual lattice monoid `S_σ = σ^∨ ∩ ℤ³` is sharp (`m, -m ∈ S_σ → m = 0`),
   and over any integral domain `k`, every unit of the monoid algebra `k[S_σ]`
   is a constant unit in `kˣ`.
2. **Vanishing of `d_2 : E_2^{0,-1}(X) → E_2^{2,-2}(X)`**: By functoriality
   of the BGQ spectral sequence along the structure morphism `X → Spec k`,
   surjectivity of `kˣ = E_2^{0,-1}(Spec k) → E_2^{0,-1}(X) = O_X(X)ˣ`
   together with `E_2^{2,-2}(Spec k) = 0` forces `d_2^{0,-1}(X) = 0`.
3. **Degeneration of `E_∞^{2,-2}` and `E_∞^{3,-3}` on a 3-fold strip**: In any
   cohomological spectral sequence supported in `0 ≤ p ≤ 3`, vanishing of
   `d_2^{0,-1}` implies `E_r^{2,-2} ≅ E_2^{2,-2}` for every `r ≥ 2` (so
   `E_∞^{2,-2} ≅ E_2^{2,-2}`), and vanishing of `E_2^{3,-3}` (matching
   `A^3(X) = A_0(X) = 0` for an affine toric 3-fold) implies `E_r^{3,-3} = 0`
   for every `r ≥ 2`.
-/

namespace OMA.S_mo_468373

/-- A lattice vector in `ℤ³`. -/
abbrev Vec3 := Int × Int × Int

/-- Componentwise subtraction on `ℤ³`. -/
def vecSub (u v : Vec3) : Vec3 :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

/-- Componentwise negation on `ℤ³`. -/
def vecNeg (u : Vec3) : Vec3 :=
  (-u.1, -u.2.1, -u.2.2)

/-- Dot product on `ℤ³`. -/
def dot3 (u v : Vec3) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Determinant of the `3 × 3` integer matrix with rows `v1, v2, v3`. -/
def det3 (v1 v2 v3 : Vec3) : Int :=
  v1.1 * (v2.2.1 * v3.2.2 - v2.2.2 * v3.2.1) -
  v1.2.1 * (v2.1 * v3.2.2 - v2.2.2 * v3.1) +
  v1.2.2 * (v2.1 * v3.2.1 - v2.2.1 * v3.1)

/-- Membership in the dual cone monoid `S_σ = σ^∨ ∩ ℤ³` of `Cone(v1, v2, v3)`. -/
def inDualCone (v1 v2 v3 m : Vec3) : Prop :=
  0 ≤ dot3 m v1 ∧ 0 ≤ dot3 m v2 ∧ 0 ≤ dot3 m v3

/-- Duplicate-free list predicate. -/
def NoDup : List Vec3 → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- A commutative integral domain (commutative ring with `0 ≠ 1` and no zero
divisors). -/
structure IntDomain where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

/-- An element of the toric monoid algebra `D[S_σ]`, represented by its
coefficient function and exact finite support list inside `S_σ`. -/
structure MonoidAlgElem (D : IntDomain) (v1 v2 v3 : Vec3) where
  coeff : Vec3 → D.Carrier
  supp : List Vec3
  supp_nodup : NoDup supp
  supp_cone : ∀ m, m ∈ supp → inDualCone v1 v2 v3 m
  supp_nonzero : ∀ m, m ∈ supp → coeff m ≠ D.zero
  supp_zero : ∀ m, m ∉ supp → coeff m = D.zero

/-- Finite sum over a list in `D`. -/
def sumList (D : IntDomain) (h : Vec3 → D.Carrier) : List Vec3 → D.Carrier
  | [] => D.zero
  | x :: xs => D.add (h x) (sumList D h xs)

/-- Cauchy convolution coefficient `(f * g)_m` in `D[S_σ]`. -/
def mulCoeff {D : IntDomain} {v1 v2 v3 : Vec3}
    (f g : MonoidAlgElem D v1 v2 v3) (m : Vec3) : D.Carrier :=
  sumList D (fun x => D.mul (f.coeff x) (g.coeff (vecSub m x))) f.supp

/-- An abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (G H : AbGroup) where
  toFun : G.Carrier → H.Carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)

/-- Bijective group homomorphism witnessing an isomorphism `G ≅ H`. -/
def AbIso (G H : AbGroup) : Prop :=
  ∃ φ : AbHom G H,
    (∀ x y, φ.toFun x = φ.toFun y → x = y) ∧
    (∀ y, ∃ x, φ.toFun x = y)

/-- A cohomological spectral sequence `(E_r^{p,q}, d_r)` starting at page `r = 2`,
where `d_r : E_r^{p,q} → E_r^{p+r, q-r+1}` satisfies `d_r ∘ d_r = 0` and
`E_{r+1}^{p,q}` is the homology `ker(d_r^{p,q}) / im(d_r^{p-r, q+r-1})`. -/
structure CoHomSS where
  E : Nat → Int → Int → AbGroup
  d : ∀ (r : Nat) (p q : Int), AbHom (E r p q) (E r (p + r) (q - r + 1))
  d_sq : ∀ (r : Nat) (p q : Int) (x : (E r (p - r) (q + r - 1)).Carrier),
    (d r p q).toFun (cast (congrArg AbGroup.Carrier
      (congr (congrArg (E r) (Int.sub_add_cancel p r))
        (by omega)))
      ((d r (p - r) (q + r - 1)).toFun x)) = (E r (p + r) (q - r + 1)).zero
  proj : ∀ (r : Nat) (p q : Int),
    { x : (E r p q).Carrier // (d r p q).toFun x = (E r (p + r) (q - r + 1)).zero } →
    (E (r + 1) p q).Carrier
  proj_zero : ∀ (r : Nat) (p q : Int),
    proj r p q ⟨(E r p q).zero, (d r p q).map_zero⟩ = (E (r + 1) p q).zero
  proj_add : ∀ (r : Nat) (p q : Int) (x y : (E r p q).Carrier)
    (hx : (d r p q).toFun x = (E r (p + r) (q - r + 1)).zero)
    (hy : (d r p q).toFun y = (E r (p + r) (q - r + 1)).zero),
    proj r p q ⟨(E r p q).add x y, by rw [(d r p q).map_add, hx, hy, (E r (p + r) (q - r + 1)).zero_add]⟩ =
      (E (r + 1) p q).add (proj r p q ⟨x, hx⟩) (proj r p q ⟨y, hy⟩)
  proj_surj : ∀ (r : Nat) (p q : Int) (z : (E (r + 1) p q).Carrier),
    ∃ (x : (E r p q).Carrier) (hx : (d r p q).toFun x = (E r (p + r) (q - r + 1)).zero),
      proj r p q ⟨x, hx⟩ = z
  proj_ker : ∀ (r : Nat) (p q : Int) (x : (E r p q).Carrier)
    (hx : (d r p q).toFun x = (E r (p + r) (q - r + 1)).zero),
    proj r p q ⟨x, hx⟩ = (E (r + 1) p q).zero →
      ∃ y : (E r (p - r) (q + r - 1)).Carrier,
        cast (congrArg AbGroup.Carrier
          (congr (congrArg (E r) (Int.sub_add_cancel p r))
            (by omega)))
          ((d r (p - r) (q + r - 1)).toFun y) = x

/-- A morphism of cohomological spectral sequences commuting with differentials. -/
structure CoHomSSHom (S T : CoHomSS) where
  map : ∀ (r : Nat) (p q : Int), AbHom (S.E r p q) (T.E r p q)
  comm_d : ∀ (r : Nat) (p q : Int) (x : (S.E r p q).Carrier),
    (T.d r p q).toFun ((map r p q).toFun x) =
      (map r (p + r) (q - r + 1)).toFun ((S.d r p q).toFun x)

/-- Main theorem (MO-468373):
1. (Sharpness & constant units for affine simplicial toric 3-folds) For any
   full-dimensional simplicial cone `Cone(v1, v2, v3)` (`det3 v1 v2 v3 ≠ 0`),
   the dual monoid `S_σ = σ^∨ ∩ ℤ³` is sharp, and over any integral domain `D`,
   every unit `f` of the monoid algebra `D[S_σ]` (`f * g = 1`) is a constant
   unit (`f_m = 0` for all `m ≠ 0`, and `f_0 * g_0 = 1`).
2. (Vanishing of `d_2 : E_2^{0,-1}(X) → E_2^{2,-2}(X)`) For any morphism of
   cohomological spectral sequences `Φ : S_base → S_X` that is surjective on
   `E_2^{0,-1}` with `E_{base, 2}^{2,-2} = 0`, the differential
   `d_2^{0,-1} : E_{X, 2}^{0,-1} → E_{X, 2}^{2,-2}` is identically zero.
3. (Degeneration of `E_∞^{2,-2}` and `E_∞^{3,-3}` on a 3-fold strip `0 ≤ p ≤ 3`)
   For any cohomological spectral sequence `S` supported in `0 ≤ p ≤ 3`:
   (a) if `d_2^{0,-1} = 0`, then `E_2^{2,-2} ≅ E_r^{2,-2}` for every `r ≥ 2`;
   (b) if `E_2^{3,-3} = 0`, then `E_r^{3,-3} = 0` for every `r ≥ 2`. -/
theorem main :
    (∀ (v1 v2 v3 : Vec3), det3 v1 v2 v3 ≠ 0 →
      (∀ m, inDualCone v1 v2 v3 m → inDualCone v1 v2 v3 (vecNeg m) → m = (0, 0, 0)) ∧
      (∀ (D : IntDomain) (f g : MonoidAlgElem D v1 v2 v3),
        (∀ m, mulCoeff f g m = if m = (0, 0, 0) then D.one else D.zero) →
        (∀ m, m ≠ (0, 0, 0) → f.coeff m = D.zero) ∧
        D.mul (f.coeff (0, 0, 0)) (g.coeff (0, 0, 0)) = D.one)) ∧
    (∀ (Sbase SX : CoHomSS) (Φ : CoHomSSHom Sbase SX),
      (∀ x : (SX.E 2 0 (-1)).Carrier, ∃ y : (Sbase.E 2 0 (-1)).Carrier,
        (Φ.map 2 0 (-1)).toFun y = x) →
      (∀ z : (Sbase.E 2 2 (-2)).Carrier, z = (Sbase.E 2 2 (-2)).zero) →
      ∀ x : (SX.E 2 0 (-1)).Carrier, (SX.d 2 0 (-1)).toFun x = (SX.E 2 2 (-2)).zero) ∧
    (∀ (S : CoHomSS),
      (∀ (r : Nat) (p q : Int), (p < 0 ∨ p > 3) → ∀ x : (S.E r p q).Carrier, x = (S.E r p q).zero) →
      ((∀ x : (S.E 2 0 (-1)).Carrier, (S.d 2 0 (-1)).toFun x = (S.E 2 2 (-2)).zero) →
        ∀ r : Nat, 2 ≤ r → AbIso (S.E 2 2 (-2)) (S.E r 2 (-2))) ∧
      ((∀ x : (S.E 2 3 (-3)).Carrier, x = (S.E 2 3 (-3)).zero) →
        ∀ r : Nat, 2 ≤ r → ∀ x : (S.E r 3 (-3)).Carrier, x = (S.E r 3 (-3)).zero)) := by
  sorry

end OMA.S_mo_468373
