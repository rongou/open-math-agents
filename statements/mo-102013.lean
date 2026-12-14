import Mathlib.Data.Int.Basic

/-!
# MathOverflow 102013: Is the Springer resolution a blow-up?

Given a complex semisimple Lie algebra `g` with nilpotent cone `N` and flag
variety `B`, the Springer resolution `mu : T*B -> N` is a projective birational
morphism, hence always a blow-up along some coherent ideal sheaf supported on
the singular locus of `N`.

For `g = sl_2`, where `N = { (x, y, z) | x^2 = y z }` in `A^3`, the Springer
resolution `T*P^1 = Tot(O_{P^1}(-2)) -> N` is explicitly isomorphic over `N` to
the blow-up `Bl_0(N)` at the origin `0`, via the Veronese conic `{X^2 = Y Z}`
in `P^2`. By contrast, for `g = sl_3`, the minimal nilpotent matrix `E_{13}` is
nonzero yet carries an entire `P^1`-family of distinct Springer flags, so
`T*B -> N` is NOT isomorphic over `N` to the blow-up at the origin `0` (it must
be blown up along a larger subscheme).

We formalize all four components over an arbitrary commutative ring:
1. The `sl_2` nilpotent cone `x^2 = y z` (`M^2 = 0 <-> x^2 = y z`), the two
   affine charts `U_0, U_1` of `T*P^1 = Tot(O_{P^1}(-2))`, the Springer
   incidence equations `M v = 0`, and the overlap cocycle `z = t^2 y`.
2. The exact chart-by-chart isomorphism `T*P^1 ~= Bl_0(N)` commuting with
   projection to `N`, the redundancy of the `X = 1` chart of `Bl_0(N)`, and
   the Veronese identification of the exceptional fiber `mu^{-1}(0) ~= P^1`.
3. Birationality of `mu : T*P^1 -> N`: unique preimages over the invertible
   `y`, `z`, and `x` loci (covering `N \ {0}` over any field).
4. The `sl_3` contrast (`E_{13} != 0` has distinct Springer flags while
   `Bl_0(N)` has a unique point over `E_{13}` whenever `1 != 0`), together with
   the algebraic universal property of blowing up a finitely generated ideal.
-/

namespace OMA.S_mo_102013

/-- A commutative ring with `1` (constructive data). -/
structure CommRingData where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A point `(x, y, z)` on the `sl_2` nilpotent cone `N = { x^2 = y z }`. -/
def OnNilpCone2 (C : CommRingData) (x y z : C.R) : Prop :=
  C.mul x x = C.mul y z

/-- The traceless `2 x 2` matrix `[[x, y], [-z, -x]]` in `sl_2(R)`. -/
def sl2Mat (C : CommRingData) (x y z : C.R) : Fin 2 → Fin 2 → C.R
  | ⟨0, _⟩, ⟨0, _⟩ => x
  | ⟨0, _⟩, ⟨1, _⟩ => y
  | ⟨1, _⟩, ⟨0, _⟩ => C.neg z
  | ⟨1, _⟩, ⟨1, _⟩ => C.neg x

/-- `2 x 2` matrix multiplication over `C`. -/
def mat2Mul (C : CommRingData) (A B : Fin 2 → Fin 2 → C.R) (i j : Fin 2) : C.R :=
  C.add (C.mul (A i 0) (B 0 j)) (C.mul (A i 1) (B 1 j))

/-- `2 x 2` matrix-vector product over `C`. -/
def mat2Vec (C : CommRingData) (A : Fin 2 → Fin 2 → C.R) (v : Fin 2 → C.R) (i : Fin 2) : C.R :=
  C.add (C.mul (A i 0) (v 0)) (C.mul (A i 1) (v 1))

/-- Projection `mu_0 : U_0 -> N` on chart `U_0` (`[1 : t]`) of `T*P^1`:
`(y, t) |-> (-y t, y, y t^2)`. -/
def springerProj0 (C : CommRingData) (y t : C.R) : C.R × C.R × C.R :=
  (C.neg (C.mul y t), y, C.mul y (C.mul t t))

/-- Projection `mu_1 : U_1 -> N` on chart `U_1` (`[s : 1]`) of `T*P^1`:
`(z, s) |-> (-z s, z s^2, z)`. -/
def springerProj1 (C : CommRingData) (z s : C.R) : C.R × C.R × C.R :=
  (C.neg (C.mul z s), C.mul z (C.mul s s), z)

/-- A point `((x, y, z), (X, Z))` on the `Y = 1` affine chart of `Bl_0(N)`:
`x = y X`, `z = y Z`, and the strict transform equation `X^2 = Z`. -/
def InBl0ChartY (C : CommRingData) (x y z X Z : C.R) : Prop :=
  x = C.mul y X ∧ z = C.mul y Z ∧ C.mul X X = Z

/-- A point `((x, y, z), (X, Y))` on the `Z = 1` affine chart of `Bl_0(N)`:
`x = z X`, `y = z Y`, and the strict transform equation `X^2 = Y`. -/
def InBl0ChartZ (C : CommRingData) (x y z X Y : C.R) : Prop :=
  x = C.mul z X ∧ y = C.mul z Y ∧ C.mul X X = Y

/-- A point `((x, y, z), (Y, Z))` on the `X = 1` affine chart of `Bl_0(N)`:
`y = x Y`, `z = x Z`, and the strict transform equation `Y Z = 1`. -/
def InBl0ChartX (C : CommRingData) (x y z Y Z : C.R) : Prop :=
  y = C.mul x Y ∧ z = C.mul x Z ∧ C.mul Y Z = C.one

/-- `3 x 3` matrix multiplication over `C`. -/
def mat3Mul (C : CommRingData) (A B : Fin 3 → Fin 3 → C.R) (i j : Fin 3) : C.R :=
  C.add (C.add (C.mul (A i 0) (B 0 j)) (C.mul (A i 1) (B 1 j))) (C.mul (A i 2) (B 2 j))

/-- `3 x 3` matrix-vector product over `C`. -/
def mat3Vec (C : CommRingData) (A : Fin 3 → Fin 3 → C.R) (v : Fin 3 → C.R) (i : Fin 3) : C.R :=
  C.add (C.add (C.mul (A i 0) (v 0)) (C.mul (A i 1) (v 1))) (C.mul (A i 2) (v 2))

/-- The minimal nilpotent matrix `E_{13}` in `sl_3(R)` (entry `(0, 2)` is `1`,
all other entries are `0`). -/
def sl3MinNilp (C : CommRingData) (i j : Fin 3) : C.R :=
  if i.val = 0 ∧ j.val = 2 then C.one else C.zero

/-- The line generator `v_1(a) = e_1 + a e_2 = (1, a, 0)` in `R^3`. -/
def sl3FlagLine (C : CommRingData) (a : C.R) : Fin 3 → C.R
  | ⟨0, _⟩ => C.one
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => C.zero

/-- `g` is a regular element (non-zerodivisor) in `C`. -/
def IsRegular (C : CommRingData) (g : C.R) : Prop :=
  ∀ u v : C.R, C.mul g u = C.mul g v → u = v

/--
Main theorem for MO 102013 (*Is the Springer resolution a blow-up?*):

For every commutative ring `C`:
1. **`sl_2` nilpotent cone & Springer resolution `T*P^1`**:
   - The traceless matrix `M = sl2Mat C x y z` satisfies `M^2 = 0 <-> x^2 = y z`
     (with `M_{00} + M_{11} = 0`).
   - Both charts `U_0` (`(y, t)`) and `U_1` (`(z, s)`) of `T*P^1` map into
     `N = {x^2 = y z}` and satisfy the Springer flag incidence equation
     `M [1, t]^T = 0` on `U_0` and `M [s, 1]^T = 0` on `U_1`.
   - On the overlap `s t = 1`, the `O_{P^1}(-2)` transition `z = y t^2` and its
     inverse `y = z s^2` are mutual inverses and preserve the projection to `N`.
2. **Exact isomorphism `T*P^1 ~= Bl_0(N)` over `N` for `sl_2`**:
   - On chart `U_0 <-> Bl_0(N)_{Y=1}`, the Veronese map `(y, t) |-> (mu_0(y, t), (-t, t^2))`
     and its inverse `((x, y, z), (X, Z)) |-> (y, -X)` are mutual inverses
     commuting with projection to `N`.
   - On chart `U_1 <-> Bl_0(N)_{Z=1}`, the Veronese map `(z, s) |-> (mu_1(z, s), (-s, s^2))`
     and its inverse `((x, y, z), (X, Y)) |-> (z, -X)` are mutual inverses
     commuting with projection to `N`.
   - Every point on the third chart `Bl_0(N)_{X=1}` automatically lies in both
     `Bl_0(N)_{Y=1}` and `Bl_0(N)_{Z=1}` (so the two `T*P^1` charts cover all
     of `Bl_0(N)`), and the exceptional fiber `mu^{-1}(0)` is `{y = 0}` on `U_0`
     and `{z = 0}` on `U_1`.
3. **Birationality over `N \ {0}`**:
   - Over any `(x, y, z) in N` with `y` invertible, there is a unique `(y', t)`
     in `U_0` projecting to `(x, y, z)`; with `z` invertible, a unique `(z', s)`
     in `U_1`; and with `x` invertible, both `y` and `z` are invertible and the
     two unique preimages agree on the overlap `U_0 ∩ U_1`.
4. **Higher-rank contrast (`sl_3`) & general blow-up universal property**:
   - In `sl_3(C)`, `N = E_{13}` has trace `0`, `N^2 = 0`, and whenever
     `1 != 0`, `N != 0`, yet for every `a in C` the flag
     `0 < span(v_1(a)) < span(e_1, e_2) < C^3` lies in the Springer fiber of `N`
     (`N v_1(a) = 0`, `N e_2 = 0`, `N e_3 = e_1 = v_1(a) - a e_2`), and distinct
     parameters `a != b` give distinct lines (`forall lam, v_1(a) != lam * v_1(b)`),
     so the Springer fiber over `E_{13} != 0` has at least two distinct flags
     (`a = 0` and `a = 1`), whereas `Bl_0(M_3)` has a unique point over `E_{13}`
     on the chart `Z_{0,2} = 1`.
   - General blow-up universal property: if an ideal `(f_0, ..., f_m)` pulls back
     along a ring map `phi` to a principal ideal generated by a regular element
     `g` (`phi(f_i) = g u_i`), then on any chart where `u_k` is invertible, the
     blow-up ratios `r_i = u_i u_k^{-1}` are uniquely determined by
     `r_i * phi(f_k) = phi(f_i)`.
-/
theorem main :
    ∀ (C : CommRingData),
      -- Part 1: `sl_2` nilpotent cone and Springer resolution `T*P^1`
      ((∀ x y z : C.R,
          C.add (sl2Mat C x y z 0 0) (sl2Mat C x y z 1 1) = C.zero ∧
          ((∀ i j : Fin 2, mat2Mul C (sl2Mat C x y z) (sl2Mat C x y z) i j = C.zero) ↔
            OnNilpCone2 C x y z)) ∧
       (∀ y t : C.R,
          let (x, y', z) := springerProj0 C y t
          OnNilpCone2 C x y' z ∧
          (∀ i : Fin 2, mat2Vec C (sl2Mat C x y' z) (fun j => if j.val = 0 then C.one else t) i = C.zero)) ∧
       (∀ z s : C.R,
          let (x, y, z') := springerProj1 C z s
          OnNilpCone2 C x y z' ∧
          (∀ i : Fin 2, mat2Vec C (sl2Mat C x y z') (fun j => if j.val = 0 then s else C.one) i = C.zero)) ∧
       (∀ y z s t : C.R, C.mul s t = C.one →
          ((z = C.mul y (C.mul t t) ↔ y = C.mul z (C.mul s s)) ∧
           (z = C.mul y (C.mul t t) → springerProj0 C y t = springerProj1 C z s)))) ∧
      -- Part 2: Exact isomorphism `T*P^1 ~= Bl_0(N)` over `N`
      ((∀ y t : C.R,
          let (x, y', z) := springerProj0 C y t
          InBl0ChartY C x y' z (C.neg t) (C.mul t t) ∧
          y' = y ∧ C.neg (C.neg t) = t) ∧
       (∀ x y z X Z : C.R, InBl0ChartY C x y z X Z →
          OnNilpCone2 C x y z ∧
          springerProj0 C y (C.neg X) = (x, y, z) ∧
          C.neg (C.neg X) = X ∧ C.mul (C.neg X) (C.neg X) = Z) ∧
       (∀ z s : C.R,
          let (x, y, z') := springerProj1 C z s
          InBl0ChartZ C x y z' (C.neg s) (C.mul s s) ∧
          z' = z ∧ C.neg (C.neg s) = s) ∧
       (∀ x y z X Y : C.R, InBl0ChartZ C x y z X Y →
          OnNilpCone2 C x y z ∧
          springerProj1 C z (C.neg X) = (x, y, z) ∧
          C.neg (C.neg X) = X ∧ C.mul (C.neg X) (C.neg X) = Y) ∧
       (∀ x y z Y Z : C.R, InBl0ChartX C x y z Y Z →
          OnNilpCone2 C x y z ∧
          InBl0ChartY C x y z Z (C.mul Z Z) ∧
          InBl0ChartZ C x y z Y (C.mul Y Y)) ∧
       (∀ y t : C.R, springerProj0 C y t = (C.zero, C.zero, C.zero) ↔ y = C.zero) ∧
       (∀ z s : C.R, springerProj1 C z s = (C.zero, C.zero, C.zero) ↔ z = C.zero)) ∧
      -- Part 3: Birationality of `mu : T*P^1 -> N` over `N \ {0}`
      ((∀ x y z yinv : C.R, OnNilpCone2 C x y z → C.mul y yinv = C.one →
          springerProj0 C y (C.neg (C.mul x yinv)) = (x, y, z) ∧
          (∀ y' t : C.R, springerProj0 C y' t = (x, y, z) →
            y' = y ∧ t = C.neg (C.mul x yinv))) ∧
       (∀ x y z zinv : C.R, OnNilpCone2 C x y z → C.mul z zinv = C.one →
          springerProj1 C z (C.neg (C.mul x zinv)) = (x, y, z) ∧
          (∀ z' s : C.R, springerProj1 C z' s = (x, y, z) →
            z' = z ∧ s = C.neg (C.mul x zinv))) ∧
       (∀ x y z xinv : C.R, OnNilpCone2 C x y z → C.mul x xinv = C.one →
          let yinv := C.mul z (C.mul xinv xinv)
          let zinv := C.mul y (C.mul xinv xinv)
          C.mul y yinv = C.one ∧ C.mul z zinv = C.one ∧
          C.mul (C.neg (C.mul x zinv)) (C.neg (C.mul x yinv)) = C.one ∧
          z = C.mul y (C.mul (C.neg (C.mul x yinv)) (C.neg (C.mul x yinv))))) ∧
      -- Part 4: `sl_3` contrast (not `Bl_0`) and general ideal blow-up universal property
      ((C.add (C.add (sl3MinNilp C 0 0) (sl3MinNilp C 1 1)) (sl3MinNilp C 2 2) = C.zero ∧
        (∀ i j : Fin 3, mat3Mul C (sl3MinNilp C) (sl3MinNilp C) i j = C.zero) ∧
        (∀ a : C.R,
          (∀ i : Fin 3, mat3Vec C (sl3MinNilp C) (sl3FlagLine C a) i = C.zero) ∧
          (∀ i : Fin 3, mat3Vec C (sl3MinNilp C) (fun j => if j.val = 1 then C.one else C.zero) i = C.zero) ∧
          (∀ i : Fin 3,
            mat3Vec C (sl3MinNilp C) (fun j => if j.val = 2 then C.one else C.zero) i =
            C.add (sl3FlagLine C a i) (C.neg (C.mul a (if i.val = 1 then C.one else C.zero))))) ∧
        (∀ a b : C.R, a ≠ b →
          ∀ lam : C.R, ¬ (∀ i : Fin 3, sl3FlagLine C a i = C.mul lam (sl3FlagLine C b i))) ∧
        (C.one ≠ C.zero →
          sl3MinNilp C 0 2 ≠ C.zero ∧
          (∀ lam : C.R, ¬ (∀ i : Fin 3, sl3FlagLine C C.zero i = C.mul lam (sl3FlagLine C C.one i))) ∧
          (∀ Z : Fin 3 → Fin 3 → C.R,
            (∀ i j : Fin 3, sl3MinNilp C i j = C.mul (sl3MinNilp C 0 2) (Z i j)) →
            ∀ i j : Fin 3, Z i j = sl3MinNilp C i j))) ∧
       (∀ (S : CommRingData) (m : Nat) (k : Fin m) (g uinv : S.R) (phi_f u : Fin m → S.R),
          IsRegular S g →
          (∀ i : Fin m, phi_f i = S.mul g (u i)) →
          S.mul (u k) uinv = S.one →
          (∀ i : Fin m, S.mul (S.mul (u i) uinv) (phi_f k) = phi_f i) ∧
          (∀ r : Fin m → S.R,
            (∀ i : Fin m, S.mul (r i) (phi_f k) = phi_f i) →
            ∀ i : Fin m, r i = S.mul (u i) uinv))) := by
  sorry

end OMA.S_mo_102013
