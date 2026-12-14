import Mathlib.Init

/-!
# Covariant vs. Contravariant Dieudonné Modules (MO 507986)

Formalization of the explicit construction of the covariant Dieudonné module
via Dieudonné duality `M ↦ M^∨ = Hom_W(M, W)` and its comparison with the
contravariant Dieudonné module (Oort, Fontaine, Demazure):

Over the Witt ring `W = W(k)` of a perfect field `k` of characteristic `p > 0`
with Frobenius automorphism `σ : W ≃ W`:
1. **Explicit Dual Structure**: On `M^∨ = Hom_W(M, W)`, the semilinear operators
   `(F^∨ φ)(x) = σ(φ(V x))` and `(V^∨ φ)(x) = σ⁻¹(φ(F x))` make `M^∨` a
   Dieudonné module (`F^∨ ∘ V^∨ = p = V^∨ ∘ F^∨`).
2. **Contravariant Functoriality**: `M ↦ M^∨` is a contravariant functor on
   Dieudonné modules, turning the contravariant Dieudonné functor `D^*` into
   the covariant Dieudonné functor `D_*(G) = D^*(G)^∨` (matching `D^*(G^∨)`
   under Cartier duality).
3. **Direct-Sum Compatibility**: `(M₁ ⊕ M₂)^∨ ≅ M₁^∨ ⊕ M₂^∨` as Dieudonné
   modules (compatible with the unipotent / multiplicative decomposition).
4. **Reflexivity for Finite Free Modules**: For any finite free Dieudonné
   module `M` of rank `h`, the canonical evaluation map `M → (M^∨)^∨` is a
   Dieudonné module isomorphism.
5. **Slope / Newton-Polygon Law**: If a `p`-torsion-free Dieudonné module `M`
   is `F`-isoclinic of slope `r / s` (`0 ≤ r ≤ s`, `s > 0`), then `M` is
   `V`-isoclinic of slope `(s - r) / s`, while `M^∨` is `F`-isoclinic of
   complementary slope `(s - r) / s` and `V`-isoclinic of slope `r / s`.
-/

namespace OMA.S_mo_507986

/-- Iterate a function `f : α → α` `k` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- Ring of Witt vectors `W(k)` over a perfect field `k` of characteristic `p > 0`,
equipped with the prime `p`, `p`-torsion-freeness, and the Frobenius automorphism
`frob` with inverse `frobInv`. -/
structure WittRing where
  El : Type
  zero : El
  one : El
  p : El
  add : El → El → El
  neg : El → El
  mul : El → El → El
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_p_cancel : ∀ {a b}, mul p a = mul p b → a = b
  frob : El → El
  frobInv : El → El
  frob_frobInv : ∀ a, frob (frobInv a) = a
  frobInv_frob : ∀ a, frobInv (frob a) = a
  frob_zero : frob zero = zero
  frob_one : frob one = one
  frob_p : frob p = p
  frob_add : ∀ a b, frob (add a b) = add (frob a) (frob b)
  frob_mul : ∀ a b, frob (mul a b) = mul (frob a) (frob b)

/-- Power `a^k` in a `WittRing`. -/
def wPow (W : WittRing) (a : W.El) : Nat → W.El
  | 0 => W.one
  | k + 1 => W.mul a (wPow W a k)

/-- A Dieudonné module over `W`: a `W`-module with `σ`-semilinear `F` and
`σ⁻¹`-semilinear `V` satisfying `F ∘ V = p = V ∘ F`. -/
structure DieudonneMod (W : WittRing) where
  El : Type
  zero : El
  add : El → El → El
  neg : El → El
  smul : W.El → El → El
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (W.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (W.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul W.one x = x
  F : El → El
  V : El → El
  F_add : ∀ x y, F (add x y) = add (F x) (F y)
  F_smul : ∀ a x, F (smul a x) = smul (W.frob a) (F x)
  V_add : ∀ x y, V (add x y) = add (V x) (V y)
  V_smul : ∀ a x, V (smul a x) = smul (W.frobInv a) (V x)
  FV_eq : ∀ x, F (V x) = smul W.p x
  VF_eq : ∀ x, V (F x) = smul W.p x

/-- A `W`-linear functional `M → W` (element of `Hom_W(M, W)`). -/
structure WLinForm (W : WittRing) (M : DieudonneMod W) where
  toFun : M.El → W.El
  map_add : ∀ x y, toFun (M.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (M.smul a x) = W.mul a (toFun x)

/-- Morphism of Dieudonné modules: `W`-linear map commuting with `F` and `V`. -/
structure DieudonneHom (W : WittRing) (M N : DieudonneMod W) where
  toFun : M.El → N.El
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (M.smul a x) = N.smul a (toFun x)
  map_F : ∀ x, toFun (M.F x) = N.F (toFun x)
  map_V : ∀ x, toFun (M.V x) = N.V (toFun x)

/-- Isomorphism of Dieudonné modules. -/
structure DieudonneIso (W : WittRing) (M N : DieudonneMod W) where
  toHom : DieudonneHom W M N
  invHom : DieudonneHom W N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Direct sum `M₁ ⊕ M₂` of two Dieudonné modules. -/
def DirectSumMod (W : WittRing) (M1 M2 : DieudonneMod W) : DieudonneMod W where
  El := M1.El × M2.El
  zero := (M1.zero, M2.zero)
  add := fun x y => (M1.add x.1 y.1, M2.add x.2 y.2)
  neg := fun x => (M1.neg x.1, M2.neg x.2)
  smul := fun a x => (M1.smul a x.1, M2.smul a x.2)
  add_assoc := fun x y z => Prod.ext (M1.add_assoc x.1 y.1 z.1) (M2.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (M1.add_comm x.1 y.1) (M2.add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (M1.zero_add x.1) (M2.zero_add x.2)
  add_left_neg := fun x => Prod.ext (M1.add_left_neg x.1) (M2.add_left_neg x.2)
  smul_add := fun a x y => Prod.ext (M1.smul_add a x.1 y.1) (M2.smul_add a x.2 y.2)
  add_smul := fun a b x => Prod.ext (M1.add_smul a b x.1) (M2.add_smul a b x.2)
  mul_smul := fun a b x => Prod.ext (M1.mul_smul a b x.1) (M2.mul_smul a b x.2)
  one_smul := fun x => Prod.ext (M1.one_smul x.1) (M2.one_smul x.2)
  F := fun x => (M1.F x.1, M2.F x.2)
  V := fun x => (M1.V x.1, M2.V x.2)
  F_add := fun x y => Prod.ext (M1.F_add x.1 y.1) (M2.F_add x.2 y.2)
  F_smul := fun a x => Prod.ext (M1.F_smul a x.1) (M2.F_smul a x.2)
  V_add := fun x y => Prod.ext (M1.V_add x.1 y.1) (M2.V_add x.2 y.2)
  V_smul := fun a x => Prod.ext (M1.V_smul a x.1) (M2.V_smul a x.2)
  FV_eq := fun x => Prod.ext (M1.FV_eq x.1) (M2.FV_eq x.2)
  VF_eq := fun x => Prod.ext (M1.VF_eq x.1) (M2.VF_eq x.2)

/-- Finite sum in a Dieudonné module indexed by `Fin h`. -/
def modSum {W : WittRing} (M : DieudonneMod W) : {h : Nat} → (Fin h → M.El) → M.El
  | 0, _ => M.zero
  | _ + 1, f => M.add (modSum M (fun i => f i.castSucc)) (f (Fin.last _))

/-- Finite free `W`-module structure of rank `h` on `M`, given by a basis and
dual coordinate forms. -/
structure FiniteFreeBasis (W : WittRing) (M : DieudonneMod W) (h : Nat) where
  basis : Fin h → M.El
  coord : Fin h → WLinForm W M
  coord_basis : ∀ i j : Fin h, (coord i).toFun (basis j) = if i = j then W.one else W.zero
  repr : ∀ x : M.El, modSum M (fun i => M.smul ((coord i).toFun x) (basis i)) = x

/-- A Dieudonné module `M` is `p`-torsion-free if multiplication by `p` is injective. -/
def IsPTorsionFree (W : WittRing) (M : DieudonneMod W) : Prop :=
  ∀ {x y : M.El}, M.smul W.p x = M.smul W.p y → x = y

/-- `M` is `F`-isoclinic of slope `r / s` (`0 ≤ r ≤ s`, `s > 0`): `F^s = p^r · u`
for a `σ^s`-semilinear additive bijection `u : M → M`. -/
def IsFIsoclinic (W : WittRing) (M : DieudonneMod W) (r s : Nat) : Prop :=
  ∃ (u uInv : M.El → M.El),
    (∀ x, uInv (u x) = x) ∧
    (∀ x, u (uInv x) = x) ∧
    (∀ x y, u (M.add x y) = M.add (u x) (u y)) ∧
    (∀ a x, u (M.smul a x) = M.smul (iter W.frob s a) (u x)) ∧
    (∀ x, iter M.F s x = M.smul (wPow W W.p r) (u x))

/-- `M` is `V`-isoclinic of slope `r / s` (`0 ≤ r ≤ s`, `s > 0`): `V^s = p^r · v`
for a `σ⁻ˢ`-semilinear additive bijection `v : M → M`. -/
def IsVIsoclinic (W : WittRing) (M : DieudonneMod W) (r s : Nat) : Prop :=
  ∃ (v vInv : M.El → M.El),
    (∀ x, vInv (v x) = x) ∧
    (∀ x, v (vInv x) = x) ∧
    (∀ x y, v (M.add x y) = M.add (v x) (v y)) ∧
    (∀ a x, v (M.smul a x) = M.smul (iter W.frobInv s a) (v x)) ∧
    (∀ x, iter M.V s x = M.smul (wPow W W.p r) (v x))

/--
**Main Theorem (MO 507986 / Covariant vs. Contravariant Dieudonné Modules)**:
For every Witt ring `W`, there exist an explicit Dieudonné dual functor
`(dualMod, dualHom)` on Dieudonné modules whose carrier is `WLinForm W M`
(i.e. `Hom_W(M, W)`) with canonical operators `(F^∨ φ)(x) = σ(φ(V x))` and
`(V^∨ φ)(x) = σ⁻¹(φ(F x))`, satisfying:
1. **Explicit covariant-dual formulas** for `F^∨`, `V^∨`, and `dualHom` (`φ ↦ φ ∘ f`).
2. **Contravariant functoriality** (turning contravariant `D^*` into covariant `D_*`).
3. **Direct-sum compatibility**: `(M₁ ⊕ M₂)^∨ ≅ M₁^∨ ⊕ M₂^∨`.
4. **Reflexivity for finite free Dieudonné modules**: `M ≅ (M^∨)^∨`.
5. **Slope / Newton-polygon duality**: for any `p`-torsion-free `M` that is
   `F`-isoclinic of slope `r / s` (`r ≤ s`), `M` is `V`-isoclinic of slope `(s - r) / s`,
   while `M^∨` is `F`-isoclinic of complementary slope `(s - r) / s` and
   `V`-isoclinic of slope `r / s`.
-/
theorem main :
    ∀ (W : WittRing),
      ∃ (dualMod : DieudonneMod W → DieudonneMod W)
        (toForm : ∀ M, (dualMod M).El → WLinForm W M)
        (ofForm : ∀ M, WLinForm W M → (dualMod M).El)
        (dualHom : ∀ {M N : DieudonneMod W},
          DieudonneHom W M N → DieudonneHom W (dualMod N) (dualMod M)),
        (∀ M φ, toForm M (ofForm M φ) = φ) ∧
        (∀ M ψ, ofForm M (toForm M ψ) = ψ) ∧
        (∀ M φ x, (toForm M ((dualMod M).F (ofForm M φ))).toFun x = W.frob (φ.toFun (M.V x))) ∧
        (∀ M φ x, (toForm M ((dualMod M).V (ofForm M φ))).toFun x = W.frobInv (φ.toFun (M.F x))) ∧
        (∀ M N (f : DieudonneHom W M N) φ x,
          (toForm M ((dualHom f).toFun (ofForm N φ))).toFun x = φ.toFun (f.toFun x)) ∧
        (∀ M1 M2 : DieudonneMod W,
          Nonempty (DieudonneIso W (dualMod (DirectSumMod W M1 M2))
            (DirectSumMod W (dualMod M1) (dualMod M2)))) ∧
        (∀ (M : DieudonneMod W) (h : Nat),
          FiniteFreeBasis W M h → Nonempty (DieudonneIso W M (dualMod (dualMod M)))) ∧
        (∀ (M : DieudonneMod W) (r s : Nat), r ≤ s →
          IsPTorsionFree W M → IsFIsoclinic W M r s →
            IsVIsoclinic W M (s - r) s ∧
            IsFIsoclinic W (dualMod M) (s - r) s ∧
            IsVIsoclinic W (dualMod M) r s) := by
  sorry

end OMA.S_mo_507986
