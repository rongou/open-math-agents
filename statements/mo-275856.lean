import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 275856: Ext^2(O, omega) as a higher extension on P^1 x P^1

Over an arbitrary field `K`, consider `X = P^1_K x P^1_K` covered by its standard
four-chart affine open cover `{U_00, U_10, U_01, U_11}` (and all overlaps), with
line bundles `O_X(a, b)` realized concretely via Laurent polynomial sections.

Splicing the two pulled-back Koszul/Euler short exact sequences on the two `P^1`
factors in the two possible orders yields two Yoneda 2-extensions in
`Ext^2(O_X, O_X(-2, -2))`:
- `E1 : 0 -> O(-2,-2) -> O(-2,-1)^2 -> O(-1,0)^2 -> O(0,0) -> 0`
- `E2 : 0 -> O(-2,-2) -> O(-1,-2)^2 -> O(0,-1)^2 -> O(0,0) -> 0`

We formalize the complete answer:
1. There are no nonzero `O_X`-module homomorphisms between `O(-2,-1)` and `O(-1,-2)`
   in either direction, and consequently no direct morphism of 2-extensions
   `E1 -> E2` or `E2 -> E1`.
2. There is an explicit middle 2-extension `Emid` with middle terms
   `O(-1,-2)^2 + O(-2,-1)^2` and `O(-1,-1)^4` admitting direct morphisms of
   2-extensions `Emid -> -E1` and `Emid -> E2`, showing `[E2] = -[E1]` in
   Yoneda `Ext^2`.
3. `E1` and `E2` represent the same Yoneda extension class in `Ext^2(O_X, O(-2,-2))`
   if and only if `(2 : K) = 0` (characteristic 2).
4. Over every field `K`, both `E1` and `E2` are nontrivial in `Ext^2`: neither is
   Yoneda-equivalent to any 2-extension whose middle differential vanishes.
-/

namespace OMA.S_mo_275856

/-- Standard affine open cover of `P^1` (two affine charts and their overlap). -/
inductive Open1 : Type
  | u0
  | u1
  | u01
  deriving DecidableEq

/-- Inclusion of affine opens on `P^1`: `SubOpen1 U V` means `V ⊆ U`. -/
def SubOpen1 (U V : Open1) : Prop :=
  U = V ∨ V = .u01

/-- Product affine opens on `X = P^1 x P^1` (4 charts, 4 pairwise overlaps, 1 quadruple overlap). -/
abbrev OpenX : Type := Open1 × Open1

/-- Inclusion of product affine opens on `X = P^1 x P^1`. -/
def SubOpen (U V : OpenX) : Prop :=
  SubOpen1 U.1 V.1 ∧ SubOpen1 U.2 V.2

/-- Laurent polynomials in two variables `u = x_1/x_0`, `v = y_1/y_0` over `K`. -/
structure LaurentPoly (K : Type) [Field K] : Type where
  coeff : Int → Int → K
  has_bound : ∃ B : Nat, ∀ p q : Int, (Int.natAbs p > B ∨ Int.natAbs q > B) → coeff p q = 0

/-- Degree bound for sections of `O_{P^1}(a)` on an open of `P^1`. -/
def inOpen1 (a : Int) : Open1 → Int → Prop
  | .u0, p => 0 ≤ p
  | .u1, p => p ≤ a
  | .u01, _ => True

/-- Support condition for a Laurent polynomial to define a section of `O_X(a, b)` on `U`. -/
def InLineBundle {K : Type} [Field K] (a b : Int) (U : OpenX) (f : LaurentPoly K) : Prop :=
  ∀ p q : Int, f.coeff p q ≠ 0 → inOpen1 a U.1 p ∧ inOpen1 b U.2 q

/-- Quasi-coherent `O_X`-modules on the standard affine cover of `X = P^1_K x P^1_K`. -/
structure QcohSheaf (K : Type) [Field K] : Type 1 where
  sec : OpenX → Type
  zero : ∀ U, sec U
  add : ∀ U, sec U → sec U → sec U
  neg : ∀ U, sec U → sec U
  smul : ∀ U, K → sec U → sec U
  add_assoc : ∀ U (x y z : sec U), add U (add U x y) z = add U x (add U y z)
  zero_add : ∀ U (x : sec U), add U (zero U) x = x
  add_left_neg : ∀ U (x : sec U), add U (neg U x) x = zero U
  add_comm : ∀ U (x y : sec U), add U x y = add U y x
  one_smul : ∀ U (x : sec U), smul U 1 x = x
  mul_smul : ∀ U (r s : K) (x : sec U), smul U (r * s) x = smul U r (smul U s x)
  smul_add : ∀ U (r : K) (x y : sec U), smul U r (add U x y) = add U (smul U r x) (smul U r y)
  add_smul : ∀ U (r s : K) (x : sec U), smul U (r + s) x = add U (smul U r x) (smul U s x)
  actU : ∀ {U : OpenX}, U.1 ≠ .u1 → sec U → sec U
  actUInv : ∀ {U : OpenX}, U.1 ≠ .u0 → sec U → sec U
  actV : ∀ {U : OpenX}, U.2 ≠ .u1 → sec U → sec U
  actVInv : ∀ {U : OpenX}, U.2 ≠ .u0 → sec U → sec U
  actU_add : ∀ {U : OpenX} (h : U.1 ≠ .u1) x y, actU h (add U x y) = add U (actU h x) (actU h y)
  actU_smul : ∀ {U : OpenX} (h : U.1 ≠ .u1) r x, actU h (smul U r x) = smul U r (actU h x)
  actUInv_add : ∀ {U : OpenX} (h : U.1 ≠ .u0) x y, actUInv h (add U x y) = add U (actUInv h x) (actUInv h y)
  actUInv_smul : ∀ {U : OpenX} (h : U.1 ≠ .u0) r x, actUInv h (smul U r x) = smul U r (actUInv h x)
  actV_add : ∀ {U : OpenX} (h : U.2 ≠ .u1) x y, actV h (add U x y) = add U (actV h x) (actV h y)
  actV_smul : ∀ {U : OpenX} (h : U.2 ≠ .u1) r x, actV h (smul U r x) = smul U r (actV h x)
  actVInv_add : ∀ {U : OpenX} (h : U.2 ≠ .u0) x y, actVInv h (add U x y) = add U (actVInv h x) (actVInv h y)
  actVInv_smul : ∀ {U : OpenX} (h : U.2 ≠ .u0) r x, actVInv h (smul U r x) = smul U r (actVInv h x)
  actU_actUInv : ∀ {U : OpenX} (h1 : U.1 ≠ .u1) (h0 : U.1 ≠ .u0) x, actU h1 (actUInv h0 x) = x
  actUInv_actU : ∀ {U : OpenX} (h0 : U.1 ≠ .u0) (h1 : U.1 ≠ .u1) x, actUInv h0 (actU h1 x) = x
  actV_actVInv : ∀ {U : OpenX} (h1 : U.2 ≠ .u1) (h0 : U.2 ≠ .u0) x, actV h1 (actVInv h0 x) = x
  actVInv_actV : ∀ {U : OpenX} (h0 : U.2 ≠ .u0) (h1 : U.2 ≠ .u1) x, actVInv h0 (actV h1 x) = x
  actU_actV : ∀ {U : OpenX} (hu : U.1 ≠ .u1) (hv : U.2 ≠ .u1) x, actU hu (actV hv x) = actV hv (actU hu x)
  actU_actVInv : ∀ {U : OpenX} (hu : U.1 ≠ .u1) (hv : U.2 ≠ .u0) x, actU hu (actVInv hv x) = actVInv hv (actU hu x)
  actUInv_actV : ∀ {U : OpenX} (hu : U.1 ≠ .u0) (hv : U.2 ≠ .u1) x, actUInv hu (actV hv x) = actV hv (actUInv hu x)
  actUInv_actVInv : ∀ {U : OpenX} (hu : U.1 ≠ .u0) (hv : U.2 ≠ .u0) x, actUInv hu (actVInv hv x) = actVInv hv (actUInv hu x)
  res : ∀ {U V : OpenX}, SubOpen U V → sec U → sec V
  res_id : ∀ U (h : SubOpen U U) x, res h x = x
  res_comp : ∀ {U V W : OpenX} (h1 : SubOpen U V) (h2 : SubOpen V W) (h3 : SubOpen U W) x,
    res h2 (res h1 x) = res h3 x
  res_add : ∀ {U V : OpenX} (h : SubOpen U V) x y, res h (add U x y) = add V (res h x) (res h y)
  res_smul : ∀ {U V : OpenX} (h : SubOpen U V) r x, res h (smul U r x) = smul V r (res h x)
  res_actU : ∀ {U V : OpenX} (h : SubOpen U V) (hU : U.1 ≠ .u1) (hV : V.1 ≠ .u1) x,
    res h (actU hU x) = actU hV (res h x)
  res_actUInv : ∀ {U V : OpenX} (h : SubOpen U V) (hU : U.1 ≠ .u0) (hV : V.1 ≠ .u0) x,
    res h (actUInv hU x) = actUInv hV (res h x)
  res_actV : ∀ {U V : OpenX} (h : SubOpen U V) (hU : U.2 ≠ .u1) (hV : V.2 ≠ .u1) x,
    res h (actV hU x) = actV hV (res h x)
  res_actVInv : ∀ {U V : OpenX} (h : SubOpen U V) (hU : U.2 ≠ .u0) (hV : V.2 ≠ .u0) x,
    res h (actVInv hU x) = actVInv hV (res h x)

/-- Morphism of `O_X`-modules on `X = P^1_K x P^1_K`. -/
structure SheafHom {K : Type} [Field K] (F G : QcohSheaf K) : Type where
  app : ∀ U, F.sec U → G.sec U
  app_add : ∀ U x y, app U (F.add U x y) = G.add U (app U x) (app U y)
  app_smul : ∀ U r x, app U (F.smul U r x) = G.smul U r (app U x)
  app_actU : ∀ {U : OpenX} (h : U.1 ≠ .u1) x, app U (F.actU h x) = G.actU h (app U x)
  app_actUInv : ∀ {U : OpenX} (h : U.1 ≠ .u0) x, app U (F.actUInv h x) = G.actUInv h (app U x)
  app_actV : ∀ {U : OpenX} (h : U.2 ≠ .u1) x, app U (F.actV h x) = G.actV h (app U x)
  app_actVInv : ∀ {U : OpenX} (h : U.2 ≠ .u0) x, app U (F.actVInv h x) = G.actVInv h (app U x)
  app_res : ∀ {U V : OpenX} (h : SubOpen U V) x, app V (F.res h x) = G.res h (app U x)

/-- Laurent polynomial multiplication by `u` (shifts first exponent by `+1`). -/
def shiftUCoeff {K : Type} [Field K] (f : LaurentPoly K) : LaurentPoly K where
  coeff p q := f.coeff (p - 1) q
  has_bound := by
    rcases f.has_bound with ⟨B, hB⟩
    refine ⟨B + 1, fun p q hpq => hB (p - 1) q ?_⟩
    rcases hpq with hp | hq
    · left; omega
    · right; omega

/-- Laurent polynomial multiplication by `u^{-1}` (shifts first exponent by `-1`). -/
def shiftUInvCoeff {K : Type} [Field K] (f : LaurentPoly K) : LaurentPoly K where
  coeff p q := f.coeff (p + 1) q
  has_bound := by
    rcases f.has_bound with ⟨B, hB⟩
    refine ⟨B + 1, fun p q hpq => hB (p + 1) q ?_⟩
    rcases hpq with hp | hq
    · left; omega
    · right; omega

/-- Laurent polynomial multiplication by `v` (shifts second exponent by `+1`). -/
def shiftVCoeff {K : Type} [Field K] (f : LaurentPoly K) : LaurentPoly K where
  coeff p q := f.coeff p (q - 1)
  has_bound := by
    rcases f.has_bound with ⟨B, hB⟩
    refine ⟨B + 1, fun p q hpq => hB p (q - 1) ?_⟩
    rcases hpq with hp | hq
    · left; omega
    · right; omega

/-- Laurent polynomial multiplication by `v^{-1}` (shifts second exponent by `-1`). -/
def shiftVInvCoeff {K : Type} [Field K] (f : LaurentPoly K) : LaurentPoly K where
  coeff p q := f.coeff p (q + 1)
  has_bound := by
    rcases f.has_bound with ⟨B, hB⟩
    refine ⟨B + 1, fun p q hpq => hB p (q + 1) ?_⟩
    rcases hpq with hp | hq
    · left; omega
    · right; omega

/-- Line bundle `O_X(a, b)` on `X = P^1_K x P^1_K`. -/
def lineBundle {K : Type} [Field K] (a b : Int) : QcohSheaf K where
  sec U := { f : LaurentPoly K // InLineBundle a b U f }
  zero U := ⟨⟨fun _ _ => 0, ⟨0, fun _ _ _ => rfl⟩⟩, fun _ _ h => absurd rfl h⟩
  add U f g :=
    ⟨⟨fun p q => f.1.coeff p q + g.1.coeff p q, by
        rcases f.1.has_bound with ⟨Bf, hBf⟩
        rcases g.1.has_bound with ⟨Bg, hBg⟩
        refine ⟨Bf + Bg, fun p q hpq => ?_⟩
        have hf : f.1.coeff p q = 0 := hBf p q (by omega)
        have hg : g.1.coeff p q = 0 := hBg p q (by omega)
        rw [hf, hg, add_zero]⟩,
      fun p q hne => by
        by_cases hf : f.1.coeff p q = 0
        · dsimp only at hne; rw [hf, zero_add] at hne; exact g.2 p q hne
        · exact f.2 p q hf⟩
  neg U f :=
    ⟨⟨fun p q => -f.1.coeff p q, by
        rcases f.1.has_bound with ⟨B, hB⟩
        exact ⟨B, fun p q hpq => by rw [hB p q hpq, neg_zero]⟩⟩,
      fun p q hne => f.2 p q (fun h0 => hne (by dsimp only; rw [h0, neg_zero]))⟩
  smul U r f :=
    ⟨⟨fun p q => r * f.1.coeff p q, by
        rcases f.1.has_bound with ⟨B, hB⟩
        exact ⟨B, fun p q hpq => by rw [hB p q hpq, mul_zero]⟩⟩,
      fun p q hne => f.2 p q (fun h0 => hne (by dsimp only; rw [h0, mul_zero]))⟩
  add_assoc _ x y z := Subtype.ext (by
    cases x with | mk fx _ => cases y with | mk fy _ => cases z with | mk fz _ =>
    cases fx; cases fy; cases fz; congr; funext p q; exact add_assoc _ _ _)
  zero_add _ x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; congr; funext p q; exact zero_add _)
  add_left_neg _ x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; congr; funext p q; exact neg_add_cancel _)
  add_comm _ x y := Subtype.ext (by
    cases x with | mk fx _ => cases y with | mk fy _ =>
    cases fx; cases fy; congr; funext p q; exact add_comm _ _)
  one_smul _ x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; congr; funext p q; exact one_mul _)
  mul_smul _ r s x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; congr; funext p q; exact mul_assoc _ _ _)
  smul_add _ r x y := Subtype.ext (by
    cases x with | mk fx _ => cases y with | mk fy _ =>
    cases fx; cases fy; congr; funext p q; exact mul_add _ _ _)
  add_smul _ r s x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; congr; funext p q; exact add_mul _ _ _)
  actU {U} hU f :=
    ⟨shiftUCoeff f.1, fun p q hne => by
      have ⟨h1, h2⟩ := f.2 (p - 1) q hne
      refine ⟨?_, h2⟩
      cases hU1 : U.1 with
      | u0 => rw [hU1] at h1; dsimp [inOpen1] at h1 ⊢; omega
      | u1 => exact absurd hU1 hU
      | u01 => trivial⟩
  actUInv {U} hU f :=
    ⟨shiftUInvCoeff f.1, fun p q hne => by
      have ⟨h1, h2⟩ := f.2 (p + 1) q hne
      refine ⟨?_, h2⟩
      cases hU1 : U.1 with
      | u0 => exact absurd hU1 hU
      | u1 => rw [hU1] at h1; dsimp [inOpen1] at h1 ⊢; omega
      | u01 => trivial⟩
  actV {U} hU f :=
    ⟨shiftVCoeff f.1, fun p q hne => by
      have ⟨h1, h2⟩ := f.2 p (q - 1) hne
      refine ⟨h1, ?_⟩
      cases hU2 : U.2 with
      | u0 => rw [hU2] at h2; dsimp [inOpen1] at h2 ⊢; omega
      | u1 => exact absurd hU2 hU
      | u01 => trivial⟩
  actVInv {U} hU f :=
    ⟨shiftVInvCoeff f.1, fun p q hne => by
      have ⟨h1, h2⟩ := f.2 p (q + 1) hne
      refine ⟨h1, ?_⟩
      cases hU2 : U.2 with
      | u0 => exact absurd hU2 hU
      | u1 => rw [hU2] at h2; dsimp [inOpen1] at h2 ⊢; omega
      | u01 => trivial⟩
  actU_add _ _ _ := rfl
  actU_smul _ _ _ := rfl
  actUInv_add _ _ _ := rfl
  actUInv_smul _ _ _ := rfl
  actV_add _ _ _ := rfl
  actV_smul _ _ _ := rfl
  actVInv_add _ _ _ := rfl
  actVInv_smul _ _ _ := rfl
  actU_actUInv _ _ x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; dsimp only [shiftUCoeff, shiftUInvCoeff]; congr; funext p q; rw [Int.sub_add_cancel])
  actUInv_actU _ _ x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; dsimp only [shiftUCoeff, shiftUInvCoeff]; congr; funext p q; rw [Int.add_sub_cancel])
  actV_actVInv _ _ x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; dsimp only [shiftVCoeff, shiftVInvCoeff]; congr; funext p q; rw [Int.sub_add_cancel])
  actVInv_actV _ _ x := Subtype.ext (by
    cases x with | mk fx _ => cases fx; dsimp only [shiftVCoeff, shiftVInvCoeff]; congr; funext p q; rw [Int.add_sub_cancel])
  actU_actV _ _ _ := rfl
  actU_actVInv _ _ _ := rfl
  actUInv_actV _ _ _ := rfl
  actUInv_actVInv _ _ _ := rfl
  res {U V} h f :=
    ⟨f.1, fun p q hne => by
      have ⟨h1, h2⟩ := f.2 p q hne
      refine ⟨?_, ?_⟩
      · rcases h.1 with heq | heq
        · rw [← heq]; exact h1
        · rw [heq]; trivial
      · rcases h.2 with heq | heq
        · rw [← heq]; exact h2
        · rw [heq]; trivial⟩
  res_id _ _ _ := rfl
  res_comp _ _ _ _ := rfl
  res_add _ _ _ := rfl
  res_smul _ _ _ := rfl
  res_actU _ _ _ _ := rfl
  res_actUInv _ _ _ _ := rfl
  res_actV _ _ _ _ := rfl
  res_actVInv _ _ _ _ := rfl

/-- Direct sum of two quasi-coherent `O_X`-modules. -/
def directSum {K : Type} [Field K] (F G : QcohSheaf K) : QcohSheaf K where
  sec U := F.sec U × G.sec U
  zero U := (F.zero U, G.zero U)
  add U x y := (F.add U x.1 y.1, G.add U x.2 y.2)
  neg U x := (F.neg U x.1, G.neg U x.2)
  smul U r x := (F.smul U r x.1, G.smul U r x.2)
  add_assoc U x y z := Prod.ext (F.add_assoc U x.1 y.1 z.1) (G.add_assoc U x.2 y.2 z.2)
  zero_add U x := Prod.ext (F.zero_add U x.1) (G.zero_add U x.2)
  add_left_neg U x := Prod.ext (F.add_left_neg U x.1) (G.add_left_neg U x.2)
  add_comm U x y := Prod.ext (F.add_comm U x.1 y.1) (G.add_comm U x.2 y.2)
  one_smul U x := Prod.ext (F.one_smul U x.1) (G.one_smul U x.2)
  mul_smul U r s x := Prod.ext (F.mul_smul U r s x.1) (G.mul_smul U r s x.2)
  smul_add U r x y := Prod.ext (F.smul_add U r x.1 y.1) (G.smul_add U r x.2 y.2)
  add_smul U r s x := Prod.ext (F.add_smul U r s x.1) (G.add_smul U r s x.2)
  actU h x := (F.actU h x.1, G.actU h x.2)
  actUInv h x := (F.actUInv h x.1, G.actUInv h x.2)
  actV h x := (F.actV h x.1, G.actV h x.2)
  actVInv h x := (F.actVInv h x.1, G.actVInv h x.2)
  actU_add h x y := Prod.ext (F.actU_add h x.1 y.1) (G.actU_add h x.2 y.2)
  actU_smul h r x := Prod.ext (F.actU_smul h r x.1) (G.actU_smul h r x.2)
  actUInv_add h x y := Prod.ext (F.actUInv_add h x.1 y.1) (G.actUInv_add h x.2 y.2)
  actUInv_smul h r x := Prod.ext (F.actUInv_smul h r x.1) (G.actUInv_smul h r x.2)
  actV_add h x y := Prod.ext (F.actV_add h x.1 y.1) (G.actV_add h x.2 y.2)
  actV_smul h r x := Prod.ext (F.actV_smul h r x.1) (G.actV_smul h r x.2)
  actVInv_add h x y := Prod.ext (F.actVInv_add h x.1 y.1) (G.actVInv_add h x.2 y.2)
  actVInv_smul h r x := Prod.ext (F.actVInv_smul h r x.1) (G.actVInv_smul h r x.2)
  actU_actUInv h1 h0 x := Prod.ext (F.actU_actUInv h1 h0 x.1) (G.actU_actUInv h1 h0 x.2)
  actUInv_actU h0 h1 x := Prod.ext (F.actUInv_actU h0 h1 x.1) (G.actUInv_actU h0 h1 x.2)
  actV_actVInv h1 h0 x := Prod.ext (F.actV_actVInv h1 h0 x.1) (G.actV_actVInv h1 h0 x.2)
  actVInv_actV h0 h1 x := Prod.ext (F.actVInv_actV h0 h1 x.1) (G.actVInv_actV h0 h1 x.2)
  actU_actV hu hv x := Prod.ext (F.actU_actV hu hv x.1) (G.actU_actV hu hv x.2)
  actU_actVInv hu hv x := Prod.ext (F.actU_actVInv hu hv x.1) (G.actU_actVInv hu hv x.2)
  actUInv_actV hu hv x := Prod.ext (F.actUInv_actV hu hv x.1) (G.actUInv_actV hu hv x.2)
  actUInv_actVInv hu hv x := Prod.ext (F.actUInv_actVInv hu hv x.1) (G.actUInv_actVInv hu hv x.2)
  res h x := (F.res h x.1, G.res h x.2)
  res_id U h x := Prod.ext (F.res_id U h x.1) (G.res_id U h x.2)
  res_comp h1 h2 h3 x := Prod.ext (F.res_comp h1 h2 h3 x.1) (G.res_comp h1 h2 h3 x.2)
  res_add h x y := Prod.ext (F.res_add h x.1 y.1) (G.res_add h x.2 y.2)
  res_smul h r x := Prod.ext (F.res_smul h r x.1) (G.res_smul h r x.2)
  res_actU h hU hV x := Prod.ext (F.res_actU h hU hV x.1) (G.res_actU h hU hV x.2)
  res_actUInv h hU hV x := Prod.ext (F.res_actUInv h hU hV x.1) (G.res_actUInv h hU hV x.2)
  res_actV h hU hV x := Prod.ext (F.res_actV h hU hV x.1) (G.res_actV h hU hV x.2)
  res_actVInv h hU hV x := Prod.ext (F.res_actVInv h hU hV x.1) (G.res_actVInv h hU hV x.2)

/-- A Yoneda 2-extension `0 -> A -> M -> N -> D -> 0` in `QCoh(P^1_K x P^1_K)`. -/
structure TwoExt {K : Type} [Field K] (A D : QcohSheaf K) : Type 1 where
  M : QcohSheaf K
  N : QcohSheaf K
  alpha : SheafHom A M
  beta : SheafHom M N
  gamma : SheafHom N D
  alpha_inj : ∀ U x y, alpha.app U x = alpha.app U y → x = y
  beta_alpha : ∀ U x, beta.app U (alpha.app U x) = N.zero U
  exact_M : ∀ U m, beta.app U m = N.zero U → ∃ a, alpha.app U a = m
  gamma_beta : ∀ U m, gamma.app U (beta.app U m) = D.zero U
  exact_N : ∀ U n, gamma.app U n = D.zero U → ∃ m, beta.app U m = n
  gamma_surj : ∀ U d, ∃ n, gamma.app U n = d

/-- A morphism of Yoneda 2-extensions inducing `id_A` on the left and `id_D` on the right. -/
structure TwoExtHom {K : Type} [Field K] {A D : QcohSheaf K} (E E' : TwoExt A D) : Type where
  phiM : SheafHom E.M E'.M
  phiN : SheafHom E.N E'.N
  sq1 : ∀ U a, phiM.app U (E.alpha.app U a) = E'.alpha.app U a
  sq2 : ∀ U m, phiN.app U (E.beta.app U m) = E'.beta.app U (phiM.app U m)
  sq3 : ∀ U n, E'.gamma.app U (phiN.app U n) = E.gamma.app U n

/-- Standard Yoneda equivalence on `Ext^2(D, A)`: the equivalence relation generated by `TwoExtHom`. -/
inductive YonedaEquiv {K : Type} [Field K] {A D : QcohSheaf K} :
    TwoExt A D → TwoExt A D → Prop
  | refl (E : TwoExt A D) : YonedaEquiv E E
  | step {E E' : TwoExt A D} : TwoExtHom E E' → YonedaEquiv E E'
  | symm {E E' : TwoExt A D} : YonedaEquiv E E' → YonedaEquiv E' E
  | trans {E1 E2 E3 : TwoExt A D} : YonedaEquiv E1 E2 → YonedaEquiv E2 E3 → YonedaEquiv E1 E3

/-- Predicate characterizing the negation `-E` of a 2-extension (negating the right differential). -/
def IsNegTwoExt {K : Type} [Field K] {A D : QcohSheaf K} (E Eneg : TwoExt A D) : Prop :=
  ∃ (hM : Eneg.M = E.M) (hN : Eneg.N = E.N),
    (∀ U a, Eneg.alpha.app U a = hM ▸ E.alpha.app U a) ∧
    (∀ U m, Eneg.beta.app U (hM ▸ m) = hN ▸ E.beta.app U m) ∧
    (∀ U n, Eneg.gamma.app U (hN ▸ n) = D.neg U (E.gamma.app U n))

/-- The Koszul map `O(a, b) -> O(a+1, b)^2`, `f |-> (-u*f, f)` on coefficient functions. -/
def koszulXInCoeff {K : Type} [Field K] (f : Int → Int → K) :
    (Int → Int → K) × (Int → Int → K) :=
  (fun p q => -f (p - 1) q, f)

/-- The Koszul map `O(a+1, b)^2 -> O(a+2, b)`, `(f, g) |-> f + u*g` on coefficient functions. -/
def koszulXOutCoeff {K : Type} [Field K] (f g : Int → Int → K) : Int → Int → K :=
  fun p q => f p q + g (p - 1) q

/-- The Koszul map `O(a, b) -> O(a, b+1)^2`, `f |-> (-v*f, f)` on coefficient functions. -/
def koszulYInCoeff {K : Type} [Field K] (f : Int → Int → K) :
    (Int → Int → K) × (Int → Int → K) :=
  (fun p q => -f p (q - 1), f)

/-- The Koszul map `O(a, b+1)^2 -> O(a, b+2)`, `(f, g) |-> f + v*g` on coefficient functions. -/
def koszulYOutCoeff {K : Type} [Field K] (f g : Int → Int → K) : Int → Int → K :=
  fun p q => f p q + g p (q - 1)

/-- Main theorem for MO 275856: exact relationship between the two Koszul-spliced 2-extensions
`E1` and `E2` in `Ext^2(O_X, O_X(-2, -2))` on `X = P^1_K x P^1_K` over any field `K`. -/
theorem main :
    ∀ (K : Type) [Field K],
      ∃ (E1 E2 E1neg Emid : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0)),
        -- (A) `E1` is the Koszul splice `O(-2,-2) -> O(-2,-1)^2 -> O(-1,0)^2 -> O(0,0)`
        (E1.M = directSum (lineBundle (-2) (-1)) (lineBundle (-2) (-1))) ∧
        (E1.N = directSum (lineBundle (-1) 0) (lineBundle (-1) 0)) ∧
        (∀ (hM : E1.M = directSum (lineBundle (-2) (-1)) (lineBundle (-2) (-1)))
           (hN : E1.N = directSum (lineBundle (-1) 0) (lineBundle (-1) 0)),
          (∀ U a,
            let p := hM ▸ E1.alpha.app U a
            (p.1.1.coeff, p.2.1.coeff) = koszulYInCoeff a.1.coeff) ∧
          (∀ U (m : (directSum (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).sec U),
            let q := hN ▸ E1.beta.app U (hM.symm ▸ m)
            (q.1.1.coeff, q.2.1.coeff) =
              koszulXInCoeff (koszulYOutCoeff m.1.1.coeff m.2.1.coeff)) ∧
          (∀ U (n : (directSum (lineBundle (K := K) (-1) 0) (lineBundle (-1) 0)).sec U),
            (E1.gamma.app U (hN.symm ▸ n)).1.coeff =
              koszulXOutCoeff n.1.1.coeff n.2.1.coeff)) ∧
        -- (B) `E2` is the opposite Koszul splice `O(-2,-2) -> O(-1,-2)^2 -> O(0,-1)^2 -> O(0,0)`
        (E2.M = directSum (lineBundle (-1) (-2)) (lineBundle (-1) (-2))) ∧
        (E2.N = directSum (lineBundle 0 (-1)) (lineBundle 0 (-1))) ∧
        (∀ (hM : E2.M = directSum (lineBundle (-1) (-2)) (lineBundle (-1) (-2)))
           (hN : E2.N = directSum (lineBundle 0 (-1)) (lineBundle 0 (-1))),
          (∀ U a,
            let p := hM ▸ E2.alpha.app U a
            (p.1.1.coeff, p.2.1.coeff) = koszulXInCoeff a.1.coeff) ∧
          (∀ U (m : (directSum (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).sec U),
            let q := hN ▸ E2.beta.app U (hM.symm ▸ m)
            (q.1.1.coeff, q.2.1.coeff) =
              koszulYInCoeff (koszulXOutCoeff m.1.1.coeff m.2.1.coeff)) ∧
          (∀ U (n : (directSum (lineBundle (K := K) 0 (-1)) (lineBundle 0 (-1))).sec U),
            (E2.gamma.app U (hN.symm ▸ n)).1.coeff =
              koszulYOutCoeff n.1.1.coeff n.2.1.coeff)) ∧
        -- (C) No nonzero sheaf homs between middle terms, and no direct morphisms `E1 -> E2` or `E2 -> E1`
        (∀ φ : SheafHom (lineBundle (K := K) (-2) (-1)) (lineBundle (-1) (-2)),
          ∀ U x, φ.app U x = (lineBundle (-1) (-2)).zero U) ∧
        (∀ φ : SheafHom (lineBundle (K := K) (-1) (-2)) (lineBundle (-2) (-1)),
          ∀ U x, φ.app U x = (lineBundle (-2) (-1)).zero U) ∧
        (¬ Nonempty (TwoExtHom E1 E2) ∧ ¬ Nonempty (TwoExtHom E2 E1)) ∧
        -- (D) Explicit middle 2-extension `Emid` witnessing `[E2] = -[E1]` via a 2-step zig-zag
        IsNegTwoExt E1 E1neg ∧
        (Emid.M = directSum
          (directSum (lineBundle (-1) (-2)) (lineBundle (-1) (-2)))
          (directSum (lineBundle (-2) (-1)) (lineBundle (-2) (-1)))) ∧
        (Emid.N = directSum
          (directSum (lineBundle (-1) (-1)) (lineBundle (-1) (-1)))
          (directSum (lineBundle (-1) (-1)) (lineBundle (-1) (-1)))) ∧
        Nonempty (TwoExtHom Emid E1neg) ∧
        Nonempty (TwoExtHom Emid E2) ∧
        YonedaEquiv E2 E1neg ∧
        -- (E) Exact criterion: `E1` and `E2` represent the same class in `Ext^2` iff `char(K) = 2`
        (YonedaEquiv E1 E2 ↔ (2 : K) = 0) ∧
        -- (F) Both `E1` and `E2` are nontrivial in `Ext^2` over every field `K`
        (∀ E0 : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0),
          (∀ U m, E0.beta.app U m = E0.N.zero U) →
          ¬ YonedaEquiv E1 E0 ∧ ¬ YonedaEquiv E2 E0) := by
  sorry

end OMA.S_mo_275856
