import Mathlib.Tactic.Ring

namespace OMA.S_mo_281922

/-!
# Valuative criterion for properness over a DVR on smooth & non-surjective DVRs (MO 281922)

In Serre-Tate's proof of Neron-Ogg-Shafarevich, one knows that the generic fiber A_{K_v}
and special fiber A_{k_v} of the Neron model A_v / O_v are proper, and wants to conclude
that A_v / O_v is proper. MO 281922 asks:

  If X / O_v is a smooth, separated scheme, is it true that X / O_v is proper
  if and only if the valuative criterion is satisfied for all smooth DVRs R / O_v
  and all DVRs R / O_v that do not map surjectively onto Spec O_v?

The answer is **NO**. Over ANY discrete valuation ring O_v (with fraction field K_v,
uniformizer \pi, valuation v_0), consider the affine (hence separated) smooth finite-type
O_v-scheme
    X' = Spec(A \times O_v) = Spec(K_v[t]/(t^2 - \pi)) \sqcup Spec(O_v),
where A = K_v[t]/(t^2 - \pi) is the ramified quadratic field extension of K_v:

1. A is a field (norm N(a, b) = a^2 - \pi b^2 never vanishes for (a, b) != (0, 0) since
   2 v_0(a) != 1 + 2 v_0(b)), so X' is smooth (in fact etale) and separated of finite type
   over O_v, with proper generic fiber and non-empty proper special fiber Spec k_v.
2. For every DVR R / O_v (with fraction field K and valuation v_R) factoring through the
   generic point Spec K_v (v_R(\iota(\pi)) = 0), every O_v-morphism Spec K -> X' lifts
   uniquely to Spec R -> X' (since \alpha^2 = \iota(\pi) implies 2 v_R(\alpha) = 0, so \alpha \in R).
3. For every DVR R / O_v factoring through the closed point Spec k_v (\iota(\pi) = 0),
   every O_v-morphism Spec K -> X' kills the A-factor and factors uniquely through Spec R -> Spec O_v.
4. For every smooth (unramified, v_R(\iota(\pi)) = 1) DVR R / O_v dominating O_v, there is
   no O_v-algebra map A -> K (since 2 v_R(\alpha) = 1 is impossible in \mathbb{Z}), so every
   O_v-morphism Spec K -> X' again factors uniquely through Spec R -> Spec O_v.
5. Yet X' is NOT proper over O_v: on the ramified DVR R_ram = O_v[t]/(t^2 - \pi)
   (with fraction field K_ram = A and valuation v_ram(a, b) = v_0(a^2 - \pi b^2) satisfying
   v_ram(\pi) = 2), the generic morphism Spec K_ram -> X' given by first projection
   pr_1 : A \times O_v -> A fails to lift to Spec R_ram -> X' because pr_1((\pi^{-1}, 0), 0)
   has valuation -2 < 0.
6. Non-vacuity: the 3-adic valuation on \mathbb{Q} furnishes an explicit DiscreteVal \mathbb{Q}.
-/

/-- A discrete valuation on a field K with a chosen uniformizer pi (val pi = 1). -/
structure DiscreteVal (K : Type*) [Field K] where
  val : K -> Int
  pi : K
  pi_ne_zero : pi ≠ 0
  val_pi : val pi = 1
  val_one : val 1 = 0
  val_neg : ∀ x : K, val (-x) = val x
  val_mul : ∀ x y : K, x ≠ 0 -> y ≠ 0 -> val (x * y) = val x + val y
  val_add_ge : ∀ x y : K, x ≠ 0 -> y ≠ 0 -> x + y ≠ 0 -> min (val x) (val y) <= val (x + y)

/-- Membership in the discrete valuation ring O_v = { x in K | x = 0 or val x >= 0 }. -/
def InDVR {K : Type*} [Field K] (v : DiscreteVal K) (x : K) : Prop :=
  x = 0 ∨ 0 <= v.val x

/-- Elements of the quadratic extension A = K_0[t]/(t^2 - pi), represented as pairs (a, b)
for a + b * t. -/
abbrev QuadExt (K0 : Type*) := K0 × K0

/-- Addition in QuadExt K0 = K_0[t]/(t^2 - pi). -/
def quadAdd {K0 : Type*} [Field K0] (x y : QuadExt K0) : QuadExt K0 :=
  (x.1 + y.1, x.2 + y.2)

/-- Multiplication in QuadExt K0 = K_0[t]/(t^2 - pi): (a + b t)(c + d t) = (ac + pi bd) + (ad + bc) t. -/
def quadMul {K0 : Type*} [Field K0] (pi : K0) (x y : QuadExt K0) : QuadExt K0 :=
  (x.1 * y.1 + pi * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Canonical embedding K_0 -> K_0[t]/(t^2 - pi), sending a to (a, 0). -/
def quadEmbed {K0 : Type*} [Field K0] (a : K0) : QuadExt K0 := (a, 0)

/-- The generator t = (0, 1) of K_0[t]/(t^2 - pi). -/
def quadT {K0 : Type*} [Field K0] : QuadExt K0 := (0, 1)

/-- Field norm N(a + b t) = a^2 - pi * b^2 in K_0. -/
def quadNorm {K0 : Type*} [Field K0] (pi : K0) (x : QuadExt K0) : K0 :=
  x.1 * x.1 - pi * x.2 * x.2

/-- Explicit inverse in QuadExt K0 for nonzero elements: (a, b)^{-1} = (a / N, -b / N). -/
def quadInv {K0 : Type*} [Field K0] (pi : K0) (x : QuadExt K0) : QuadExt K0 :=
  (x.1 / quadNorm pi x, -x.2 / quadNorm pi x)

/-- Ring homomorphism from the DVR O_0 = { x in K0 | InDVR v0 x } to a field K
whose image lands in the DVR O_R = { y in K | InDVR vR y } (representing a morphism
Spec R -> Spec O_v of DVR spectra). -/
structure DVRMorphism {K0 K : Type*} [Field K0] [Field K]
    (v0 : DiscreteVal K0) (vR : DiscreteVal K) where
  toFun : K0 -> K
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y : K0, InDVR v0 x -> InDVR v0 y -> toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y : K0, InDVR v0 x -> InDVR v0 y -> toFun (x * y) = toFun x * toFun y
  maps_to_dvr : ∀ x : K0, InDVR v0 x -> InDVR vR (toFun x)

/-- An O_v-morphism Spec K -> X' = Spec(A \times O_v) over iota : Spec R -> Spec O_v,
represented as a ring homomorphism psi : A \times O_v -> K compatible with the diagonal
structure map r |-> ((r, 0), r) from O_v. -/
structure CounterexampleHom {K0 K : Type*} [Field K0] [Field K]
    (v0 : DiscreteVal K0) (vR : DiscreteVal K) (iota : DVRMorphism v0 vR) where
  toFun : QuadExt K0 -> K0 -> K
  map_one : toFun (1, 0) 1 = 1
  map_add : ∀ (a1 a2 : QuadExt K0) (r1 r2 : K0),
    InDVR v0 r1 -> InDVR v0 r2 ->
    toFun (quadAdd a1 a2) (r1 + r2) = toFun a1 r1 + toFun a2 r2
  map_mul : ∀ (a1 a2 : QuadExt K0) (r1 r2 : K0),
    InDVR v0 r1 -> InDVR v0 r2 ->
    toFun (quadMul v0.pi a1 a2) (r1 * r2) = toFun a1 r1 * toFun a2 r2
  compat_base : ∀ r : K0, InDVR v0 r -> toFun (quadEmbed r) r = iota.toFun r

/-- A morphism psi : Spec K -> X' lifts (uniquely) to Spec R -> X' iff its image
on A \times O_v lands inside the valuation ring R = { y in K | InDVR vR y }. -/
def LiftsToDVR {K0 K : Type*} [Field K0] [Field K]
    {v0 : DiscreteVal K0} {vR : DiscreteVal K} {iota : DVRMorphism v0 vR}
    (psi : CounterexampleHom v0 vR iota) : Prop :=
  ∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> InDVR vR (psi.toFun a r)

/-- Ramified valuation on QuadExt K0: v_ram(x) = v_0(N(x)) = v_0(a^2 - pi b^2). -/
def ramVal {K0 : Type*} [Field K0] (v0 : DiscreteVal K0) (x : QuadExt K0) : Int :=
  v0.val (quadNorm v0.pi x)

/-- Main theorem refuting the proposed valuative criterion in MO 281922:
1. Non-vacuity: \mathbb{Q} carries an explicit DiscreteVal (the 3-adic valuation, pi = 3).
2. For any DiscreteVal v0 on a field K0, A = QuadExt K0 = K_0[t]/(t^2 - pi) is a field
   (every nonzero element has nonzero norm and explicit inverse quadInv) with t^2 = pi.
3. Generic-fiber DVRs (iota(pi) != 0 and vR(iota(pi)) = 0): every O_v-morphism
   Spec K -> X' lifts to Spec R -> X'.
4. Special-fiber DVRs (iota(pi) = 0): every O_v-morphism Spec K -> X' satisfies
   psi(a, r) = iota(r) and lifts to Spec R -> X'.
5. Smooth / unramified DVRs dominating O_v (iota(pi) != 0 and vR(iota(pi)) = 1):
   every O_v-morphism Spec K -> X' satisfies psi(a, r) = iota(r) and lifts to Spec R -> X'.
6. Failure of properness on the ramified DVR R_ram = O_v[t]/(t^2 - pi):
   ramVal v0 is a genuine discrete valuation on A = QuadExt K0 with uniformizer t
   (ramVal v0 t = 1) and ramification index 2 (ramVal v0 (pi, 0) = 2), yet the generic
   O_v-morphism pr_1 : A \times O_v -> A fails to lift to R_ram because
   pr_1((pi^{-1}, 0), 0) = (pi^{-1}, 0) has ramVal = -2 < 0. -/
theorem main :
    (∃ v : DiscreteVal Rat, v.pi = 3) ∧
    (∀ (K0 : Type) [Field K0] (v0 : DiscreteVal K0),
      (quadMul v0.pi quadT quadT = quadEmbed v0.pi) ∧
      (∀ x : QuadExt K0, x ≠ (0, 0) ->
        quadNorm v0.pi x ≠ 0 ∧ quadMul v0.pi x (quadInv v0.pi x) = (1, 0))) ∧
    (∀ (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota),
      iota.toFun v0.pi ≠ 0 -> vR.val (iota.toFun v0.pi) = 0 ->
      LiftsToDVR psi) ∧
    (∀ (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota),
      iota.toFun v0.pi = 0 ->
      (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
      LiftsToDVR psi) ∧
    (∀ (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota),
      iota.toFun v0.pi ≠ 0 -> vR.val (iota.toFun v0.pi) = 1 ->
      (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
      LiftsToDVR psi) ∧
    (∀ (K0 : Type) [Field K0] (v0 : DiscreteVal K0),
      ramVal v0 quadT = 1 ∧
      ramVal v0 (quadEmbed v0.pi) = 2 ∧
      (∀ x y : QuadExt K0, x ≠ (0, 0) -> y ≠ (0, 0) ->
        ramVal v0 (quadMul v0.pi x y) = ramVal v0 x + ramVal v0 y) ∧
      (∀ x y : QuadExt K0, x ≠ (0, 0) -> y ≠ (0, 0) -> quadAdd x y ≠ (0, 0) ->
        min (ramVal v0 x) (ramVal v0 y) <= ramVal v0 (quadAdd x y)) ∧
      ramVal v0 (quadEmbed v0.pi⁻¹) = -2) := by
  sorry

end OMA.S_mo_281922
