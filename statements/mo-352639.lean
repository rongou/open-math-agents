import Mathlib.Logic.Basic

/-!
# MathOverflow 352639: Spin structure using flag manifolds instead of a Riemannian metric

We formalize the topological equivalence between metric-independent double covers of the
complete oriented flag bundle `E -> M` and Spin structures on an oriented manifold `M`:

1. **Central Extensions & Double Covers**: A double cover of a structure group `G`
   (such as `SO(n)` or `GL^+(n, R)`) is modeled as a central extension
   `1 -> Z/2 -> G~ -> G -> 1` with explicit projection `proj : G~ -> G`, central `Z/2`
   inclusion `incl : Bool -> G~`, and set-theoretic section `sec : G -> G~`.
2. **Metric-Free Flag Bundle `E -> M` & Gram-Schmidt Identification**:
   Given a `G~`-compatible Gram-Schmidt / Iwasawa retraction relating `GL^+(n, R)` and
   `SO(n)` with upper-triangular subgroup `B^+`, the complete oriented flag manifold
   `F = GL^+/B^+` is canonically identified with `SO(n)` for any Riemannian metric, and
   `E` is an associated bundle for `GL^+(n, R)` without choosing a metric.
3. **Equivalence of Flag Double Covers `E' -> E`, Spin Structures, and `w_2 = 0`**:
   Over any Čech cover `(I, ov3)` with Čech 1-cocycle `g : I -> I -> G`, a metric-free
   flag double cover `E' -> E` (`FlagDoubleCoverLift`) exists if and only if the
   Stiefel-Whitney Čech 2-cocycle `w_2(g)_{ijk} ∈ Z/2` is a 2-coboundary. Moreover,
   any such `E' -> E` canonically induces a `PrincipalSpinBundle` structure for every
   Riemannian metric because the deck group `Z/2` is central in `Spin(n)`.
4. **Concrete Witnesses on the 6-Vertex Triangulation of `RP^2`**:
   Under `z4Ext : 1 -> Z/2 -> Z/4 -> Z/2 -> 1`, the trivial cocycle on `RP^2` lifts to
   a `FlagDoubleCoverLift` and `PrincipalSpinBundle`, whereas the nontrivial Stiefel-Whitney
   1-cocycle `w_1` on `RP^2` has `w_2 = w_1^2 ≠ 0 ∈ H^2(RP^2; Z/2)` (sum `1 mod 2` over
   the 10 ordered triangles) and hence admits neither a `FlagDoubleCoverLift` nor a
   `PrincipalSpinBundle`.
-/

namespace OMA.S_mo_352639

/-- Elementary group structure on `G`. -/
structure Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

/-- Central `Z/2`-extension `1 -> Bool -> Gtilde -> G -> 1` modeling `Spin(n) -> SO(n)`
or `GL~^+(n, R) -> GL^+(n, R)`. Here `false` = identity and `true` = nontrivial deck element. -/
structure CentralZ2Ext (G Gtilde : Type) (gG : Grp G) (gGt : Grp Gtilde) where
  proj : Gtilde → G
  proj_one : proj gGt.one = gG.one
  proj_mul : ∀ a b : Gtilde, proj (gGt.mul a b) = gG.mul (proj a) (proj b)
  proj_inv : ∀ a : Gtilde, proj (gGt.inv a) = gG.inv (proj a)
  incl : Bool → Gtilde
  incl_false : incl false = gGt.one
  incl_true_ne : incl true ≠ gGt.one
  incl_mul : ∀ a b : Bool, gGt.mul (incl a) (incl b) = incl (xor a b)
  incl_central : ∀ (z : Bool) (x : Gtilde), gGt.mul (incl z) x = gGt.mul x (incl z)
  proj_incl : ∀ z : Bool, proj (incl z) = gG.one
  ker_exact : ∀ x : Gtilde, proj x = gG.one → ∃ z : Bool, x = incl z
  sec : G → Gtilde
  sec_one : sec gG.one = gGt.one
  proj_sec : ∀ g : G, proj (sec g) = g

/-- A Čech nerve / simplicial 2-skeleton on index type `I` specifying triple overlaps `ov3`. -/
structure CechCover (I : Type) where
  ov3 : I → I → I → Prop

/-- A Čech 1-cocycle on a cover `cov` with values in `G`. -/
structure Cech1Cocycle {G : Type} (gG : Grp G) {I : Type} (cov : CechCover I) where
  g : I → I → G
  diag : ∀ i : I, g i i = gG.one
  cocycle : ∀ i j k : I, cov.ov3 i j k → gG.mul (g i j) (g j k) = g i k

/-- A metric-free flag double-cover / Spin lift of a `G`-cocycle `c` to `Gtilde`. -/
structure FlagDoubleCoverLift {G Gtilde : Type} (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) {I : Type} {cov : CechCover I}
    (c : Cech1Cocycle gG cov) where
  gtilde : I → I → Gtilde
  proj_eq : ∀ i j : I, ext.proj (gtilde i j) = c.g i j
  diag : ∀ i : I, gtilde i i = gGt.one
  cocycle : ∀ i j k : I, cov.ov3 i j k → gGt.mul (gtilde i j) (gtilde j k) = gtilde i k

/-- Two lifts `L1, L2` are gauge-equivalent if they differ by a `Z/2` 0-cochain `b : I -> Bool`. -/
def LiftEquivalent {G Gtilde : Type} (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) {I : Type} {cov : CechCover I}
    {c : Cech1Cocycle gG cov} (L1 L2 : FlagDoubleCoverLift gG gGt ext c) : Prop :=
  ∃ b : I → Bool, ∀ i j : I, L2.gtilde i j = gGt.mul (ext.incl (xor (b i) (b j))) (L1.gtilde i j)

/-- A `Z/2`-valued Čech 2-cocycle on `cov`. -/
def IsZ2Cocycle {I : Type} (cov : CechCover I) (w : I → I → I → Bool) : Prop :=
  ∀ i j k l : I,
    cov.ov3 j k l → cov.ov3 i k l → cov.ov3 i j l → cov.ov3 i j k →
    xor (xor (w j k l) (w i k l)) (xor (w i j l) (w i j k)) = false

/-- `w` is a `Z/2`-valued Čech 2-coboundary on `cov` if `w i j k = b j k xor b i k xor b i j`. -/
def IsZ2Coboundary {I : Type} (cov : CechCover I) (w : I → I → I → Bool) : Prop :=
  ∃ b : I → I → Bool,
    (∀ i : I, b i i = false) ∧
    (∀ i j k : I, cov.ov3 i j k → w i j k = xor (b j k) (xor (b i k) (b i j)))

/-- The Stiefel-Whitney `w_2` obstruction of a `G`-cocycle `c` relative to `ext.sec`:
`ext.incl (w2 i j k) = ext.sec (c.g i j) * ext.sec (c.g j k) * (ext.sec (c.g i k))^{-1}`
for all `ov3 i j k`. -/
def IsW2Obstruction {G Gtilde : Type} (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) {I : Type} {cov : CechCover I}
    (c : Cech1Cocycle gG cov) (w : I → I → I → Bool) : Prop :=
  ∀ i j k : I, cov.ov3 i j k →
    ext.incl (w i j k) =
      gGt.mul (gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k))) (gGt.inv (ext.sec (c.g i k)))

/-- Metric-independent flag manifold model `F = GL^+/B^+` and Gram-Schmidt retraction
onto `SO(n)` lifted to `Gtilde`. -/
structure MetricFreeFlagSetup (GLP GLPt SO Spin BPlus : Type)
    (gGL : Grp GLP) (gGLt : Grp GLPt) (gSO : Grp SO) (gSpin : Grp Spin) (gB : Grp BPlus) where
  extGL : CentralZ2Ext GLP GLPt gGL gGLt
  extSO : CentralZ2Ext SO Spin gSO gSpin
  inclSO : SO → GLP
  inclSO_one : inclSO gSO.one = gGL.one
  inclSO_mul : ∀ a b : SO, inclSO (gSO.mul a b) = gGL.mul (inclSO a) (inclSO b)
  inclSpin : Spin → GLPt
  inclSpin_one : inclSpin gSpin.one = gGLt.one
  inclSpin_mul : ∀ a b : Spin, inclSpin (gSpin.mul a b) = gGLt.mul (inclSpin a) (inclSpin b)
  incl_compat : ∀ x : Spin, extGL.proj (inclSpin x) = inclSO (extSO.proj x)
  incl_central_compat : ∀ z : Bool, inclSpin (extSO.incl z) = extGL.incl z
  inclB : BPlus → GLP
  inclB_one : inclB gB.one = gGL.one
  inclB_mul : ∀ a b : BPlus, inclB (gB.mul a b) = gGL.mul (inclB a) (inclB b)
  /-- Gram-Schmidt / Iwasawa decomposition `GL^+(n, R) = SO(n) · B^+`. -/
  gsSO : GLP → SO
  gsB : GLP → BPlus
  gs_decomp : ∀ g : GLP, g = gGL.mul (inclSO (gsSO g)) (inclB (gsB g))
  gs_on_SO : ∀ a : SO, gsSO (inclSO a) = a
  gs_on_SO_B : ∀ a : SO, gsB (inclSO a) = gB.one

/-- A `Spin(n)`-principal bundle datum over `cov` (with right `Spin(n)`-action on local
trivializations `I × Spin` glued by `gSpin`-cocycle `trans`). -/
structure PrincipalSpinBundle {SO Spin : Type} (gSO : Grp SO) (gSpin : Grp Spin)
    (extSO : CentralZ2Ext SO Spin gSO gSpin) {I : Type} {cov : CechCover I}
    (cSO : Cech1Cocycle gSO cov) where
  trans : I → I → Spin
  proj_trans : ∀ i j : I, extSO.proj (trans i j) = cSO.g i j
  diag : ∀ i : I, trans i i = gSpin.one
  cocycle : ∀ i j k : I, cov.ov3 i j k → gSpin.mul (trans i j) (trans j k) = trans i k
  right_action_equivariant : ∀ (i j : I) (x h : Spin),
    gSpin.mul (trans i j) (gSpin.mul x h) = gSpin.mul (gSpin.mul (trans i j) x) h

/-- Concrete `Z/2` group on `Bool` (`false = 0`, `true = 1`). -/
def z2Grp : Grp Bool where
  one := false
  mul := xor
  inv a := a
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- Concrete `Z/4` group on `Fin 4` modeling the 4-element subgroup of `Spin(2)`
covering `Z/2 ⊂ SO(2)`. -/
def z4Grp : Grp (Fin 4) where
  one := 0
  mul a b := ⟨(a.1 + b.1) % 4, Nat.mod_lt _ (by omega)⟩
  inv a := ⟨(4 - a.1) % 4, Nat.mod_lt _ (by omega)⟩
  mul_assoc a b c := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext; dsimp
    have h1 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have h2 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    have h3 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl | rfl <;>
      rcases h3 with rfl | rfl | rfl | rfl <;> rfl
  one_mul a := by
    rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp
    have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  mul_one a := by
    rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp
    have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  inv_mul a := by
    rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp
    have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  mul_inv a := by
    rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp
    have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Concrete central `Z/2`-extension `1 -> Z/2 -> Z/4 -> Z/2 -> 1`. -/
def z4Ext : CentralZ2Ext Bool (Fin 4) z2Grp z4Grp where
  proj a := a.1 == 1 || a.1 == 3
  proj_one := rfl
  proj_mul a b := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    have h1 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have h2 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl | rfl <;> (simp [z4Grp, z2Grp]; try decide)
  proj_inv a := by
    rcases a with ⟨a, ha⟩
    have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> (simp [z4Grp, z2Grp]; try decide)
  incl z := if z then 2 else 0
  incl_false := rfl
  incl_true_ne := by decide
  incl_mul a b := by cases a <;> cases b <;> rfl
  incl_central z x := by
    rcases x with ⟨x, hx⟩
    have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    cases z <;> rcases h with rfl | rfl | rfl | rfl <;> rfl
  proj_incl z := by cases z <;> rfl
  ker_exact x hx := by
    rcases x with ⟨x, hxlt⟩
    have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · simp [z2Grp] at hx
    · exact ⟨true, rfl⟩
    · simp [z2Grp] at hx
  sec b := if b then 1 else 0
  sec_one := rfl
  proj_sec b := by cases b <;> rfl

/-- The 10 ordered triangles of the 6-vertex triangulation of `RP^2`. -/
def rp2TriBool (i j k : Fin 6) : Bool :=
  let a := i.1; let b := j.1; let c := k.1
  (a == 0 && b == 1 && c == 2) || (a == 0 && b == 2 && c == 3) ||
  (a == 0 && b == 3 && c == 4) || (a == 0 && b == 4 && c == 5) ||
  (a == 0 && b == 1 && c == 5) || (a == 1 && b == 2 && c == 4) ||
  (a == 2 && b == 3 && c == 5) || (a == 1 && b == 3 && c == 4) ||
  (a == 2 && b == 4 && c == 5) || (a == 1 && b == 3 && c == 5)

/-- Čech cover of `RP^2` given by its 6-vertex triangulation. -/
def rp2Cover : CechCover (Fin 6) where
  ov3 i j k := rp2TriBool i j k = true

/-- Explicit nontrivial `Z/2`-cocycle (`w_1`) on `RP^2` whose `w_2 = w_1^2` is nonzero.
Nonzero edges: `{0,2}, {0,3}, {1,2}, {1,4}, {3,4}`. -/
def rp2EdgeVal (u v : Fin 6) : Bool :=
  let a := min u.1 v.1; let b := max u.1 v.1
  (a == 0 && b == 2) || (a == 0 && b == 3) || (a == 1 && b == 2) || (a == 1 && b == 4) || (a == 3 && b == 4)

/-- Non-Spin `Z/2`-cocycle on `rp2Cover`. -/
def witnessNonSpinCocycle : Cech1Cocycle z2Grp rp2Cover where
  g := rp2EdgeVal
  diag i := by
    rcases i with ⟨i, hi⟩
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  cocycle i j k htri := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have h1 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have h2 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    have h3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd htri Bool.false_ne_true

/-- Explicit liftable (Spin) `Z/2`-cocycle on `rp2Cover` (the trivial cocycle). -/
def witnessSpinCocycle : Cech1Cocycle z2Grp rp2Cover where
  g _ _ := false
  diag _ := rfl
  cocycle _ _ _ _ := rfl

/--
**Main Theorem (MO 352639)**:
1. **Existence of `w_2` & Transgression Equivalence**: For any central `Z/2`-extension
   `1 -> Z/2 -> Gtilde -> G -> 1` and any `G`-cocycle `c` over `cov`, there exists a
   `Z/2`-valued Čech 2-cocycle `w_2(c)` measuring the failure of `ext.sec ∘ c` to be a
   cocycle, and a metric-free flag double-cover lift `FlagDoubleCoverLift gG gGt ext c`
   exists **if and only if** `w_2(c)` is a Čech 2-coboundary (`IsZ2Coboundary cov w_2`).
2. **Metric-Independent Bundle vs. Canonical Spin Structure for Any Metric**:
   In any `MetricFreeFlagSetup`:
   - Every `SO`-cocycle `cSO` induces a `GL^+`-cocycle `cGL`, and Gram-Schmidt recovers `cSO`.
   - Any `PrincipalSpinBundle` over `cSO` induces a `FlagDoubleCoverLift` on `cGL`.
   - Conversely, any `FlagDoubleCoverLift` on `cSO` canonically endows the double cover
     with a `PrincipalSpinBundle` structure whose right `Spin`-action is equivariant
     across all overlaps, and two lifts are gauge-equivalent iff they differ by a `Z/2`
     0-cochain.
3. **Associated Spinor Bundles Without a Metric**:
   For any `GL~^+`-representation `rho : GLPt -> W` and any `FlagDoubleCoverLift` `L` of `cGL`,
   `rho (L.gtilde i j)` forms a `W`-cocycle on `cov`, defining the associated spinor bundle
   without choosing a Riemannian metric.
4. **Concrete Witnesses on `RP^2`**:
   Under `z4Ext : 1 -> Z/2 -> Z/4 -> Z/2 -> 1`, `witnessSpinCocycle` admits a
   `FlagDoubleCoverLift` and `PrincipalSpinBundle`, whereas `witnessNonSpinCocycle` has
   non-trivial `w_2` obstruction (`¬ IsZ2Coboundary rp2Cover w`) and hence admits neither a
   `FlagDoubleCoverLift` nor a `PrincipalSpinBundle`.
-/
theorem main :
    -- Part 1: Existence of w2, cocycle property, and exact equivalence with FlagDoubleCoverLift
    (∀ (G Gtilde : Type) (gG : Grp G) (gGt : Grp Gtilde)
        (ext : CentralZ2Ext G Gtilde gG gGt) (I : Type) (cov : CechCover I)
        (c : Cech1Cocycle gG cov),
      ∃ w : I → I → I → Bool,
        IsW2Obstruction gG gGt ext c w ∧
        IsZ2Cocycle cov w ∧
        (Nonempty (FlagDoubleCoverLift gG gGt ext c) ↔ IsZ2Coboundary cov w)) ∧
    -- Part 2: Metric-free flag double cover <-> Canonical Spin structure for any Riemannian metric
    (∀ (GLP GLPt SO Spin BPlus : Type)
        (gGL : Grp GLP) (gGLt : Grp GLPt) (gSO : Grp SO) (gSpin : Grp Spin) (gB : Grp BPlus)
        (setup : MetricFreeFlagSetup GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB)
        (I : Type) (cov : CechCover I) (cSO : Cech1Cocycle gSO cov),
      let cGL : Cech1Cocycle gGL cov := {
        g := fun i j => setup.inclSO (cSO.g i j)
        diag := fun i => by rw [cSO.diag i, setup.inclSO_one]
        cocycle := fun i j k hov => by rw [← setup.inclSO_mul, cSO.cocycle i j k hov]
      }
      (∀ i j : I, setup.gsSO (cGL.g i j) = cSO.g i j) ∧
      (PrincipalSpinBundle gSO gSpin setup.extSO cSO →
        Nonempty (FlagDoubleCoverLift gGL gGLt setup.extGL cGL)) ∧
      (FlagDoubleCoverLift gSO gSpin setup.extSO cSO →
        Nonempty (PrincipalSpinBundle gSO gSpin setup.extSO cSO)) ∧
      (∀ (L1 L2 : FlagDoubleCoverLift gSO gSpin setup.extSO cSO),
        ∃ z : Cech1Cocycle z2Grp cov,
          (∀ i j : I, L2.gtilde i j = gSpin.mul (setup.extSO.incl (z.g i j)) (L1.gtilde i j)) ∧
          (LiftEquivalent gSO gSpin setup.extSO L1 L2 ↔
            ∃ b : I → Bool, ∀ i j : I, z.g i j = xor (b i) (b j)))) ∧
    -- Part 3: Associated spinor bundle from GL~^+ representation without a metric
    (∀ (GLP GLPt W : Type) (gGL : Grp GLP) (gGLt : Grp GLPt) (gW : Grp W)
        (extGL : CentralZ2Ext GLP GLPt gGL gGLt)
        (rho : GLPt → W)
        (hrho_one : rho gGLt.one = gW.one)
        (hrho_mul : ∀ a b : GLPt, rho (gGLt.mul a b) = gW.mul (rho a) (rho b))
        (I : Type) (cov : CechCover I) (cGL : Cech1Cocycle gGL cov)
        (L : FlagDoubleCoverLift gGL gGLt extGL cGL),
      ∃ cW : Cech1Cocycle gW cov, ∀ i j : I, cW.g i j = rho (L.gtilde i j)) ∧
    -- Part 4: Concrete Spin vs. Non-Spin witnesses on RP^2
    (Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessSpinCocycle) ∧
      Nonempty (PrincipalSpinBundle z2Grp z4Grp z4Ext witnessSpinCocycle) ∧
      (∀ w : Fin 6 → Fin 6 → Fin 6 → Bool,
        IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w → ¬ IsZ2Coboundary rp2Cover w) ∧
      ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) ∧
      ¬ Nonempty (PrincipalSpinBundle z2Grp z4Grp z4Ext witnessNonSpinCocycle)) := by
  sorry

end OMA.S_mo_352639
