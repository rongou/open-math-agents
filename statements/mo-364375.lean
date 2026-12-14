import Mathlib.Init

/-!
# Affine Action of the Torus Normalizer on the Canonical Apartment (MO 364375)

Formalization of the Bruhat-Tits construction of the affine action of the
normalizer `N = N_G(T)` of a maximal split torus `T` on the canonical apartment
`V = X_*(T) ⊗ ℝ` (Tits 1979, *Reductive groups over local fields*, §1.2;
Bruhat-Tits I, §6.2):

Given the short exact sequence `1 -> T -> N -> W -> 1` with finite Weyl group
`W` acting faithfully and linearly on the uniquely divisible apartment `V`, and
the `N`-equivariant valuation/translation homomorphism `ν : T -> V` with kernel
`T_c` (the maximal compact subgroup of `T`):
1. There exists an affine action `ρ` of `N` on `V` whose linear part is the
   Weyl conjugation action, whose restriction to `T` is translation by `ν`,
   and whose kernel is precisely `T_c` (even when `1 -> T -> N -> W -> 1` does
   not split).
2. Any two such affine actions differ by conjugation by a translation of the
   origin `v₀ ∈ V` (which is unique when `V^W = {0}`, as for semisimple `G`).
3. Given a pinning / section `s : W -> N` that is a homomorphism modulo `T_c`
   (such as Tits' canonical Weyl representatives from Chevalley root vectors),
   there is a distinguished affine action `ρ_s` fixing the origin on `s(W)` and
   satisfying `ρ_s(t · s(w))(v) = w · v + ν(t)`.
-/

namespace OMA.S_mo_364375

/-- Natural-number scalar multiplication in an additive structure. -/
def natVSMul {V : Type} (vadd : V → V → V) (vzero : V) : Nat → V → V
  | 0, _ => vzero
  | n + 1, v => vadd (natVSMul vadd vzero n v) v

/-- Duplicate-free predicate on a list. -/
def ListNoDup {α : Type} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ ListNoDup l

/--
Bruhat-Tits data for the normalizer `N` of a maximal split torus `T = ker(proj)`
with finite Weyl group `W`, canonical apartment `V` (a uniquely divisible
abelian group such as `X_*(T) ⊗ ℝ`), faithful linear Weyl action `wAct`, and
`N`-equivariant torus translation map `ν : T -> V`.
-/
structure BruhatTitsData where
  /-- The normalizer `N = N_G(T)`. -/
  N : Type
  mul : N → N → N
  one : N
  inv : N → N
  mul_assoc : ∀ a b c : N, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : N, mul one a = a
  inv_mul : ∀ a : N, mul (inv a) a = one
  /-- The finite Weyl group `W = N / T`. -/
  W : Type
  wmul : W → W → W
  wone : W
  winv : W → W
  wmul_assoc : ∀ a b c : W, wmul (wmul a b) c = wmul a (wmul b c)
  wone_mul : ∀ a : W, wmul wone a = a
  winv_mul : ∀ a : W, wmul (winv a) a = wone
  wDecEq : DecidableEq W
  wElems : List W
  wElems_nodup : ListNoDup wElems
  wElems_complete : ∀ w : W, w ∈ wElems
  /-- Quotient projection `proj : N ->> W` with kernel `T`. -/
  proj : N → W
  proj_mul : ∀ a b : N, proj (mul a b) = wmul (proj a) (proj b)
  proj_surj : ∀ w : W, ∃ n : N, proj n = w
  /-- The canonical apartment `V = X_*(T) ⊗ ℝ` as a uniquely divisible abelian group. -/
  V : Type
  vzero : V
  vadd : V → V → V
  vneg : V → V
  vadd_assoc : ∀ u v w : V, vadd (vadd u v) w = vadd u (vadd v w)
  vadd_comm : ∀ u v : V, vadd u v = vadd v u
  vzero_add : ∀ v : V, vadd vzero v = v
  vadd_neg : ∀ v : V, vadd v (vneg v) = vzero
  vdiv : (m : Nat) → m > 0 → V → V
  vdiv_mul : ∀ (m : Nat) (hm : m > 0) (v : V),
    natVSMul vadd vzero m (vdiv m hm v) = v
  vadd_torsion_free : ∀ (m : Nat), m > 0 → ∀ (v : V),
    natVSMul vadd vzero m v = vzero → v = vzero
  /-- Faithful linear action of `W` on `V` induced by conjugation on cocharacters. -/
  wAct : W → V → V
  wAct_one : ∀ v : V, wAct wone v = v
  wAct_mul : ∀ (w1 w2 : W) (v : V), wAct (wmul w1 w2) v = wAct w1 (wAct w2 v)
  wAct_add : ∀ (w : W) (v1 v2 : V), wAct w (vadd v1 v2) = vadd (wAct w v1) (wAct w v2)
  wAct_faithful : ∀ w : W, (∀ v : V, wAct w v = v) → w = wone
  /-- The `N`-equivariant translation homomorphism `ν : T -> V` with kernel `T_c`. -/
  nu : (t : N) → proj t = wone → V
  nu_mul : ∀ (t1 t2 : N) (h1 : proj t1 = wone) (h2 : proj t2 = wone)
    (h12 : proj (mul t1 t2) = wone),
    nu (mul t1 t2) h12 = vadd (nu t1 h1) (nu t2 h2)
  nu_conj : ∀ (n t : N) (ht : proj t = wone)
    (hnt : proj (mul (mul n t) (inv n)) = wone),
    nu (mul (mul n t) (inv n)) hnt = wAct (proj n) (nu t ht)

/-- Membership in the maximal compact subgroup `T_c = ker(ν) ⊆ T ⊆ N`. -/
def InMaxCompact (D : BruhatTitsData) (n : D.N) : Prop :=
  ∃ h : D.proj n = D.wone, D.nu n h = D.vzero

/-- An affine action of `N` on the apartment `V` whose linear part is the Weyl
action `wAct ∘ proj` and whose restriction to `T` is translation by `ν`. -/
structure AffineAction (D : BruhatTitsData) where
  act : D.N → D.V → D.V
  act_one : ∀ v : D.V, act D.one v = v
  act_mul : ∀ (n1 n2 : D.N) (v : D.V), act (D.mul n1 n2) v = act n1 (act n2 v)
  is_affine_lin : ∀ (n : D.N) (v : D.V), act n v = D.vadd (D.wAct (D.proj n) v) (act n D.vzero)
  torus_trans : ∀ (t : D.N) (ht : D.proj t = D.wone) (v : D.V), act t v = D.vadd v (D.nu t ht)

/--
**Main Theorem (MO 364375 / Bruhat-Tits Affine Action of the Normalizer)**:
For any Bruhat-Tits normalizer datum `D`:
1. There exists an affine action `ρ : AffineAction D` whose kernel is exactly
   the maximal compact subgroup `T_c`.
2. Any two affine actions `ρ₁, ρ₂ : AffineAction D` differ by conjugation by a
   translation of the origin `v₀ ∈ V` (and `v₀` is unique whenever `V^W = {0}`).
3. For any section `s : W -> N` of `proj` that is a homomorphism modulo `T_c`,
   there exists an affine action `ρ_s : AffineAction D` fixing the origin on
   `s(W)` and satisfying `ρ_s(t · s(w))(v) = w · v + ν(t)`.
-/
theorem main :
    ∀ (D : BruhatTitsData),
      (∃ rho : AffineAction D,
        ∀ n : D.N, (∀ v : D.V, rho.act n v = v) ↔ InMaxCompact D n) ∧
      (∀ rho1 rho2 : AffineAction D,
        ∃ v0 : D.V,
          (∀ (n : D.N) (v : D.V),
            rho2.act n v = D.vadd (rho1.act n (D.vadd v (D.vneg v0))) v0) ∧
          ((∀ u : D.V, (∀ w : D.W, D.wAct w u = u) → u = D.vzero) →
            ∀ v1 : D.V,
              (∀ (n : D.N) (v : D.V),
                rho2.act n v = D.vadd (rho1.act n (D.vadd v (D.vneg v1))) v1) →
              v1 = v0)) ∧
      (∀ (s : D.W → D.N),
        (∀ w : D.W, D.proj (s w) = w) →
        (∀ w1 w2 : D.W,
          InMaxCompact D (D.mul (D.mul (s w1) (s w2)) (D.inv (s (D.wmul w1 w2))))) →
        ∃ rho_s : AffineAction D,
          (∀ w : D.W, rho_s.act (s w) D.vzero = D.vzero) ∧
          (∀ (t : D.N) (ht : D.proj t = D.wone) (w : D.W) (v : D.V),
            rho_s.act (D.mul t (s w)) v = D.vadd (D.wAct w v) (D.nu t ht))) := by
  sorry

end OMA.S_mo_364375
