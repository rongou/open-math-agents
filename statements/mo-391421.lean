import Mathlib.Logic.Basic

/-!
# MathOverflow 391421: Principal bundle over associated bundle

Let $P \to M$ be a principal $G$-bundle, let $S$ be a space with a left $G$-action, and let
$\pi_Q : Q \to S$ be a principal $H$-bundle with a left $G$-action on $Q$ lifting the $G$-action
on $S$ and commuting with the right $H$-action on $Q$. Then the associated space
$$P \times_G Q \longrightarrow P \times_G S, \qquad \pi([p, q]) = [p, \pi_Q(q)],$$
is a principal $H$-bundle over $P \times_G S$.

This problem asks what ingredients are needed to obtain an induced principal $H$-connection on
$P \times_G Q \to P \times_G S$, noting that simply combining a principal $G$-connection
$\omega_P$ on $P$ and a $G$-invariant principal $H$-connection $\omega_Q$ on $Q$ fails if one tries
to descend $\mathrm{pr}_2^* \omega_Q$ naively (since $\omega_Q(\xi_Q(q)) \neq 0$ along $G$-orbits).

In fact, **no additional ingredients are needed**: a principal $G$-connection $\omega_P$ on $P$
and a $G$-invariant principal $H$-connection $\omega_Q$ on $Q$ canonically and **uniquely** induce
a principal $H$-connection $\tilde{\omega}$ on $P \times_G Q \to P \times_G S$ whose restriction
to $P$-horizontal lifts ($\omega_P(v_p) = 0$) agrees with $\omega_Q$ (explicitly represented on
$P \times Q$ by the $G$-basic $\mathfrak{h}$-valued 1-form
$\eta_{(p,q)}(v_p, v_q) = \omega_Q(v_q) + \omega_Q((\omega_P(v_p))_Q(q))$).

We formalize:
1. Lie groups with Lie algebras and adjoint actions (`LieGroupData`), tangent bundles
   (`TangentSpaceData`), principal bundles (`PrincipalBundle`), principal connections
   (`PrincipalConnection`), and $G$-equivariant principal $H$-bundles over $G$-spaces
   (`EquivariantPrincipalBundle`, `IsGInvariantConnection`).
2. The explicit quotient constructions of the associated base $P \times_G S$ (`AssocBase`),
   associated total space $P \times_G Q$ (`AssocTotal`), well-defined projection
   $\pi([p,q]) = [p, \pi_Q(q)]$ (`assocProj`), right $H$-action (`assocActH`), quotient tangent
   bundle $T(P \times_G Q) = (T(P \times Q) / \mathcal{V}_G) / G$ (`AssocTan`), induced right
   $H$-differential (`assocDActH`), and $H$-fundamental vertical vector field (`assocFundH`).
3. Principal $H$-connections on $P \times_G Q \to P \times_G S$ (`AssocPrincipalConnection`).

The main theorem `OMA.S_mo_391421.main` proves that:
- `assocActH` defines a right $H$-action on $P \times_G Q$ preserving the projection `assocProj`;
- for any principal $G$-connection $\omega_P$ on $P$ and any $G$-invariant principal $H$-connection
  $\omega_Q$ on $Q$, there exists a **unique** principal $H$-connection $\tilde{\omega}$ on
  $P \times_G Q \to P \times_G S$ that agrees with $\omega_Q$ on all $P$-horizontal vectors.
-/

namespace OMA.S_mo_391421

universe u

/-- A Lie group equipped with its Lie algebra (additive abelian group) and adjoint action. -/
structure LieGroupData where
  Carrier : Type u
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  one_mul : ∀ g, mul one g = g
  mul_one : ∀ g, mul g one = g
  mul_assoc : ∀ g₁ g₂ g₃, mul (mul g₁ g₂) g₃ = mul g₁ (mul g₂ g₃)
  mul_left_inv : ∀ g, mul (inv g) g = one
  mul_right_inv : ∀ g, mul g (inv g) = one
  Alg : Type u
  algZero : Alg
  algAdd : Alg → Alg → Alg
  algNeg : Alg → Alg
  algZero_add : ∀ ξ, algAdd algZero ξ = ξ
  algAdd_zero : ∀ ξ, algAdd ξ algZero = ξ
  algAdd_assoc : ∀ ξ η ζ, algAdd (algAdd ξ η) ζ = algAdd ξ (algAdd η ζ)
  algAdd_comm : ∀ ξ η, algAdd ξ η = algAdd η ξ
  algAdd_right_neg : ∀ ξ, algAdd ξ (algNeg ξ) = algZero
  Ad : Carrier → Alg → Alg
  ad_one : ∀ ξ, Ad one ξ = ξ
  ad_mul : ∀ g₁ g₂ ξ, Ad (mul g₁ g₂) ξ = Ad g₁ (Ad g₂ ξ)
  ad_add : ∀ g ξ η, Ad g (algAdd ξ η) = algAdd (Ad g ξ) (Ad g η)

/-- A space equipped with fiberwise tangent spaces and their additive structure. -/
structure TangentSpaceData where
  Pt : Type u
  Tan : Pt → Type u
  tZero : ∀ p : Pt, Tan p
  tAdd : ∀ {p : Pt}, Tan p → Tan p → Tan p
  tNeg : ∀ {p : Pt}, Tan p → Tan p

/-- A principal $G$-bundle with right $G$-action, its differential, and fundamental vertical
    vector field. -/
structure PrincipalBundle (G : LieGroupData.{u}) where
  space : TangentSpaceData.{u}
  act : space.Pt → G.Carrier → space.Pt
  act_one : ∀ p, act p G.one = p
  act_mul : ∀ p g₁ g₂, act (act p g₁) g₂ = act p (G.mul g₁ g₂)
  dAct : ∀ {p : space.Pt} (g : G.Carrier), space.Tan p → space.Tan (act p g)
  dAct_zero : ∀ {p : space.Pt} (g : G.Carrier), dAct g (space.tZero p) = space.tZero (act p g)
  dAct_add : ∀ {p : space.Pt} (g : G.Carrier) (v w : space.Tan p),
    dAct g (space.tAdd v w) = space.tAdd (dAct g v) (dAct g w)
  fund : ∀ (p : space.Pt), G.Alg → space.Tan p
  fund_zero : ∀ p, fund p G.algZero = space.tZero p

/-- A principal $G$-connection 1-form $\omega \in \Omega^1(P, \mathfrak{g})$: fiberwise linear,
    $G$-equivariant ($R_g^* \omega = \mathrm{Ad}_{g^{-1}} \circ \omega$), and reproducing
    fundamental vertical vectors ($\omega(\xi_P) = \xi$). -/
structure PrincipalConnection {G : LieGroupData.{u}} (P : PrincipalBundle G) where
  form : ∀ (p : P.space.Pt), P.space.Tan p → G.Alg
  form_zero : ∀ p, form p (P.space.tZero p) = G.algZero
  form_add : ∀ p (v w : P.space.Tan p), form p (P.space.tAdd v w) = G.algAdd (form p v) (form p w)
  form_neg : ∀ p (v : P.space.Tan p), form p (P.space.tNeg v) = G.algNeg (form p v)
  form_equiv : ∀ p (g : G.Carrier) (v : P.space.Tan p),
    form (P.act p g) (P.dAct g v) = G.Ad (G.inv g) (form p v)
  form_fund : ∀ p (ξ : G.Alg), form p (P.fund p ξ) = ξ

/-- A principal $H$-bundle $\pi_Q : Q \to S$ equipped with a left $G$-action lifting a left
    $G$-action on $S$ and commuting with the right $H$-action on $Q$. -/
structure EquivariantPrincipalBundle (G H : LieGroupData.{u}) where
  S : Type u
  actS : G.Carrier → S → S
  Q : PrincipalBundle H
  proj : Q.space.Pt → S
  proj_actH : ∀ q h, proj (Q.act q h) = proj q
  actG : G.Carrier → Q.space.Pt → Q.space.Pt
  proj_actG : ∀ g q, proj (actG g q) = actS g (proj q)
  actG_actH : ∀ g q h, actG g (Q.act q h) = Q.act (actG g q) h
  dActG : ∀ {q : Q.space.Pt} (g : G.Carrier), Q.space.Tan q → Q.space.Tan (actG g q)
  dActG_dActH : ∀ {q : Q.space.Pt} (g : G.Carrier) (h : H.Carrier) (v : Q.space.Tan q),
    Q.dAct h (dActG g v) =
      Eq.recOn (actG_actH g q h) (dActG g (Q.dAct h v))
  dActG_fundH : ∀ (g : G.Carrier) (q : Q.space.Pt) (ζ : H.Alg),
    dActG g (Q.fund q ζ) = Q.fund (actG g q) ζ
  fundG : ∀ (q : Q.space.Pt), G.Alg → Q.space.Tan q
  fundG_zero : ∀ q, fundG q G.algZero = Q.space.tZero q
  fundG_add : ∀ q ξ η, fundG q (G.algAdd ξ η) = Q.space.tAdd (fundG q ξ) (fundG q η)
  fundG_neg : ∀ q ξ, fundG q (G.algNeg ξ) = Q.space.tNeg (fundG q ξ)
  dActG_fundG : ∀ (g : G.Carrier) (q : Q.space.Pt) (ξ : G.Alg),
    dActG g (fundG q ξ) = fundG (actG g q) (G.Ad g ξ)
  dActH_fundG : ∀ (h : H.Carrier) (q : Q.space.Pt) (ξ : G.Alg),
    Q.dAct h (fundG q ξ) = fundG (Q.act q h) ξ

/-- A principal $H$-connection $\omega_Q$ on $Q$ is $G$-invariant if $L_g^* \omega_Q = \omega_Q$
    for all $g \in G$. -/
def IsGInvariantConnection {G H : LieGroupData.{u}}
    (EQ : EquivariantPrincipalBundle G H) (ωQ : PrincipalConnection EQ.Q) : Prop :=
  ∀ (g : G.Carrier) (q : EQ.Q.space.Pt) (v : EQ.Q.space.Tan q),
    ωQ.form (EQ.actG g q) (EQ.dActG g v) = ωQ.form q v

/-- Diagonal $G$-equivalence relation on $P \times S$ defining the associated base $P \times_G S$. -/
inductive AssocBaseRel {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) :
    (P.space.Pt × EQ.S) → (P.space.Pt × EQ.S) → Prop where
  | diag (p : P.space.Pt) (s : EQ.S) (g : G.Carrier) :
      AssocBaseRel P EQ (p, s) (P.act p (G.inv g), EQ.actS g s)

/-- The associated base space $P \times_G S$. -/
def AssocBase {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) : Type u :=
  Quot (AssocBaseRel P EQ)

/-- Diagonal $G$-equivalence relation on $P \times Q$ defining the associated total space
    $P \times_G Q$. -/
inductive AssocTotalRel {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) :
    (P.space.Pt × EQ.Q.space.Pt) → (P.space.Pt × EQ.Q.space.Pt) → Prop where
  | diag (p : P.space.Pt) (q : EQ.Q.space.Pt) (g : G.Carrier) :
      AssocTotalRel P EQ (p, q) (P.act p (G.inv g), EQ.actG g q)

/-- The associated total space $P \times_G Q$. -/
def AssocTotal {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) : Type u :=
  Quot (AssocTotalRel P EQ)

/-- The canonical projection $\pi : P \times_G Q \to P \times_G S$, $\pi([p, q]) = [p, \pi_Q(q)]$. -/
def assocProj {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) :
    AssocTotal P EQ → AssocBase P EQ :=
  Quot.lift
    (fun pq => Quot.mk (AssocBaseRel P EQ) (pq.1, EQ.proj pq.2))
    (fun _ _ hrel =>
      match hrel with
      | AssocTotalRel.diag p q g =>
        Eq.trans
          (Quot.sound (AssocBaseRel.diag p (EQ.proj q) g))
          (congrArg (fun s => Quot.mk (AssocBaseRel P EQ) (P.act p (G.inv g), s))
            (EQ.proj_actG g q).symm))

/-- The induced right $H$-action on $P \times_G Q$, $[p, q] \cdot h = [p, q \cdot h]$. -/
def assocActH {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) :
    AssocTotal P EQ → H.Carrier → AssocTotal P EQ :=
  fun x h =>
    Quot.lift
      (fun pq => Quot.mk (AssocTotalRel P EQ) (pq.1, EQ.Q.act pq.2 h))
      (fun _ _ hrel =>
        match hrel with
        | AssocTotalRel.diag p q g =>
          Eq.trans
            (Quot.sound (AssocTotalRel.diag p (EQ.Q.act q h) g))
            (congrArg (fun q' => Quot.mk (AssocTotalRel P EQ) (P.act p (G.inv g), q'))
              (EQ.actG_actH g q h)))
      x

/-- Raw tangent vector $(p, q, v_p, v_q) \in T(P \times Q)$. -/
structure RawAssocTan {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) where
  p : P.space.Pt
  q : EQ.Q.space.Pt
  vp : P.space.Tan p
  vq : EQ.Q.space.Tan q

/-- Equivalence relation on $T(P \times Q)$ defining the quotient tangent bundle
    $T(P \times_G Q) = (T(P \times Q) / \mathcal{V}_G) / G$:
    - `diag`: diagonal $G$-equivariance $(p, q, v_p, v_q) \sim (p g^{-1}, g q, dR_{g^{-1}} v_p, dL_g v_q)$,
    - `orbit`: $G$-orbit vertical shift $(p, q, v_p, v_q) \sim (p, q, v_p - \xi_P(p), v_q + \xi_Q(q))$. -/
inductive AssocTanRel {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) :
    RawAssocTan P EQ → RawAssocTan P EQ → Prop where
  | diag (r : RawAssocTan P EQ) (g : G.Carrier) :
      AssocTanRel P EQ r
        ⟨P.act r.p (G.inv g), EQ.actG g r.q, P.dAct (G.inv g) r.vp, EQ.dActG g r.vq⟩
  | orbit (r : RawAssocTan P EQ) (ξ : G.Alg) :
      AssocTanRel P EQ r
        ⟨r.p, r.q,
          P.space.tAdd r.vp (P.space.tNeg (P.fund r.p ξ)),
          EQ.Q.space.tAdd r.vq (EQ.fundG r.q ξ)⟩

/-- The tangent bundle $T(P \times_G Q)$ of the associated principal $H$-bundle. -/
def AssocTan {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) : Type u :=
  Quot (AssocTanRel P EQ)

/-- Quotient projection $T(P \times Q) \to T(P \times_G Q)$. -/
def assocTanMk {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H)
    (p : P.space.Pt) (q : EQ.Q.space.Pt) (vp : P.space.Tan p) (vq : EQ.Q.space.Tan q) :
    AssocTan P EQ :=
  Quot.mk (AssocTanRel P EQ) ⟨p, q, vp, vq⟩

/-- Induced right $H$-differential on $T(P \times_G Q)$,
    $dR_h([p, q, v_p, v_q]) = [p, q \cdot h, v_p, dR_h^Q(v_q)]$. -/
def assocDActH {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) :
    AssocTan P EQ → H.Carrier → AssocTan P EQ :=
  fun τ h =>
    Quot.lift
      (fun r => assocTanMk P EQ r.p (EQ.Q.act r.q h) r.vp (EQ.Q.dAct h r.vq))
      (fun r _ hrel =>
        match hrel with
        | AssocTanRel.diag _ g =>
          Eq.trans
            (Quot.sound
              (AssocTanRel.diag ⟨r.p, EQ.Q.act r.q h, r.vp, EQ.Q.dAct h r.vq⟩ g))
            (congrArg (Quot.mk (AssocTanRel P EQ))
              (Eq.trans
                (Eq.recOn (motive := fun q₂ hq =>
                    RawAssocTan.mk (P := P) (EQ := EQ)
                      (P.act r.p (G.inv g)) (EQ.actG g (EQ.Q.act r.q h))
                      (P.dAct (G.inv g) r.vp) (EQ.dActG g (EQ.Q.dAct h r.vq)) =
                    RawAssocTan.mk (P := P) (EQ := EQ)
                      (P.act r.p (G.inv g)) q₂ (P.dAct (G.inv g) r.vp)
                      (Eq.recOn hq (EQ.dActG g (EQ.Q.dAct h r.vq))))
                  (EQ.actG_actH g r.q h) rfl)
                (congrArg (fun v => RawAssocTan.mk (P := P) (EQ := EQ)
                    (P.act r.p (G.inv g)) (EQ.Q.act (EQ.actG g r.q) h)
                    (P.dAct (G.inv g) r.vp) v)
                  (EQ.dActG_dActH g h r.vq).symm)))
        | AssocTanRel.orbit _ ξ =>
          Eq.trans
            (Quot.sound
              (AssocTanRel.orbit ⟨r.p, EQ.Q.act r.q h, r.vp, EQ.Q.dAct h r.vq⟩ ξ))
            (congrArg (fun v => assocTanMk P EQ r.p (EQ.Q.act r.q h)
                (P.space.tAdd r.vp (P.space.tNeg (P.fund r.p ξ))) v)
              (Eq.trans
                (congrArg (EQ.Q.space.tAdd (EQ.Q.dAct h r.vq)) (EQ.dActH_fundG h r.q ξ).symm)
                (EQ.Q.dAct_add h r.vq (EQ.fundG r.q ξ)).symm)))
      τ

/-- Induced $H$-fundamental vertical vector field on $P \times_G Q$,
    $\zeta_{P \times_G Q}([p, q]) = [p, q, 0, \zeta_Q(q)]$. -/
def assocFundH {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) :
    AssocTotal P EQ → H.Alg → AssocTan P EQ :=
  fun x ζ =>
    Quot.lift
      (fun pq => assocTanMk P EQ pq.1 pq.2 (P.space.tZero pq.1) (EQ.Q.fund pq.2 ζ))
      (fun _ _ hrel =>
        match hrel with
        | AssocTotalRel.diag p q g =>
          Eq.trans
            (Quot.sound
              (AssocTanRel.diag ⟨p, q, P.space.tZero p, EQ.Q.fund q ζ⟩ g))
            (congrArg (Quot.mk (AssocTanRel P EQ))
              (Eq.trans
                (congrArg (fun vp => RawAssocTan.mk (P := P) (EQ := EQ)
                    (P.act p (G.inv g)) (EQ.actG g q) vp (EQ.dActG g (EQ.Q.fund q ζ)))
                  (P.dAct_zero (G.inv g)))
                (congrArg (fun vq => RawAssocTan.mk (P := P) (EQ := EQ)
                    (P.act p (G.inv g)) (EQ.actG g q) (P.space.tZero (P.act p (G.inv g))) vq)
                  (EQ.dActG_fundH g q ζ)))))
      x

/-- A principal $H$-connection 1-form $\tilde{\omega} \in \Omega^1(P \times_G Q, \mathfrak{h})$
    on the associated principal $H$-bundle $P \times_G Q \to P \times_G S$. -/
structure AssocPrincipalConnection {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H) where
  form : AssocTan P EQ → H.Alg
  form_zero : ∀ p q,
    form (assocTanMk P EQ p q (P.space.tZero p) (EQ.Q.space.tZero q)) = H.algZero
  form_add : ∀ p q (vp₁ vp₂ : P.space.Tan p) (vq₁ vq₂ : EQ.Q.space.Tan q),
    form (assocTanMk P EQ p q (P.space.tAdd vp₁ vp₂) (EQ.Q.space.tAdd vq₁ vq₂)) =
    H.algAdd (form (assocTanMk P EQ p q vp₁ vq₁)) (form (assocTanMk P EQ p q vp₂ vq₂))
  form_neg : ∀ p q (vp : P.space.Tan p) (vq : EQ.Q.space.Tan q),
    form (assocTanMk P EQ p q (P.space.tNeg vp) (EQ.Q.space.tNeg vq)) =
    H.algNeg (form (assocTanMk P EQ p q vp vq))
  form_equiv : ∀ (τ : AssocTan P EQ) (h : H.Carrier),
    form (assocDActH P EQ τ h) = H.Ad (H.inv h) (form τ)
  form_fund : ∀ (x : AssocTotal P EQ) (ζ : H.Alg),
    form (assocFundH P EQ x ζ) = ζ

/-- **Main Theorem (MathOverflow 391421):**
    Given a principal $G$-bundle $P$ with a principal $G$-connection $\omega_P$, and a principal
    $H$-bundle $\pi_Q : Q \to S$ with a lifted left $G$-action commuting with $H$ and a
    $G$-invariant principal $H$-connection $\omega_Q$:
    1. `assocActH` defines a right $H$-action on $P \times_G Q$ preserving the projection
       $\pi : P \times_G Q \to P \times_G S$;
    2. There exists a **unique** principal $H$-connection $\tilde{\omega}$ on
       $P \times_G Q \to P \times_G S$ whose evaluation on all $P$-horizontal vectors
       ($\omega_P(v_p) = 0$) agrees with $\omega_Q(v_q)$. -/
theorem main :
    ∀ (G H : LieGroupData.{u}) (P : PrincipalBundle G)
      (EQ : EquivariantPrincipalBundle G H)
      (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q),
      IsGInvariantConnection EQ ωQ →
      (∀ x : AssocTotal P EQ, assocActH P EQ x H.one = x) ∧
      (∀ (x : AssocTotal P EQ) (h₁ h₂ : H.Carrier),
        assocActH P EQ (assocActH P EQ x h₁) h₂ = assocActH P EQ x (H.mul h₁ h₂)) ∧
      (∀ (x : AssocTotal P EQ) (h : H.Carrier),
        assocProj P EQ (assocActH P EQ x h) = assocProj P EQ x) ∧
      (∃ ω : AssocPrincipalConnection P EQ,
        (∀ p q vp vq, ωP.form p vp = G.algZero →
          ω.form (assocTanMk P EQ p q vp vq) = ωQ.form q vq) ∧
        (∀ ω' : AssocPrincipalConnection P EQ,
          (∀ p q vp vq, ωP.form p vp = G.algZero →
            ω'.form (assocTanMk P EQ p q vp vq) = ωQ.form q vq) →
          ω' = ω)) := by
  sorry

end OMA.S_mo_391421
