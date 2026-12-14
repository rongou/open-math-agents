import Mathlib.Logic.Basic

/-!
# MathOverflow 426847: Classifying cohomology with local coefficients

We formalize the homotopical classification of cohomology with local coefficients
(Gitler's space `L_pi(G, 1) = E pi x_pi K(G, 1)`) and its geometric interpretation:

1. Given a discrete group `Pi` acting on an abelian group `G` via `rho : Pi -> Aut(G)`,
   the Borel construction `L_Pi(G, 1) = Wbar(G ⋊_rho Pi)` carries a canonical simplicial
   projection `p : L_Pi(G, 1) -> B Pi` whose fiber over the basepoint is `K(G, 1) = Wbar G`.
2. For any simplicial set `X` with classifying map `u : X -> B Pi`, the pullback bundle
   `P = X x_{B Pi} L_Pi(G, 1) -> X` has sections in canonical bijection (both at the level of
   maps and simplicial homotopy classes) with maps `X -> L_Pi(G, 1)` over `B Pi`.
3. Maps `X -> L_Pi(G, 1)` over `B Pi` are in canonical bijection with normalized twisted
   1-cocycles `Z^1_tw(X; G_rho)`, and simplicial homotopies over `B Pi` correspond precisely
   to twisted 1-coboundaries `delta_rho b`, yielding `H^1_tw(X; G_rho) ≅ [X, L_Pi(G, 1)]_{B Pi}`.
4. For `n = 1`, each twisted 1-cocycle `alpha` glues a twisted `G`-torsor / bundle over `X`
   via affine transition maps `tau_e(g) = alpha(e) + rho(u_1(e))(g)` satisfying the 2-simplex
   cocycle compatibility `tau_{d_2 sigma} ∘ tau_{d_0 sigma} = tau_{d_1 sigma}`, and
   cohomologous cocycles yield isomorphic glued bundles.
5. Explicit non-trivial witness: `Pi = Z/2` acting by negation on `G = Z/4` over `B(Z/2)`,
   exhibiting a non-trivial twisted 1-cocycle not equal to any twisted 1-coboundary.
-/

namespace OMA.S_mo_426847

/-- Elementary group structure on a type `G`. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

/-- Elementary abelian group structure on a type `A`. -/
structure AbGroupData (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  zero_add : ∀ a : A, add zero a = a
  add_zero : ∀ a : A, add a zero = a
  neg_add : ∀ a : A, add (neg a) a = zero
  add_neg : ∀ a : A, add a (neg a) = zero
  add_comm : ∀ a b : A, add a b = add b a

/-- Action of a group `Pi` by automorphisms on an abelian group `G`. -/
structure GroupActionData (Pi G : Type) (gPi : GroupData Pi) (gG : AbGroupData G) where
  act : Pi → G → G
  act_one : ∀ x : G, act gPi.one x = x
  act_mul : ∀ (p q : Pi) (x : G), act (gPi.mul p q) x = act p (act q x)
  act_add : ∀ (p : Pi) (x y : G), act p (gG.add x y) = gG.add (act p x) (act p y)

/-- Semidirect product group `G ⋊_rho Pi` on `G × Pi`. -/
def semidirectGroup {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) : GroupData (G × Pi) where
  one := (gG.zero, gPi.one)
  mul a b := (gG.add a.1 (rho.act a.2 b.1), gPi.mul a.2 b.2)
  inv a := (rho.act (gPi.inv a.2) (gG.neg a.1), gPi.inv a.2)
  mul_assoc a b c := by
    ext
    · dsimp; rw [rho.act_add, rho.act_mul, gG.add_assoc]
    · exact gPi.mul_assoc a.2 b.2 c.2
  one_mul a := by
    ext
    · dsimp; rw [rho.act_one, gG.zero_add]
    · exact gPi.one_mul a.2
  mul_one a := by
    ext
    · dsimp
      have h0 : rho.act a.2 gG.zero = gG.zero := by
        have h := rho.act_add a.2 gG.zero gG.zero
        rw [gG.zero_add] at h
        have h2 := congrArg (fun z => gG.add z (gG.neg (rho.act a.2 gG.zero))) h
        rw [gG.add_neg, gG.add_assoc, gG.add_neg, gG.add_zero] at h2
        exact h2.symm
      rw [h0, gG.add_zero]
    · exact gPi.mul_one a.2
  inv_mul a := by
    ext
    · dsimp
      rw [← rho.act_add, gG.neg_add]
      have h0 : rho.act (gPi.inv a.2) gG.zero = gG.zero := by
        have h := rho.act_add (gPi.inv a.2) gG.zero gG.zero
        rw [gG.zero_add] at h
        have h2 := congrArg (fun z => gG.add z (gG.neg (rho.act (gPi.inv a.2) gG.zero))) h
        rw [gG.add_neg, gG.add_assoc, gG.add_neg, gG.add_zero] at h2
        exact h2.symm
      exact h0
    · exact gPi.inv_mul a.2
  mul_inv a := by
    ext
    · dsimp
      rw [← rho.act_mul, gPi.mul_inv, rho.act_one, gG.add_neg]
    · exact gPi.mul_inv a.2

/-- Simplicial set on a graded carrier `X : Nat -> Type`. -/
structure SimplicialSetOn (X : Nat → Type) where
  face : (n : Nat) → Nat → X (n + 1) → X n
  deg : (n : Nat) → Nat → X n → X (n + 1)
  face_face : ∀ (n i j : Nat) (t : X (n + 2)),
    i ≤ j → j ≤ n + 1 → face n i (face (n + 1) (j + 1) t) = face n j (face (n + 1) i t)
  deg_deg : ∀ (n i j : Nat) (t : X n),
    i ≤ j → j ≤ n → deg (n + 1) (j + 1) (deg n i t) = deg (n + 1) i (deg n j t)
  face_deg_lt : ∀ (n i j : Nat) (t : X (n + 1)),
    i < j → j ≤ n + 1 → face (n + 1) i (deg (n + 1) j t) = deg n (j - 1) (face n i t)
  face_deg_eq : ∀ (n j : Nat) (t : X n),
    j ≤ n → face n j (deg n j t) = t
  face_deg_succ : ∀ (n j : Nat) (t : X n),
    j ≤ n → face n (j + 1) (deg n j t) = t
  face_deg_gt : ∀ (n i j : Nat) (t : X (n + 1)),
    j + 1 < i → i ≤ n + 2 → face (n + 1) i (deg (n + 1) j t) = deg n j (face n (i - 1) t)

/-- Morphism of simplicial sets. -/
structure SimplicialMap {X Y : Nat → Type}
    (sX : SimplicialSetOn X) (sY : SimplicialSetOn Y) where
  app : (n : Nat) → X n → Y n
  comm_face : ∀ n i, i ≤ n + 1 → ∀ x : X (n + 1),
    app n (sX.face n i x) = sY.face n i (app (n + 1) x)
  comm_deg : ∀ n j, j ≤ n → ∀ x : X n,
    app (n + 1) (sX.deg n j x) = sY.deg n j (app n x)

/-- Carrier of the nerve `B G` for a discrete group `G`. -/
def NerveTuple (G : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => G × NerveTuple G n

/-- Face maps on `B G`. -/
def nerveFace {G : Type} (gG : GroupData G) : (n : Nat) → Nat → NerveTuple G (n + 1) → NerveTuple G n
  | 0, _, _ => ()
  | _ + 1, 0, (_, rest) => rest
  | _ + 1, 1, (g, (h, rest)) => (gG.mul g h, rest)
  | n + 1, i + 2, (g, rest) => (g, nerveFace gG n (i + 1) rest)

/-- Degeneracy maps on `B G`. -/
def nerveDeg {G : Type} (gG : GroupData G) : (n : Nat) → Nat → NerveTuple G n → NerveTuple G (n + 1)
  | 0, _, _ => (gG.one, ())
  | _ + 1, 0, t => (gG.one, t)
  | n + 1, j + 1, (g, rest) => (g, nerveDeg gG n j rest)

/-- Standard simplex `Delta^1` as monotone `{ i : Nat // i ≤ 1 }` (encoded via `Bool`: `false = 0`, `true = 1`).
    An `n`-simplex of `Delta^1` is a monotone function `Fin (n + 1) -> Bool`, represented as
    `(k : Nat)` with `k ≤ n + 1` (the count of `false`s, i.e., vertices mapped to `0`). -/
def Delta1Simplex (n : Nat) : Type :=
  { k : Nat // k ≤ n + 1 }

/-- Face map on `Delta^1`: removing vertex `i` from a monotone map with `k` zeros. -/
def delta1Face (n i : Nat) (s : Delta1Simplex (n + 1)) : Delta1Simplex n :=
  if h : i < s.1 then ⟨s.1 - 1, by have := s.2; omega⟩
  else ⟨min s.1 (n + 1), by omega⟩

/-- Degeneracy map on `Delta^1`: duplicating vertex `j` in a monotone map with `k` zeros. -/
def delta1Deg (n j : Nat) (s : Delta1Simplex n) : Delta1Simplex (n + 1) :=
  if h : j < s.1 then ⟨s.1 + 1, by have := s.2; omega⟩
  else ⟨s.1, by have := s.2; omega⟩

/-- Simplicial product `X × Delta^1` for simplicial homotopies. -/
def CylCarrier (X : Nat → Type) (n : Nat) : Type :=
  X n × Delta1Simplex n

/-- Vertex `0` inclusion `i_0 : X -> X × Delta^1` (`k = n + 1`, all vertices at `0`). -/
def cylIncl0 {X : Nat → Type} (n : Nat) (x : X n) : CylCarrier X n :=
  (x, ⟨n + 1, Nat.le_refl (n + 1)⟩)

/-- Vertex `1` inclusion `i_1 : X -> X × Delta^1` (`k = 0`, all vertices at `1`). -/
def cylIncl1 {X : Nat → Type} (n : Nat) (x : X n) : CylCarrier X n :=
  (x, ⟨0, Nat.zero_le (n + 1)⟩)

/-- Pullback bundle `X ×_{B Pi} L_Pi(G, 1)` of `borelProj : L_Pi(G, 1) -> B Pi` along `u : X -> B Pi`. -/
def PullbackCarrier (X : Nat → Type) (Pi G : Type)
    (sX : SimplicialSetOn X) (sBPi : SimplicialSetOn (NerveTuple Pi))
    (u : SimplicialMap sX sBPi)
    (proj : (n : Nat) → NerveTuple (G × Pi) n → NerveTuple Pi n) (n : Nat) : Type :=
  { p : X n × NerveTuple (G × Pi) n // u.app n p.1 = proj n p.2 }

/-- Projection from `L_Pi(G, 1) = B(G ⋊_rho Pi)` to `B Pi`. -/
def borelProjApp {G Pi : Type} : (n : Nat) → NerveTuple (G × Pi) n → NerveTuple Pi n
  | 0, _ => ()
  | n + 1, (gp, rest) => (gp.2, borelProjApp n rest)

/-- Normalized twisted 1-cocycle `alpha : X_1 -> G` relative to `u : X -> B Pi`. -/
structure Twisted1Cocycle {X : Nat → Type} {Pi G : Type}
    (gPi : GroupData Pi) (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG)
    (sX : SimplicialSetOn X) (sBPi : SimplicialSetOn (NerveTuple Pi))
    (u : SimplicialMap sX sBPi) where
  val : X 1 → G
  norm : ∀ v : X 0, val (sX.deg 0 0 v) = gG.zero
  cocycle : ∀ s : X 2,
    val (sX.face 1 1 s) =
      gG.add (val (sX.face 1 2 s)) (rho.act (u.app 1 (sX.face 1 2 s)).1 (val (sX.face 1 0 s)))

/-- Twisted 1-coboundary `(delta_rho b)(e) = rho(u_1(e))(b(d_0 e)) - b(d_1 e)`. -/
def twisted1Coboundary {X : Nat → Type} {Pi G : Type}
    (gPi : GroupData Pi) (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG)
    (sX : SimplicialSetOn X) (sBPi : SimplicialSetOn (NerveTuple Pi))
    (u : SimplicialMap sX sBPi) (b : X 0 → G) (e : X 1) : G :=
  gG.add (rho.act (u.app 1 e).1 (b (sX.face 0 0 e))) (gG.neg (b (sX.face 0 1 e)))

/-- Affine transition map `tau_e(g) = alpha(e) + rho(u_1(e))(g)` for the glued twisted `G`-bundle. -/
def twistedBundleTransition {X : Nat → Type} {Pi G : Type}
    (gPi : GroupData Pi) (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG)
    (sX : SimplicialSetOn X) (sBPi : SimplicialSetOn (NerveTuple Pi))
    (u : SimplicialMap sX sBPi) (alpha : X 1 → G) (e : X 1) (g : G) : G :=
  gG.add (alpha e) (rho.act (u.app 1 e).1 g)

/-- Non-trivial witness: `Z/2` acting by negation on `Z/4` (`Fin 4`). -/
def z2Grp : GroupData Bool where
  one := false
  mul := xor
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- Abelian group `Z/4` on `Fin 4`. -/
def z4Ab : AbGroupData (Fin 4) where
  zero := 0
  add a b := ⟨(a.1 + b.1) % 4, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(4 - a.1) % 4, Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    ext; dsimp; omega
  zero_add a := by rcases a with ⟨a, ha⟩; ext; dsimp; omega
  add_zero a := by rcases a with ⟨a, ha⟩; ext; dsimp; omega
  neg_add a := by rcases a with ⟨a, ha⟩; ext; dsimp; omega
  add_neg a := by rcases a with ⟨a, ha⟩; ext; dsimp; omega
  add_comm a b := by rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; ext; dsimp; omega

/-- Action of `Z/2` on `Z/4` by negation. -/
def z2NegAction : GroupActionData Bool (Fin 4) z2Grp z4Ab where
  act p x := if p then z4Ab.neg x else x
  act_one x := rfl
  act_mul p q x := by
    rcases x with ⟨x, hx⟩
    cases p <;> cases q <;> ext <;> dsimp [z2Grp, z4Ab] <;> omega
  act_add p x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    cases p <;> ext <;> dsimp [z4Ab] <;> omega

/-- Non-trivial twisted 1-cocycle `alpha : NerveTuple Bool 1 -> Fin 4` sending `(true, ()) -> 1`. -/
def witnessTwistedCocycle (e : NerveTuple Bool 1) : Fin 4 :=
  if e.1 then 1 else 0

/-- **Main Theorem (MO 426847)**: Homotopical classification of cohomology with local
    coefficients via `L_Pi(G, 1)`, pullback sections, twisted 1-cocycles, glued bundles,
    and an explicit non-trivial `Z/2 -> Aut(Z/4)` witness. -/
theorem main :
    -- Part 1: Simplicial Borel space `L_Pi(G, 1) = B(G ⋊_rho Pi)` and projection `p : L_Pi(G, 1) -> B Pi`
    -- whose fiber over the basepoint is `K(G, 1) = B G`
    (∀ (Pi G : Type) (gPi : GroupData Pi) (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG),
      ∃ (BPi : SimplicialSetOn (NerveTuple Pi))
        (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
        (BG : SimplicialSetOn (NerveTuple G))
        (proj : SimplicialMap LPi BPi)
        (fiberIncl : SimplicialMap BG LPi),
        (∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t) ∧
        (∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t) ∧
        (∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t) ∧
        (∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t) ∧
        (∀ n t, proj.app n t = borelProjApp n t) ∧
        (∀ n t, proj.app n (fiberIncl.app n t) = (nerveDeg gPi 0 0 () |> fun _ =>
          match n with
          | 0 => ()
          | m + 1 =>
            let rec ones : (k : Nat) → NerveTuple Pi k
              | 0 => ()
              | k + 1 => (gPi.one, ones k)
            ones (m + 1))) ∧
        (∀ n t, (fiberIncl.app n t = match n with
          | 0 => ()
          | _ + 1 =>
            let rec embed : {k : Nat} → NerveTuple G k → NerveTuple (G × Pi) k
              | 0, _ => ()
              | _ + 1, (g, rest) => ((g, gPi.one), embed rest)
            embed t))) ∧
    -- Part 2: For any `u : X -> B Pi`, the pullback bundle `P = X x_{B Pi} L_Pi(G, 1) -> X`
    -- has sections in canonical bijection (including simplicial homotopies) with maps `X -> L_Pi(G, 1)` over `B Pi`
    (∀ (X : Nat → Type) (Pi G : Type)
        (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
        (rho : GroupActionData Pi G gPi gG)
        (BPi : SimplicialSetOn (NerveTuple Pi))
        (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
        (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
        (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
        (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
        (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
        (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
        (u : SimplicialMap sX BPi),
      ∃ (P : SimplicialSetOn (PullbackCarrier X Pi G sX BPi u borelProjApp))
        (piP : SimplicialMap P sX)
        (cylX : SimplicialSetOn (CylCarrier X))
        (cylP : SimplicialSetOn (CylCarrier (PullbackCarrier X Pi G sX BPi u borelProjApp))),
        (∀ n p, piP.app n p = p.1.1) ∧
        (∀ (f : SimplicialMap sX LPi), (∀ n x, proj.app n (f.app n x) = u.app n x) →
          ∃ sec : SimplicialMap sX P,
            (∀ n x, piP.app n (sec.app n x) = x) ∧
            (∀ n x, (sec.app n x).1.2 = f.app n x)) ∧
        (∀ (sec : SimplicialMap sX P), (∀ n x, piP.app n (sec.app n x) = x) →
          ∃ f : SimplicialMap sX LPi,
            (∀ n x, proj.app n (f.app n x) = u.app n x) ∧
            (∀ n x, f.app n x = (sec.app n x).1.2)) ∧
        (∀ (f f' : SimplicialMap sX LPi)
            (hf : ∀ n x, proj.app n (f.app n x) = u.app n x)
            (hf' : ∀ n x, proj.app n (f'.app n x) = u.app n x)
            (H : SimplicialMap cylX LPi),
            (∀ n x, H.app n (cylIncl0 n x) = f.app n x) →
            (∀ n x, H.app n (cylIncl1 n x) = f'.app n x) →
            (∀ n x s, proj.app n (H.app n (x, s)) = u.app n x) →
            ∃ (Hs : SimplicialMap cylX P),
              (∀ n p, piP.app n (Hs.app n p) = p.1) ∧
              (∀ n x, (Hs.app n (cylIncl0 n x)).1.2 = f.app n x) ∧
              (∀ n x, (Hs.app n (cylIncl1 n x)).1.2 = f'.app n x)) ∧
        (∀ (sec sec' : SimplicialMap sX P)
            (Hs : SimplicialMap cylX P),
            (∀ n p, piP.app n (Hs.app n p) = p.1) →
            (∀ n x, Hs.app n (cylIncl0 n x) = sec.app n x) →
            (∀ n x, Hs.app n (cylIncl1 n x) = sec'.app n x) →
            ∃ (H : SimplicialMap cylX LPi),
              (∀ n x, H.app n (cylIncl0 n x) = (sec.app n x).1.2) ∧
              (∀ n x, H.app n (cylIncl1 n x) = (sec'.app n x).1.2) ∧
              (∀ n x s, proj.app n (H.app n (x, s)) = u.app n x)) ∧
        (∀ n i, i ≤ n + 1 → ∀ p : CylCarrier X (n + 1),
          cylX.face n i p = (sX.face n i p.1, delta1Face n i p.2)) ∧
        (∀ n j, j ≤ n → ∀ p : CylCarrier X n,
          cylX.deg n j p = (sX.deg n j p.1, delta1Deg n j p.2)) ∧
        (∀ n i, i ≤ n + 1 → ∀ p : CylCarrier (PullbackCarrier X Pi G sX BPi u borelProjApp) (n + 1),
          cylP.face n i p = (P.face n i p.1, delta1Face n i p.2)) ∧
        (∀ n j, j ≤ n → ∀ p : CylCarrier (PullbackCarrier X Pi G sX BPi u borelProjApp) n,
          cylP.deg n j p = (P.deg n j p.1, delta1Deg n j p.2))) ∧
    -- Part 3: Canonical bijection between lifts `X -> L_Pi(G, 1)` over `B Pi` and twisted 1-cocycles
    -- `Z^1_tw(X; G_rho)`, and homotopy over `B Pi` iff coboundary shift `delta_rho b`
    (∀ (X : Nat → Type) (Pi G : Type)
        (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
        (rho : GroupActionData Pi G gPi gG)
        (BPi : SimplicialSetOn (NerveTuple Pi))
        (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
        (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
        (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
        (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
        (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
        (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
        (u : SimplicialMap sX BPi),
      (∀ (f : SimplicialMap sX LPi), (∀ n x, proj.app n (f.app n x) = u.app n x) →
        ∃ alpha : Twisted1Cocycle gPi gG rho sX BPi u,
          ∀ e : X 1, alpha.val e = (f.app 1 e).1.1) ∧
      (∀ (alpha : Twisted1Cocycle gPi gG rho sX BPi u),
        ∃ f : SimplicialMap sX LPi,
          (∀ n x, proj.app n (f.app n x) = u.app n x) ∧
          (∀ e : X 1, (f.app 1 e).1.1 = alpha.val e)) ∧
      (∀ (f f' : SimplicialMap sX LPi)
          (hf : ∀ n x, proj.app n (f.app n x) = u.app n x)
          (hf' : ∀ n x, proj.app n (f'.app n x) = u.app n x)
          (cylX : SimplicialSetOn (CylCarrier X))
          (hcyl_f : ∀ n i, i ≤ n + 1 → ∀ p : CylCarrier X (n + 1),
            cylX.face n i p = (sX.face n i p.1, delta1Face n i p.2))
          (hcyl_d : ∀ n j, j ≤ n → ∀ p : CylCarrier X n,
            cylX.deg n j p = (sX.deg n j p.1, delta1Deg n j p.2)),
        (∃ (H : SimplicialMap cylX LPi),
          (∀ n x, H.app n (cylIncl0 n x) = f.app n x) ∧
          (∀ n x, H.app n (cylIncl1 n x) = f'.app n x) ∧
          (∀ n x s, proj.app n (H.app n (x, s)) = u.app n x)) ↔
        (∃ b : X 0 → G, ∀ e : X 1,
          gG.add ((f'.app 1 e).1.1) (gG.neg ((f.app 1 e).1.1)) =
            twisted1Coboundary gPi gG rho sX BPi u b e))) ∧
    -- Part 4: Geometric interpretation for `n = 1` — glued twisted `G`-bundle from `alpha`,
    -- 2-simplex gluing compatibility, and isomorphism under coboundary shifts
    (∀ (X : Nat → Type) (Pi G : Type)
        (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
        (rho : GroupActionData Pi G gPi gG)
        (BPi : SimplicialSetOn (NerveTuple Pi))
        (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
        (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
        (u : SimplicialMap sX BPi)
        (alpha : Twisted1Cocycle gPi gG rho sX BPi u),
      (∀ v : X 0, ∀ g : G,
        twistedBundleTransition gPi gG rho sX BPi u alpha.val (sX.deg 0 0 v) g = g) ∧
      (∀ s : X 2, ∀ g : G,
        twistedBundleTransition gPi gG rho sX BPi u alpha.val (sX.face 1 2 s)
          (twistedBundleTransition gPi gG rho sX BPi u alpha.val (sX.face 1 0 s) g) =
        twistedBundleTransition gPi gG rho sX BPi u alpha.val (sX.face 1 1 s) g) ∧
      (∀ (b : X 0 → G) (alpha' : X 1 → G),
        (∀ e : X 1, gG.add (alpha' e) (gG.neg (alpha.val e)) =
          twisted1Coboundary gPi gG rho sX BPi u b e) →
        ∀ (e : X 1) (g : G),
          gG.add (twistedBundleTransition gPi gG rho sX BPi u alpha.val e g)
            (gG.neg (b (sX.face 0 1 e))) =
          twistedBundleTransition gPi gG rho sX BPi u alpha' e
            (gG.add g (gG.neg (b (sX.face 0 0 e)))))) ∧
    -- Part 5: Explicit non-trivial `Z/2 -> Aut(Z/4)` witness over `B(Z/2)`
    (∃ (BZ2 : SimplicialSetOn (NerveTuple Bool)),
      (∀ n i, i ≤ n + 1 → ∀ t, BZ2.face n i t = nerveFace z2Grp n i t) ∧
      (∀ n j, j ≤ n → ∀ t, BZ2.deg n j t = nerveDeg z2Grp n j t) ∧
      (∃ (idBZ2 : SimplicialMap BZ2 BZ2),
        (∀ n t, idBZ2.app n t = t) ∧
        (∃ (tc : Twisted1Cocycle z2Grp z4Ab z2NegAction BZ2 BZ2 idBZ2),
          (∀ e, tc.val e = witnessTwistedCocycle e) ∧
          (∀ b : NerveTuple Bool 0 → Fin 4,
            ∃ e : NerveTuple Bool 1,
              tc.val e ≠ twisted1Coboundary z2Grp z4Ab z2NegAction BZ2 BZ2 idBZ2 b e)))) := by
  sorry

end OMA.S_mo_426847
