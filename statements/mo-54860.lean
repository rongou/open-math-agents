import Mathlib.Logic.Basic

/-!
# Quotients of Abstract Tropical Curves by Automorphism Groups (`mo-54860`)

An abstract tropical curve `Γ` is modeled combinatorially as a finite weighted half-edge
graph (with bounded edges paired by a fixed-point-free involution `opp`, unbounded legs where
`opp h = none`, positive integer edge weights, and no finite leaves: every finite vertex has
valence at least `2`).

When a group `G` acts on `Γ` by automorphisms, a finite leaf (valence-1 finite point) in the
quotient `Γ / G` arises in exactly two ways:
1. An element `g ∈ G` inverts a bounded edge `{h, h'}` (`g · h = h'`), folding the edge at
   its midpoint into a valence-1 dead end.
2. The vertex stabilizer `G_u = {g ∈ G | g · u = u}` acts transitively on the star
   `Star(u) = {h | anchor h = u}`, collapsing all incident half-edges of `u` into a single
   quotient half-edge (quotient valence `1`).

This file formalizes from first principles:
1. The exact `↔` characterization: the quotient `Γ / G` has no finite leaves (no folded edges
   and global quotient valence `≥ 2` at every vertex orbit `[u]`) if and only if `G` has no
   edge inversions and no vertex stabilizer acts transitively on its star.
2. Sufficient conditions: any vertex-free, inversion-free action yields a valid quotient; any
   element of odd order (`g^{2m+1} = e`) cannot invert a bounded edge, so every vertex-free
   action of an odd-order group preserves the abstract tropical curve property.
3. Preservation of connectedness from `Γ` to `Γ / G`.
4. Four explicit witnesses directly answering `mo-54860`:
   - Genus-1 4-cycle modulo `ℤ/2ℤ` rotation (valid quotient, no finite leaves),
   - Genus-0 4-leg star modulo `ℤ/2ℤ` leg-pair swap (valid quotient despite fixed vertex),
   - Genus-1 4-cycle modulo vertex-fixing reflection (fails by transitive vertex stabilizer),
   - Genus-1 4-cycle modulo edge-inverting reflection (fails by folded edge midpoints despite
     being vertex-free).
-/

namespace OMA.S_mo_54860

/-- A finite abstract tropical curve represented by vertices `Fin numV` and half-edges
`Fin numH`. Each half-edge has an anchor vertex, a positive integer weight, and an optional
opposite half-edge (`none` = unbounded leg, `some h'` = bounded edge). Every finite vertex
has valence at least `2` (no finite leaves). -/
structure TropicalCurve where
  numV : Nat
  numH : Nat
  anchor : Fin numH → Fin numV
  weight : Fin numH → Nat
  opp : Fin numH → Option (Fin numH)
  hweight_pos : ∀ h : Fin numH, 1 ≤ weight h
  hopp_symm : ∀ h h' : Fin numH, opp h = some h' → opp h' = some h
  hopp_ne : ∀ h h' : Fin numH, opp h = some h' → h ≠ h'
  hopp_weight : ∀ h h' : Fin numH, opp h = some h' → weight h' = weight h
  hno_leaves : ∀ u : Fin numV, ∃ h1 h2 : Fin numH,
    anchor h1 = u ∧ anchor h2 = u ∧ h1 ≠ h2

/-- A group structure on a type `G`. -/
structure GroupOps (G : Type) where
  e : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul e a = a
  mul_one : ∀ a : G, mul a e = a
  inv_mul : ∀ a : G, mul (inv a) a = e
  mul_inv : ∀ a : G, mul a (inv a) = e

/-- Natural-number power in a group `G`. -/
def GroupOps.pow {G : Type} (grp : GroupOps G) (g : G) : Nat → G
  | 0 => grp.e
  | n + 1 => grp.mul (grp.pow g n) g

/-- An automorphism action of a group `G` on an abstract tropical curve `Γ`. -/
structure CurveAction (Γ : TropicalCurve) {G : Type} (grp : GroupOps G) where
  actV : G → Fin Γ.numV → Fin Γ.numV
  actH : G → Fin Γ.numH → Fin Γ.numH
  actV_one : ∀ u, actV grp.e u = u
  actV_mul : ∀ g1 g2 u, actV (grp.mul g1 g2) u = actV g1 (actV g2 u)
  actH_one : ∀ h, actH grp.e h = h
  actH_mul : ∀ g1 g2 h, actH (grp.mul g1 g2) h = actH g1 (actH g2 h)
  act_anchor : ∀ g h, actV g (Γ.anchor h) = Γ.anchor (actH g h)
  act_weight : ∀ g h, Γ.weight (actH g h) = Γ.weight h
  act_opp : ∀ g h h', Γ.opp h = some h' → Γ.opp (actH g h) = some (actH g h')

/-- Two vertices lie in the same `G`-orbit. -/
def sameVOrbit {Γ : TropicalCurve} {G : Type} {grp : GroupOps G}
    (act : CurveAction Γ grp) (u1 u2 : Fin Γ.numV) : Prop :=
  ∃ g : G, act.actV g u1 = u2

/-- Two half-edges lie in the same `G`-orbit. -/
def sameHOrbit {Γ : TropicalCurve} {G : Type} {grp : GroupOps G}
    (act : CurveAction Γ grp) (h1 h2 : Fin Γ.numH) : Prop :=
  ∃ g : G, act.actH g h1 = h2

/-- Global quotient condition for `Γ / G` to have no finite leaves:
(1) no bounded edge is inverted by any `g ∈ G` (no folded midpoint leaves), and
(2) every vertex orbit `[u]` has at least two distinct global half-edge orbits incident to
    it (global quotient valence `≥ 2`). -/
def QuotientHasNoFiniteLeaves {Γ : TropicalCurve} {G : Type} {grp : GroupOps G}
    (act : CurveAction Γ grp) : Prop :=
  (∀ (g : G) (h h' : Fin Γ.numH), Γ.opp h = some h' → act.actH g h ≠ h') ∧
  (∀ u : Fin Γ.numV, ∃ h1 h2 : Fin Γ.numH,
    sameVOrbit act (Γ.anchor h1) u ∧
    sameVOrbit act (Γ.anchor h2) u ∧
    ¬ sameHOrbit act h1 h2)

/-- Local stabilizer criterion: the stabilizer `G_u` does not act transitively on `Star(u)`,
i.e., there exist two half-edges anchored at `u` in distinct `G_u`-orbits. -/
def HasTwoStabilizerOrbits {Γ : TropicalCurve} {G : Type} {grp : GroupOps G}
    (act : CurveAction Γ grp) (u : Fin Γ.numV) : Prop :=
  ∃ h1 h2 : Fin Γ.numH,
    Γ.anchor h1 = u ∧ Γ.anchor h2 = u ∧
    ∀ g : G, act.actV g u = u → act.actH g h1 ≠ h2

/-- Adjacency of two vertices in `Γ` via a bounded edge. -/
def Adj (Γ : TropicalCurve) (u v : Fin Γ.numV) : Prop :=
  ∃ h h' : Fin Γ.numH, Γ.anchor h = u ∧ Γ.anchor h' = v ∧ Γ.opp h = some h'

/-- Reachability by a finite path of bounded edges in `Γ`. -/
inductive PathIn (Γ : TropicalCurve) : Fin Γ.numV → Fin Γ.numV → Prop where
  | refl (u : Fin Γ.numV) : PathIn Γ u u
  | step {u v w : Fin Γ.numV} : Adj Γ u v → PathIn Γ v w → PathIn Γ u w

/-- Reachability by a finite path of quotient edges in `Γ / G`. -/
inductive QuotientPath {Γ : TropicalCurve} {G : Type} {grp : GroupOps G}
    (act : CurveAction Γ grp) : Fin Γ.numV → Fin Γ.numV → Prop where
  | orbit {u v : Fin Γ.numV} : sameVOrbit act u v → QuotientPath act u v
  | step {u v w : Fin Γ.numV} :
      (∃ u' v', sameVOrbit act u u' ∧ sameVOrbit act v v' ∧ Adj Γ u' v') →
      QuotientPath act v w → QuotientPath act u w

/-- The group `ℤ/2ℤ` represented on `Bool` (`false` = identity, `true` = involution). -/
def z2Group : GroupOps Bool where
  e := false
  mul := xor
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul := by intro a; cases a <;> rfl
  mul_inv := by intro a; cases a <;> rfl

/-- Main theorem for `mo-54860`:
1. Exact characterization: `Γ / G` has no finite leaves iff `G` has no edge inversions and
   every vertex has at least two stabilizer orbits in its star.
2. Vertex-free, inversion-free actions always yield quotients with no finite leaves.
3. Odd-order non-folding theorem: no element `g` with `g^{2m+1} = e` can invert a bounded
   edge, so any vertex-free action where every element has odd order yields a valid quotient.
4. Connectedness preservation from `Γ` to `Γ / G`.
5. Four explicit `ℤ/2ℤ` witnesses: genus-1 rotation (valid), genus-0 leg-pair swap with fixed
   vertex (valid), vertex-fixing reflection (fails), and edge-inverting vertex-free reflection
   (fails). -/
theorem main :
    (∀ (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp),
      QuotientHasNoFiniteLeaves act ↔
        (∀ (g : G) (h h' : Fin Γ.numH), Γ.opp h = some h' → act.actH g h ≠ h') ∧
        (∀ u : Fin Γ.numV, HasTwoStabilizerOrbits act u)) ∧
    (∀ (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp),
      (∀ g u, act.actV g u = u → g = grp.e) →
      (∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') →
      QuotientHasNoFiniteLeaves act) ∧
    (∀ (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp),
      (∀ g : G, ∃ m : Nat, grp.pow g (2 * m + 1) = grp.e) →
      (∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') ∧
      ((∀ g u, act.actV g u = u → g = grp.e) → QuotientHasNoFiniteLeaves act)) ∧
    (∀ (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp),
      (∀ u v : Fin Γ.numV, PathIn Γ u v) →
      (∀ u v : Fin Γ.numV, QuotientPath act u v)) ∧
    (∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧ (∃ u, act.actV true u ≠ u) ∧ QuotientHasNoFiniteLeaves act) ∧
    (∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 1 ∧ (∃ h, act.actH true h ≠ h) ∧ QuotientHasNoFiniteLeaves act) ∧
    (∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧
      (∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') ∧
      ¬ QuotientHasNoFiniteLeaves act) ∧
    (∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧
      (∀ g u, act.actV g u = u → g = false) ∧
      ¬ QuotientHasNoFiniteLeaves act) := by
  sorry

end OMA.S_mo_54860
