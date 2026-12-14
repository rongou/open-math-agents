import Mathlib.Logic.Basic

/-!
# Self-Writhe Linear Dependence and Crossing Angular Momentum (`mo-109284`)

For an oriented link diagram with a distinguished crossing `c₀` of sign `ε₀ ∈ {+1, -1}`,
removing `c₀` decomposes the remaining strands into two oriented arcs `p₁, p₂` incident to
`c₀` plus zero or more disjoint closed components `other cid`.

The self-writhe of an oriented link diagram is the sum of signs of its self-crossings
(crossings whose two strands lie on the same component; link-crossings between distinct
components contribute `0`). Around `c₀`, one forms four related diagrams:
- `D_a`: the original diagram (self-writhe `w_a`),
- `D_b`: flipping `c₀` to `-ε₀` (self-writhe `w_b`), with arithmetic mean `w_× = (w_a + w_b) / 2`,
- `D_or`: the oriented smoothing of `c₀` (self-writhe `w_or`),
- `D_un`: the unoriented smoothing of `c₀`, which merges `p₁, p₂` into one loop while
  reversing the orientation of `p₂` (self-writhe `w_un`).

This file formalizes from first principles:
1. Exact integrality of `w_×` (`w_a + w_b = 2 · w_×`) and the exact 3-term arithmetic
   progression `w₁ - w₂ = w₂ - w₃` in both subcases:
   - self-crossing (`isSelf = true`): `w_× - w_or = w_or - w_un = W₁₂`,
   - link-crossing (`isSelf = false`): `w_or - w_× = w_× - w_un = W₁₂`,
   where `W₁₂ = 2 J` is the inter-arc writhe between `p₁` and `p₂`.
2. Structural properties of the crossing angular momentum `2 J = W₁₂`:
   - invariance under flipping `c₀`,
   - antisymmetry under mirror reflection (negating all crossing signs),
   - invariance under appending crossings on disjoint components,
   - vanishing on Reidemeister I kinks (when no crossing connects `p₁` and `p₂`),
   - Reidemeister II cancellation: `+J, -J` on an unknot bigon and exact signed cancellation
     for link-crossing R2 pairs.
3. Exact verification of the positive trefoil (`J = +1`, i.e., `2 J = 2`) and the negative
   Hopf link (`J = -1/2`, i.e., `2 J = -1`).
-/

namespace OMA.S_mo_109284

/-- Strand labels of an oriented link diagram cut at a distinguished crossing `c₀`:
the two arcs `p1`, `p2` incident to `c₀`, or a disjoint closed component `other cid`. -/
inductive Strand where
  | p1
  | p2
  | other (cid : Nat)

/-- Crossing sign (`pos` = `+1`, `neg` = `-1`). -/
inductive Sign where
  | pos
  | neg

/-- Integer value of a crossing sign. -/
def Sign.val : Sign → Int
  | Sign.pos => 1
  | Sign.neg => -1

/-- Negate a crossing sign (crossing flip or mirror reflection). -/
def Sign.flip : Sign → Sign
  | Sign.pos => Sign.neg
  | Sign.neg => Sign.pos

/-- A crossing in the complement of `c₀`, specified by its two strands and its sign. -/
structure Crossing where
  s1 : Strand
  s2 : Strand
  sign : Sign

/-- An oriented link diagram focused at a distinguished crossing `c₀`:
`isSelf = true` iff the two strands at `c₀` belong to the same link component. -/
structure FocusedLink where
  isSelf : Bool
  sign0 : Sign
  others : List Crossing

/-- Two strands lie on the same component when `p1` and `p2` are fused iff `sameP12 = true`. -/
def sameComp (sameP12 : Bool) : Strand → Strand → Bool
  | Strand.p1, Strand.p1 => true
  | Strand.p2, Strand.p2 => true
  | Strand.p1, Strand.p2 => sameP12
  | Strand.p2, Strand.p1 => sameP12
  | Strand.other a, Strand.other b => a == b
  | _, _ => false

/-- Orientation factor on each strand under the unoriented smoothing (reverses `p2` only). -/
def unorientedFactor : Strand → Int
  | Strand.p2 => -1
  | _ => 1

/-- Sum of self-crossing contributions from `others` under connectivity `sameP12` and
optional orientation reversal of `p2` (`revP2`). -/
def othersSelfWrithe (sameP12 revP2 : Bool) (cs : List Crossing) : Int :=
  (cs.map (fun c =>
    if sameComp sameP12 c.s1 c.s2 then
      if revP2 then unorientedFactor c.s1 * unorientedFactor c.s2 * c.sign.val
      else c.sign.val
    else 0)).sum

/-- Self-writhe `w_a` of the original diagram `D`. -/
def selfWrithe (D : FocusedLink) : Int :=
  (if D.isSelf then D.sign0.val else 0) + othersSelfWrithe D.isSelf false D.others

/-- Flip the distinguished crossing `c₀` (`sign0 ↦ sign0.flip`). -/
def FocusedLink.flipCenter (D : FocusedLink) : FocusedLink :=
  { D with sign0 := D.sign0.flip }

/-- Mirror reflection of the entire diagram (negates every crossing sign). -/
def FocusedLink.mirror (D : FocusedLink) : FocusedLink :=
  { isSelf := D.isSelf
    sign0 := D.sign0.flip
    others := D.others.map (fun c => { c with sign := c.sign.flip }) }

/-- Arithmetic mean `w_×` of `w_a` and `w_b` (always an integer, equal to the self-writhe of
all crossings other than `c₀`). -/
def meanWrithe (D : FocusedLink) : Int :=
  othersSelfWrithe D.isSelf false D.others

/-- Self-writhe `w_or` of the oriented smoothing of `c₀` (toggles whether `p1, p2` share a
component, preserves all orientations, removes `c₀`). -/
def orientedSmoothWrithe (D : FocusedLink) : Int :=
  othersSelfWrithe (!D.isSelf) false D.others

/-- Self-writhe `w_un` of the unoriented smoothing of `c₀` (always fuses `p1, p2` into one
component, reverses `p2`, removes `c₀`). -/
def unorientedSmoothWrithe (D : FocusedLink) : Int :=
  othersSelfWrithe true true D.others

/-- Twice the crossing angular momentum `2 J = W₁₂`: the sum of signs of all crossings in
`others` having one strand on `p1` and one strand on `p2`. -/
def interArcWrithe (cs : List Crossing) : Int :=
  (cs.map (fun c =>
    match c.s1, c.s2 with
    | Strand.p1, Strand.p2 => c.sign.val
    | Strand.p2, Strand.p1 => c.sign.val
    | _, _ => 0)).sum

/-- Predicate asserting that a crossing lies strictly on disjoint components (neither strand
is `p1` or `p2`). -/
def isDisjointCrossing (c : Crossing) : Bool :=
  match c.s1, c.s2 with
  | Strand.other _, Strand.other _ => true
  | _, _ => false

/-- Positive trefoil focused at one of its 3 positive self-crossings. -/
def posTrefoil : FocusedLink :=
  { isSelf := true
    sign0 := Sign.pos
    others := [⟨Strand.p1, Strand.p2, Sign.pos⟩, ⟨Strand.p2, Strand.p1, Sign.pos⟩] }

/-- Negative Hopf link focused at one of its 2 negative link-crossings. -/
def negHopfLink : FocusedLink :=
  { isSelf := false
    sign0 := Sign.neg
    others := [⟨Strand.p1, Strand.p2, Sign.neg⟩] }

/-- Main theorem for `mo-109284`:
1. Exact mean `w_a + w_b = 2 · w_×` and the exact linear dependence `w₁ - w₂ = w₂ - w₃`
   in both the self-crossing (`w_× - w_or = w_or - w_un = W₁₂`) and link-crossing
   (`w_or - w_× = w_× - w_un = W₁₂`) subcases.
2. Structural properties of `W₁₂ = 2 J`: center-flip invariance, mirror-image antisymmetry,
   disjoint-component invariance, Reidemeister I vanishing, and Reidemeister II pairing
   (`+J, -J` on an unknot bigon and exact signed cancellation on link-crossing R2 pairs).
3. Exact verification of the positive trefoil (`w_a = 3, w_b = 1, w_× = 2, w_or = 0, w_un = -2,
   2 J = 2`) and the negative Hopf link (`w_a = 0, w_b = 0, w_× = 0, w_or = -1, w_un = 1,
   2 J = -1`). -/
theorem main :
    (∀ D : FocusedLink,
      selfWrithe D + selfWrithe D.flipCenter = 2 * meanWrithe D ∧
      (D.isSelf = true →
        meanWrithe D - orientedSmoothWrithe D = interArcWrithe D.others ∧
        orientedSmoothWrithe D - unorientedSmoothWrithe D = interArcWrithe D.others) ∧
      (D.isSelf = false →
        orientedSmoothWrithe D - meanWrithe D = interArcWrithe D.others ∧
        meanWrithe D - unorientedSmoothWrithe D = interArcWrithe D.others)) ∧
    (∀ D : FocusedLink,
      interArcWrithe D.flipCenter.others = interArcWrithe D.others ∧
      selfWrithe D.mirror = -selfWrithe D ∧
      meanWrithe D.mirror = -meanWrithe D ∧
      orientedSmoothWrithe D.mirror = -orientedSmoothWrithe D ∧
      unorientedSmoothWrithe D.mirror = -unorientedSmoothWrithe D ∧
      interArcWrithe D.mirror.others = -interArcWrithe D.others) ∧
    (∀ (cs extra : List Crossing),
      (∀ c, c ∈ extra → isDisjointCrossing c = true) →
      interArcWrithe (cs ++ extra) = interArcWrithe cs) ∧
    (∀ (D : FocusedLink),
      (∀ c, c ∈ D.others → ¬((c.s1 = Strand.p1 ∧ c.s2 = Strand.p2) ∨
                              (c.s1 = Strand.p2 ∧ c.s2 = Strand.p1))) →
      interArcWrithe D.others = 0 ∧
      meanWrithe D = orientedSmoothWrithe D ∧
      orientedSmoothWrithe D = unorientedSmoothWrithe D) ∧
    (∀ (s : Sign) (ext : List Crossing),
      let c1 : FocusedLink := ⟨true, s, [⟨Strand.p1, Strand.p2, s.flip⟩]⟩
      let c2 : FocusedLink := ⟨true, s.flip, [⟨Strand.p1, Strand.p2, s⟩]⟩
      let l1 : FocusedLink := ⟨false, s, ⟨Strand.p1, Strand.p2, s.flip⟩ :: ext⟩
      let l2 : FocusedLink := ⟨false, s.flip, ⟨Strand.p1, Strand.p2, s⟩ :: ext⟩
      interArcWrithe c1.others + interArcWrithe c2.others = 0 ∧
      l1.sign0.val * (interArcWrithe l1.others + l1.sign0.val) +
      l2.sign0.val * (interArcWrithe l2.others + l2.sign0.val) = 0) ∧
    (selfWrithe posTrefoil = 3 ∧
      selfWrithe posTrefoil.flipCenter = 1 ∧
      meanWrithe posTrefoil = 2 ∧
      orientedSmoothWrithe posTrefoil = 0 ∧
      unorientedSmoothWrithe posTrefoil = -2 ∧
      interArcWrithe posTrefoil.others = 2 ∧
      selfWrithe negHopfLink = 0 ∧
      selfWrithe negHopfLink.flipCenter = 0 ∧
      meanWrithe negHopfLink = 0 ∧
      orientedSmoothWrithe negHopfLink = -1 ∧
      unorientedSmoothWrithe negHopfLink = 1 ∧
      interArcWrithe negHopfLink.others = -1) := by
  sorry

end OMA.S_mo_109284
