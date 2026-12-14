import Mathlib.Tactic.AdaptationNote

namespace OMA.S_mo_445087

/-- Addition in `ℤ/2ℤ` represented on `Bool` (`false = 0`, `true = 1`). -/
def addMod2 (a b : Bool) : Bool :=
  xor a b

/-- Mod-2 parity of a natural number (`m mod 2` in `ℤ/2ℤ`). -/
def parityBool (m : Nat) : Bool :=
  m % 2 == 1

/-- Johnson's canonical lift `∑_{i=1}^m α̃_i + m·z ∈ H₁(UM; ℤ/2ℤ)` of a disjoint family of
`m` simple closed curves with individual unit-tangent lifts `lifts : List H` and fiber class
`z : H`. -/
def johnsonLift {H : Type} (addH : H → H → H) (zeroH z : H) (lifts : List H) : H :=
  addH (lifts.foldl addH zeroH) (if parityBool lifts.length then z else zeroH)

/-- One elementary Johnson move between disjoint multicurves (represented by their lists of
component lifts in `H₁(UM; ℤ/2ℤ)`):
1. isotopy/homology preserving component count and lift sum;
2. birth or death of a small circle (whose unit-tangent lift is the fiber class `z`);
3. oppositely-oriented band change merging two components `u, v` into `t` (or splitting `t` into
   `u, v`), where the two `180°` turns along the band satisfy `t + (u + v) = z` (i.e. `t = u + v + z`). -/
def johnsonMove {H : Type} (addH : H → H → H) (zeroH z : H) (L₁ L₂ : List H) : Prop :=
  (L₁.length = L₂.length ∧ L₁.foldl addH zeroH = L₂.foldl addH zeroH) ∨
  (∃ rest : List H, (L₁ = rest ∧ L₂ = z :: rest) ∨ (L₁ = z :: rest ∧ L₂ = rest)) ∨
  (∃ u v t : H, ∃ rest : List H,
    addH t (addH u v) = z ∧
    ((L₁ = u :: v :: rest ∧ L₂ = t :: rest) ∨ (L₁ = t :: rest ∧ L₂ = u :: v :: rest)))

/-- A finite sequence of elementary Johnson moves connecting consecutive multicurve lift lists. -/
def isMoveChain {H : Type} (addH : H → H → H) (zeroH z : H) : List (List H) → Prop
  | [] => True
  | [_] => True
  | L₁ :: L₂ :: rest => johnsonMove addH zeroH z L₁ L₂ ∧ isMoveChain addH zeroH z (L₂ :: rest)

/-- Johnson's quadratic form `q_ξ([α]) = ξ(∑ α̃_i + m·z)` evaluated on a multicurve lift list for
a spin structure `ξ : H₁(UM; ℤ/2ℤ) → ℤ/2ℤ` (a linear functional with `ξ(z) = 1`). -/
def spinQuad {H : Type} (addH : H → H → H) (zeroH z : H) (ξ : H → Bool) (lifts : List H) : Bool :=
  ξ (johnsonLift addH zeroH z lifts)

/-- Mod-2 fiber winding class `(quarterTurns / 4) mod 2` of a planar curve measured in
quarter-turns (`π/2` units, so one full rotation `2π` equals `4` quarter-turns). -/
def windingMod2 (quarterTurns : Int) : Bool :=
  (quarterTurns / 4) % 2 != 0

/--
Lifting homology classes to the unit tangent bundle `UM`, à la Johnson (MO 445087):

1. **Pair-of-pants / band-change lift (`u + v ~ t`) and elementary move invariance**: In an
   `𝔽₂`-vector space `(H, addH, zeroH)` modeling `H₁(UM; ℤ/2ℤ)` with fiber class `z`, if an
   oppositely-oriented band change merges `u, v` into `t` with `t = u + v + z`, then
   `johnsonLift [u, v] = johnsonLift [t]`; more generally, every elementary `johnsonMove`
   preserves `johnsonLift`.
2. **Full Johnson lift theorem**: Any finite chain of elementary Johnson moves from `L₁` to `L₂`
   preserves `∑ α̃_i + m·z ∈ H₁(UM; ℤ/2ℤ)`.
3. **Explicit turning-number verification of the basic band change (`u + v ~ t`)**: Two simple
   closed circles (`+4` quarter-turns each) merged by an oppositely-oriented band (`-4`
   quarter-turns from two `180°` turns) yield total turning `4 + 4 + (-4) = 4`, verifying
   `t̃ = ũ + ṽ + z` and `ũ + ṽ + 2z = t̃ + z` mod 2.
4. **Johnson's quadratic enhancement & spin-structure torsor**: For any spin structure `ξ` with
   `ξ(z) = true`, `johnsonLift` is additive on disjoint unions (`L₁ ++ L₂`), smoothing `k`
   transverse crossings obeys `q_ξ(L₃) = q_ξ(L₁) + q_ξ(L₂) + (k mod 2)`, and any two spin
   structures `ξ₁, ξ₂` differ by a linear functional vanishing on the fiber `z`.
-/
theorem main :
    (∀ (H : Type) (addH : H → H → H) (zeroH z : H),
      (∀ x y z', addH (addH x y) z' = addH x (addH y z')) →
      (∀ x y, addH x y = addH y x) →
      (∀ x, addH x zeroH = x) →
      (∀ x, addH x x = zeroH) →
      (∀ u v t : H, t = addH (addH u v) z →
        johnsonLift addH zeroH z [u, v] = johnsonLift addH zeroH z [t]) ∧
      (∀ L₁ L₂ : List H, johnsonMove addH zeroH z L₁ L₂ →
        johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂) ∧
      (∀ (chain : List (List H)) (L₁ L₂ : List H),
        chain.head? = some L₁ → chain.getLast? = some L₂ →
        isMoveChain addH zeroH z chain →
        johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂) ∧
      (∀ L₁ L₂ : List H,
        johnsonLift addH zeroH z (L₁ ++ L₂) =
          addH (johnsonLift addH zeroH z L₁) (johnsonLift addH zeroH z L₂)) ∧
      (∀ ξ : H → Bool,
        (∀ x y, ξ (addH x y) = addMod2 (ξ x) (ξ y)) →
        ξ zeroH = false → ξ z = true →
        (∀ L₁ L₂ : List H,
          spinQuad addH zeroH z ξ (L₁ ++ L₂) =
            addMod2 (spinQuad addH zeroH z ξ L₁) (spinQuad addH zeroH z ξ L₂)) ∧
        (∀ (L₁ L₂ L₃ : List H) (k : Nat),
          johnsonLift addH zeroH z L₃ =
            addH (addH (johnsonLift addH zeroH z L₁) (johnsonLift addH zeroH z L₂))
              (if parityBool k then z else zeroH) →
          spinQuad addH zeroH z ξ L₃ =
            addMod2 (addMod2 (spinQuad addH zeroH z ξ L₁) (spinQuad addH zeroH z ξ L₂))
              (parityBool k))) ∧
      (∀ ξ₁ ξ₂ : H → Bool,
        (∀ x y, ξ₁ (addH x y) = addMod2 (ξ₁ x) (ξ₁ y)) →
        (∀ x y, ξ₂ (addH x y) = addMod2 (ξ₂ x) (ξ₂ y)) →
        ξ₁ z = true → ξ₂ z = true →
        addMod2 (ξ₁ z) (ξ₂ z) = false ∧
        (∀ L : List H,
          addMod2 (spinQuad addH zeroH z ξ₁ L) (spinQuad addH zeroH z ξ₂ L) =
            addMod2 (ξ₁ (johnsonLift addH zeroH z L)) (ξ₂ (johnsonLift addH zeroH z L))))) ∧
    (windingMod2 4 = true ∧
      windingMod2 (-4) = true ∧
      windingMod2 (4 + 4 + (-4)) = addMod2 (addMod2 (windingMod2 4) (windingMod2 4)) true ∧
      addMod2 (windingMod2 4) (windingMod2 4) = addMod2 (windingMod2 (4 + 4 + (-4))) true) := by
  sorry

end OMA.S_mo_445087
