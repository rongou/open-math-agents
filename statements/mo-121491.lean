import Mathlib.Logic.Basic

/-!
# MathOverflow 121491: Newton point and Newton polygon stratifications

We formalize the comparison between the Newton point stratification
`(X_*(T)_Q / Omega)^Gamma` and the classical Newton polygon stratification
`X_*(T_{GL(V)})_Q / S_{dim V}` for PEL Shimura varieties across all classical
PEL types (Type C symplectic, Type A unitary at inert vs. split primes, and
Type D orthogonal):

1. **Type C Symplectic (`GSp_{2g}`, `g >= 1`)**:
   The forgetful map `Phi : (nu, c) |-> (nu, c - nu)` from `GSp_{2g}` Weyl orbits
   (permutations + arbitrary independent sign flips `nu_i <-> c - nu_i`) to
   `2g`-dimensional Newton polygons is **always injective**. Thus the Newton point
   and Newton polygon stratifications coincide.
2. **Type A Unitary (`GU_n`, `n >= 1`) — Inert vs. Split Prime**:
   - **Inert prime**: On Galois-invariant Newton points (`nu ~_{S_n} c - nu`), the
     forgetful map to `2n`-dimensional Newton polygons is **always injective**.
   - **Split prime (`G_{Q_p} = GL_n x G_m`, Weyl group `S_n`)**: Injectivity **fails**.
     We give explicit counterexamples for `n = 2` (`(1, 1; 1)` vs `(1, 0; 1)`) and
     for `n = 3` **with fixed similitude `c = 6` and identical slope-sum/determinant `9`**
     (`(5, 2, 2; 6)` vs `(4, 4, 1; 6)`, i.e., `(5/6, 1/3, 1/3; 1)` vs `(2/3, 2/3, 1/6; 1)`),
     proving they share the exact same 6-dimensional Newton polygon yet lie in distinct
     `S_3`-orbits.
3. **Type D Orthogonal (`GSO_{2g}`, `g >= 1`) — Non-Injectivity & Exact Midpoint Criterion**:
   With Weyl group `Omega(D_g)` consisting of permutations and **even** numbers of sign
   flips `nu_i <-> c - nu_i`:
   - If the midpoint slope `c/2` appears in `nu` (`exists i, nu i + nu i = c`), then any
     `GSO_{2g}`-cocharacter with the same Newton polygon is `Omega(D_g)`-equivalent to `nu`.
   - Conversely, if `c/2` does not appear in `nu` (`forall i, nu i + nu i != c`), then
     flipping a single coordinate produces a distinct `Omega(D_g)`-orbit with the exact
     same Newton polygon. In particular, for every `g >= 1` over `Int`, Type D Newton
     point stratification is strictly finer than Newton polygon stratification.
-/

namespace OMA.S_mo_121491

/-- Totally ordered torsion-free abelian group modeling the rational cocharacter value
group `Q` (instantiated concretely on `Int` after clearing denominators). -/
structure OrdDivGrp (Q : Type) where
  zero : Q
  add : Q → Q → Q
  neg : Q → Q
  le : Q → Q → Prop
  decEq : DecidableEq Q
  decLe : ∀ a b : Q, Decidable (le a b)
  add_assoc : ∀ a b c : Q, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Q, add a b = add b a
  zero_add : ∀ a : Q, add zero a = a
  add_neg : ∀ a : Q, add a (neg a) = zero
  le_refl : ∀ a : Q, le a a
  le_trans : ∀ a b c : Q, le a b → le b c → le a c
  le_antisymm : ∀ a b : Q, le a b → le b a → a = b
  le_total : ∀ a b : Q, le a b ∨ le b a
  add_le_add_left : ∀ a b c : Q, le a b → le (add c a) (add c b)

/-- Subtraction `a - b = a + (-b)` in `OrdDivGrp`. -/
def sub {Q : Type} (oQ : OrdDivGrp Q) (a b : Q) : Q :=
  oQ.add a (oQ.neg b)

/-- Finite sum of `Fin n -> Q` in `OrdDivGrp`. -/
def finSum {Q : Type} (oQ : OrdDivGrp Q) : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => oQ.zero
  | _ + 1, f => oQ.add (finSum oQ (fun i => f i.castSucc)) (f (Fin.last _))

/-- Multiplicity of `q` in a tuple `u : Fin n -> Q`. -/
def finCount {Q : Type} (oQ : OrdDivGrp Q) : {n : Nat} → (Fin n → Q) → Q → Nat
  | 0, _, _ => 0
  | _ + 1, u, q =>
    finCount oQ (fun i => u i.castSucc) q +
      (if @Decidable.decide (u (Fin.last _) = q) (oQ.decEq _ _) then 1 else 0)

/-- `S_n`-orbit / Newton polygon equivalence: two `n`-tuples have the exact same multiset of slopes. -/
def SameMultiset {Q : Type} (oQ : OrdDivGrp Q) {n : Nat} (u v : Fin n → Q) : Prop :=
  ∀ q : Q, finCount oQ u q = finCount oQ v q

/-- Forgetful map `Phi : (nu, c) |-> (nu_1, ..., nu_g, c - nu_1, ..., c - nu_g)` from
a `2g`-dimensional PEL cocharacter `(nu, c)` to its `2g` slopes in `GL_{2g}`. -/
def pairedSlopes {Q : Type} (oQ : OrdDivGrp Q) {g : Nat} (nu : Fin g → Q) (c : Q) :
    Fin (g + g) → Q :=
  fun k =>
    if h : k.1 < g then nu ⟨k.1, h⟩
    else sub oQ c (nu ⟨k.1 - g, by omega⟩)

/-- Apply sign flips `s : Fin g -> Bool` to `nu` relative to similitude `c`:
`s i = true` sends `nu i` to `c - nu i`. -/
def signFlip {Q : Type} (oQ : OrdDivGrp Q) {g : Nat} (s : Fin g → Bool) (c : Q)
    (nu : Fin g → Q) : Fin g → Q :=
  fun i => if s i then sub oQ c (nu i) else nu i

/-- Parity (XOR) of a boolean sign vector `s : Fin g -> Bool` (`false` = even, `true` = odd). -/
def parityBool : {g : Nat} → (Fin g → Bool) → Bool
  | 0, _ => false
  | _ + 1, s => xor (parityBool (fun i => s i.castSucc)) (s (Fin.last _))

/-- Type C (`GSp_{2g}`) Weyl-orbit equivalence: same similitude `c` and related by
arbitrary sign flips and a permutation. -/
def GSpOrbitEquiv {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (nu1 : Fin g → Q) (c1 : Q) (nu2 : Fin g → Q) (c2 : Q) : Prop :=
  c1 = c2 ∧ ∃ s : Fin g → Bool, SameMultiset oQ (signFlip oQ s c1 nu1) nu2

/-- Type A Unitary (`GU_n` at a split prime, `GL_n x G_m`) Weyl-orbit equivalence:
same similitude `c` and same `S_n`-orbit on the first factor `V_1`. -/
def GUOrbitEquiv {Q : Type} (oQ : OrdDivGrp Q) {n : Nat}
    (nu1 : Fin n → Q) (c1 : Q) (nu2 : Fin n → Q) (c2 : Q) : Prop :=
  c1 = c2 ∧ SameMultiset oQ nu1 nu2

/-- Galois invariance at an inert prime for `GU_n`: the Frobenius involution `nu |-> c - nu`
preserves the `S_n`-orbit of `nu`. -/
def IsInertGaloisInvariant {Q : Type} (oQ : OrdDivGrp Q) {n : Nat}
    (nu : Fin n → Q) (c : Q) : Prop :=
  SameMultiset oQ nu (fun i => sub oQ c (nu i))

/-- Type D (`GSO_{2g}`) Weyl-orbit equivalence: same similitude `c` and related by an
**even** number of sign flips and a permutation. -/
def GSOOrbitEquiv {Q : Type} (oQ : OrdDivGrp Q) {g : Nat}
    (nu1 : Fin g → Q) (c1 : Q) (nu2 : Fin g → Q) (c2 : Q) : Prop :=
  c1 = c2 ∧ ∃ s : Fin g → Bool, parityBool s = false ∧ SameMultiset oQ (signFlip oQ s c1 nu1) nu2

/-- Concrete totally ordered torsion-free abelian group on `Int`. -/
def intOrdGrp : OrdDivGrp Int where
  zero := 0
  add a b := a + b
  neg a := -a
  le a b := a ≤ b
  decEq := inferInstance
  decLe := inferInstance
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  le_refl := Int.le_refl
  le_trans _ _ _ := Int.le_trans
  le_antisymm _ _ := Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left a b c h := by omega

/-- Split unitary `n = 2` counterexample: `nu_1 = (1, 1)` vs `nu_2 = (1, 0)` with `c = 1`. -/
def unitarySplit2A : Fin 2 → Int := fun _ => 1
def unitarySplit2B : Fin 2 → Int := fun i => if i.1 = 0 then 1 else 0

/-- Split unitary `n = 3` counterexample with **fixed determinant / slope sum `9`** and `c = 6`
(clearing denominator 6 of `(5/6, 1/3, 1/3; 1)` vs `(2/3, 2/3, 1/6; 1)`):
`nu_1 = (5, 2, 2)` vs `nu_2 = (4, 4, 1)`. -/
def unitarySplit3A : Fin 3 → Int := fun i => if i.1 = 0 then 5 else 2
def unitarySplit3B : Fin 3 → Int := fun i => if i.1 = 2 then 1 else 4

/--
**Main Theorem (MO 121491)**:
1. **Type C Symplectic (`GSp_{2g}`)**: For every `g >= 1`, the Newton point stratification
   and Newton polygon stratification are **equal** (same `2g`-dim Newton polygon iff same
   `GSp_{2g}` Weyl orbit).
2. **Type A Unitary (`GU_n`) — Inert vs. Split Prime**:
   - At an **inert** prime (`IsInertGaloisInvariant`), for every `n >= 1`, the Newton point
     and Newton polygon stratifications are **equal**.
   - At a **split** prime (`GL_n x G_m`), they are **not equal**:
     - For `n = 2`, `(1, 1; 1)` and `(1, 0; 1)` have the same 4-dim Newton polygon but lie
       in distinct `S_2`-orbits.
     - For `n = 3`, `(5, 2, 2; 6)` and `(4, 4, 1; 6)` have the **same** similitude `c = 6`,
       the **same** determinant/slope-sum `9`, and the **same** 6-dim Newton polygon, yet
       lie in distinct `S_3`-orbits.
3. **Type D Orthogonal (`GSO_{2g}`) — Exact Midpoint Criterion & Strict Refinement**:
   - If the midpoint slope `c/2` appears in `nu_1` (`exists i, nu_1 i + nu_1 i = c_1`), then
     having the same `2g`-dim Newton polygon implies `GSOOrbitEquiv`.
   - If `c/2` does not appear in `nu_1` (`forall i, nu_1 i + nu_1 i != c_1`) and `g >= 1`,
     there exists `nu_2` with the exact same `2g`-dim Newton polygon such that
     `¬ GSOOrbitEquiv nu_1 c_1 nu_2 c_1`.
   - Concretely, for every `g >= 1` over `Int`, there exist `nu_+, nu_- : Fin g -> Int`
     with `c = 1` having the same `2g`-dim Newton polygon yet `¬ GSOOrbitEquiv nu_+ 1 nu_- 1`.
-/
theorem main :
    -- Part 1: Type C (GSp_{2g}) injectivity for all g >= 1
    (∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
      ∀ (nu1 nu2 : Fin g → Q) (c1 c2 : Q),
        SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) ↔
          GSpOrbitEquiv oQ nu1 c1 nu2 c2) ∧
    -- Part 2: Type A Unitary (GU_n) — Inert equality vs. Split counterexamples
    ((∀ (Q : Type) (oQ : OrdDivGrp Q) (n : Nat), n ≥ 1 →
        ∀ (nu1 nu2 : Fin n → Q) (c1 c2 : Q),
          IsInertGaloisInvariant oQ nu1 c1 → IsInertGaloisInvariant oQ nu2 c2 →
          (SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) ↔
            GUOrbitEquiv oQ nu1 c1 nu2 c2)) ∧
      (SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit2A 1)
                              (pairedSlopes intOrdGrp unitarySplit2B 1) ∧
        ¬ GUOrbitEquiv intOrdGrp unitarySplit2A 1 unitarySplit2B 1) ∧
      (finSum intOrdGrp unitarySplit3A = finSum intOrdGrp unitarySplit3B ∧
        SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit3A 6)
                               (pairedSlopes intOrdGrp unitarySplit3B 6) ∧
        ¬ GUOrbitEquiv intOrdGrp unitarySplit3A 6 unitarySplit3B 6)) ∧
    -- Part 3: Type D (GSO_{2g}) — Exact midpoint criterion and strict refinement for all g >= 1
    ((∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
        ∀ (nu1 nu2 : Fin g → Q) (c1 c2 : Q),
          (∃ i : Fin g, oQ.add (nu1 i) (nu1 i) = c1) →
          SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) →
          GSOOrbitEquiv oQ nu1 c1 nu2 c2) ∧
      (∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
        ∀ (nu1 : Fin g → Q) (c1 : Q),
          (∀ i : Fin g, oQ.add (nu1 i) (nu1 i) ≠ c1) →
          ∃ nu2 : Fin g → Q,
            SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c1) ∧
            ¬ GSOOrbitEquiv oQ nu1 c1 nu2 c1) ∧
      (∀ (g : Nat), g ≥ 1 →
        ∃ (nu1 nu2 : Fin g → Int),
          SameMultiset intOrdGrp (pairedSlopes intOrdGrp nu1 1) (pairedSlopes intOrdGrp nu2 1) ∧
          ¬ GSOOrbitEquiv intOrdGrp nu1 1 nu2 1)) := by
  sorry

end OMA.S_mo_121491
