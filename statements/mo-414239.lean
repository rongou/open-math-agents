import Mathlib.Tactic.Ring

/-!
# Euler Characteristic and Monodromy of Isotrivial Elliptic Surfaces (mo-414239)

We resolve the apparent contradiction in gluing an isotrivial elliptic surface over `A^1`
with a single Kodaira singular fiber `F_0 ∈ {I_0^*, II, II^*, III, III^*, IV, IV^*}`
(whose topological Euler characteristic `e(F_0) ∈ {2, 3, 4, 6, 8, 9, 10}` is not a
multiple of `12`) to a trivial smooth elliptic fibration over `A^1` along `A^1 \ {0}`:

1. **Monodromy obstruction (`Part1`)**:
   Every isotrivial Kodaira singular fiber `F_0` has a finite-order local monodromy matrix
   `M(F_0) ∈ SL_2(Z)` of order `m ∈ {2, 3, 4, 6}` and trace `tr(M(F_0)) ∈ {-2, -1, 0, 1} ≠ 2`.
   Since trace is invariant under `SL_2(Z)`-conjugation and a trivial smooth elliptic
   fibration over `A^1` has monodromy `I_2` (trace `2`), `M(F_0)` is never conjugate to `I_2`
   in `SL_2(Z)`. Thus the two fibrations cannot be glued over `A^1 \ {0}`.

2. **Forced dual singular fiber at infinity (`Part2`)**:
   Compactifying over `P^1` forces the monodromy around `∞` to be `M(F_0)^{-1}`, which is
   realized uniquely among isotrivial Kodaira fibers by the dual fiber `F_0^∨`
   (`I_0^* ↔ I_0^*`, `II ↔ II^*`, `III ↔ III^*`, `IV ↔ IV^*`), giving
   `e(X) = e(F_0) + e(F_0^∨) = 12`.

3. **`SL_2(Z)` abelianization and global mod-12 divisibility (`Part3`)**:
   In the presentation `SL_2(Z) = ⟨S, T | S^4 = 1, S^2 = (S T)^3⟩`, the abelianization
   character `Φ : SL_2(Z) → Z / 12Z` (`S ↦ 9`, `T ↦ 1`) satisfies
   `e(F) ≡ Φ(M(F)) (mod 12)` for every Kodaira fiber `F` (both additive and multiplicative).
   Consequently, any finite list of Kodaira fibers whose monodromy product reduces to `I_2`
   in `SL_2(Z)` satisfies `12 ∣ ∑ e(F_i)`.

4. **Minimal Weierstrass models over `P^1` and Noether's formula (`Part4`)**:
   For the `j = 0` (`y^2 = x^3 + t^a`, `1 ≤ a ≤ 5`) and `j = 1728` (`y^2 = x^3 + t^b x`,
   `1 ≤ b ≤ 3`) isotrivial Weierstrass fibrations over `P^1`, the discriminant degree `12`
   splits as `v_0(Δ) + v_∞(Δ) = 12` matching `(F_0, F_0^∨)`, and no single isotrivial fiber
   has Euler characteristic divisible by `12`.
-/

namespace OMA.S_mo_414239

/-! ## `SL_2(Z)` Matrix Infrastructure -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def matId : Mat2 := ⟨1, 0, 0, 1⟩

def matMul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def matDet (M : Mat2) : Int :=
  M.a * M.d - M.b * M.c

def matTrace (M : Mat2) : Int :=
  M.a + M.d

def IsSL2 (M : Mat2) : Prop :=
  matDet M = 1

def ConjugateInSL2 (M₁ M₂ : Mat2) : Prop :=
  ∃ P : Mat2, IsSL2 P ∧ matMul P M₁ = matMul M₂ P

def matPow (M : Mat2) : Nat → Mat2
  | 0 => matId
  | n + 1 => matMul (matPow M n) M

def matS : Mat2 := ⟨0, -1, 1, 0⟩
def matSInv : Mat2 := ⟨0, 1, -1, 0⟩
def matT : Mat2 := ⟨1, 1, 0, 1⟩
def matTInv : Mat2 := ⟨1, -1, 0, 1⟩

/-! ## Kodaira Singular Fibers and Local Monodromy -/

inductive IsotrivialFiber where
  | I0Star
  | II
  | IIStar
  | III
  | IIIStar
  | IV
  | IVStar
  deriving DecidableEq

inductive KodairaFiber where
  | iso (f : IsotrivialFiber)
  | In (n : Nat)
  | InStar (n : Nat)
  deriving DecidableEq

def kodairaEuler : KodairaFiber → Nat
  | .iso .I0Star => 6
  | .iso .II => 2
  | .iso .IIStar => 10
  | .iso .III => 3
  | .iso .IIIStar => 9
  | .iso .IV => 4
  | .iso .IVStar => 8
  | .In n => n
  | .InStar n => n + 6

def kodairaMonodromy : KodairaFiber → Mat2
  | .iso .I0Star => ⟨-1, 0, 0, -1⟩
  | .iso .II => ⟨1, 1, -1, 0⟩
  | .iso .IIStar => ⟨0, -1, 1, 1⟩
  | .iso .III => ⟨0, 1, -1, 0⟩
  | .iso .IIIStar => ⟨0, -1, 1, 0⟩
  | .iso .IV => ⟨0, 1, -1, -1⟩
  | .iso .IVStar => ⟨-1, -1, 1, 0⟩
  | .In n => ⟨1, (n : Int), 0, 1⟩
  | .InStar n => ⟨-1, -(n : Int), 0, -1⟩

def isoDual : IsotrivialFiber → IsotrivialFiber
  | .I0Star => .I0Star
  | .II => .IIStar
  | .IIStar => .II
  | .III => .IIIStar
  | .IIIStar => .III
  | .IV => .IVStar
  | .IVStar => .IV

def isoOrder : IsotrivialFiber → Nat
  | .I0Star => 2
  | .II => 6
  | .IIStar => 6
  | .III => 4
  | .IIIStar => 4
  | .IV => 3
  | .IVStar => 3

/-! ## Part 1: Monodromy Obstruction to Gluing with a Trivial Fibration -/

def Part1 : Prop :=
  (∀ F : KodairaFiber, IsSL2 (kodairaMonodromy F)) ∧
  (∀ P M₁ M₂ : Mat2, IsSL2 P → matMul P M₁ = matMul M₂ P → matTrace M₁ = matTrace M₂) ∧
  (∀ f : IsotrivialFiber,
    let M := kodairaMonodromy (.iso f)
    matPow M (isoOrder f) = matId ∧
    (∀ k : Nat, 0 < k → k < isoOrder f → matPow M k ≠ matId) ∧
    matTrace M ≠ 2 ∧
    ¬ ConjugateInSL2 M matId)

/-! ## Part 2: Forced Dual Singular Fiber at Infinity and Euler Characteristic 12 -/

def Part2 : Prop :=
  ∀ f : IsotrivialFiber,
    matMul (kodairaMonodromy (.iso f)) (kodairaMonodromy (.iso (isoDual f))) = matId ∧
    kodairaEuler (.iso f) + kodairaEuler (.iso (isoDual f)) = 12 ∧
    (∀ g : IsotrivialFiber,
      matMul (kodairaMonodromy (.iso f)) (kodairaMonodromy (.iso g)) = matId →
      g = isoDual f)

/-! ## Part 3: `SL_2(Z)` Presentation, Abelianization Character, and Mod-12 Divisibility -/

inductive SL2Gen where
  | S
  | SInv
  | T
  | TInv
  deriving DecidableEq

abbrev SL2Word := List SL2Gen

def evalGen : SL2Gen → Mat2
  | .S => matS
  | .SInv => matSInv
  | .T => matT
  | .TInv => matTInv

def evalWord : SL2Word → Mat2
  | [] => matId
  | g :: gs => matMul (evalGen g) (evalWord gs)

def abelGen : SL2Gen → Int
  | .S => 9
  | .SInv => 3
  | .T => 1
  | .TInv => 11

def abelWord : SL2Word → Int
  | [] => 0
  | g :: gs => abelGen g + abelWord gs

def invGen : SL2Gen → SL2Gen
  | .S => .SInv
  | .SInv => .S
  | .T => .TInv
  | .TInv => .T

def invWord : SL2Word → SL2Word
  | [] => []
  | g :: gs => invWord gs ++ [invGen g]

inductive SL2Rel : SL2Word → SL2Word → Prop where
  | refl (w : SL2Word) : SL2Rel w w
  | symm {w₁ w₂ : SL2Word} : SL2Rel w₁ w₂ → SL2Rel w₂ w₁
  | trans {w₁ w₂ w₃ : SL2Word} : SL2Rel w₁ w₂ → SL2Rel w₂ w₃ → SL2Rel w₁ w₃
  | append {u₁ u₂ v₁ v₂ : SL2Word} : SL2Rel u₁ u₂ → SL2Rel v₁ v₂ → SL2Rel (u₁ ++ v₁) (u₂ ++ v₂)
  | cancel_S : SL2Rel [.S, .SInv] []
  | cancel_SInv : SL2Rel [.SInv, .S] []
  | cancel_T : SL2Rel [.T, .TInv] []
  | cancel_TInv : SL2Rel [.TInv, .T] []
  | rel_S4 : SL2Rel [.S, .S, .S, .S] []
  | rel_S2_ST3 : SL2Rel [.S, .S] [.S, .T, .S, .T, .S, .T]

def kodairaWord : KodairaFiber → SL2Word
  | .iso .I0Star => [.S, .S]
  | .iso .II => [.TInv, .SInv]
  | .iso .IIStar => [.S, .T]
  | .iso .III => [.SInv]
  | .iso .IIIStar => [.S]
  | .iso .IV => [.TInv, .SInv, .TInv, .SInv]
  | .iso .IVStar => [.S, .T, .S, .T]
  | .In n => List.replicate n .T
  | .InStar n => [.S, .S] ++ List.replicate n .T

def listNatSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listNatSum xs

def Part3 : Prop :=
  (∀ w₁ w₂ : SL2Word, SL2Rel w₁ w₂ → evalWord w₁ = evalWord w₂) ∧
  (∀ w₁ w₂ : SL2Word, SL2Rel w₁ w₂ → (abelWord w₁) % 12 = (abelWord w₂) % 12) ∧
  (∀ u w : SL2Word, (abelWord (u ++ w ++ invWord u)) % 12 = (abelWord w) % 12) ∧
  (∀ F : KodairaFiber,
    evalWord (kodairaWord F) = kodairaMonodromy F ∧
    (kodairaEuler F : Int) % 12 = (abelWord (kodairaWord F)) % 12) ∧
  (∀ fs : List KodairaFiber,
    SL2Rel (fs.flatMap kodairaWord) [] →
    12 ∣ listNatSum (fs.map kodairaEuler))

/-! ## Part 4: Minimal Weierstrass Models over `P^1` and Noether's Formula -/

def j0Fiber : Fin 5 → IsotrivialFiber
  | ⟨0, _⟩ => .II
  | ⟨1, _⟩ => .IV
  | ⟨2, _⟩ => .I0Star
  | ⟨3, _⟩ => .IVStar
  | ⟨4, _⟩ => .IIStar

def j1728Fiber : Fin 3 → IsotrivialFiber
  | ⟨0, _⟩ => .III
  | ⟨1, _⟩ => .I0Star
  | ⟨2, _⟩ => .IIIStar

def Part4 : Prop :=
  (∀ i : Fin 5,
    let a := i.1 + 1
    let v0 := 2 * a
    let vInf := 12 - 2 * a
    v0 = kodairaEuler (.iso (j0Fiber i)) ∧
    vInf = kodairaEuler (.iso (isoDual (j0Fiber i))) ∧
    v0 + vInf = 12) ∧
  (∀ i : Fin 3,
    let b := i.1 + 1
    let v0 := 3 * b
    let vInf := 12 - 3 * b
    v0 = kodairaEuler (.iso (j1728Fiber i)) ∧
    vInf = kodairaEuler (.iso (isoDual (j1728Fiber i))) ∧
    v0 + vInf = 12) ∧
  (∀ f : IsotrivialFiber, ¬ (12 ∣ kodairaEuler (.iso f)))

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_414239
