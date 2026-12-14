import Mathlib.Data.Int.Basic

/-!
# MathOverflow 216382: Self-intersection of the exceptional divisor of a 3-fold blown up along a curve

Let `X` be a smooth complete 3-fold, `C ⊂ X` a smooth curve with rank-2 normal bundle `N = N_{C/X}`,
`σ : X̃ → X` the blow-up of `X` along `C`, `j : E = ℙ(N) ↪ X̃` the exceptional divisor,
`p : E → C` the `ℙ¹`-bundle projection with fiber `f`, and `ξ = c₁(O_E(1)) ∈ A¹(E)`.

Using Fulton's Intersection Theory (Theorem 6.7, Excess Intersection / Blow-up Formula):
1. From the tautological exact sequence `0 → O_E(-1) → p*N → Q → 0`, the excess normal line bundle
   `Q` has `c₁(Q) = ξ + (deg N) · f ∈ A₁(E)`, and in `A*(E)` the projective bundle relation gives
   `ξ² + (deg N) · (ξ · f) = 0`, hence `∫_E ξ² = -deg N`.
2. By Fulton Theorem 6.7(a), the l.c.i. pullback `σ*C ∈ A₁(X̃)` is the pushforward of the excess
   1-cycle `c₁(Q) ∩ [E]`: `σ*C = j*(ξ + (deg N) · f) = j*(ξ) + (deg N) · j*(f)`.
3. Combining with the self-intersection formula `E² = j*(c₁(N_{E/X̃})) = j*(-ξ) = -j*(ξ)` gives
   Iskovskikh–Prokhorov's formula:
   `E² = -σ*C + (deg N) · j*(f)`,
   together with `E³ = -deg N`, `E · σ*D = (D · C) · j*(f)` (which vanishes in `A₁(X̃)` iff
   `D · C = 0`, while `σ*(E · σ*D) = 0` and `E · σ*D₁ · σ*D₂ = 0` always), and
   `E² · σ*D = -(D · C)`.
4. For the concrete blow-up `σ : Bl_L ℙ³ → ℙ³` along a line `L ⊂ ℙ³` (`deg N_{L/ℙ³} = 2`),
   we construct the Chow ring `A*(Bl_L ℙ³)` explicitly and verify all identities above, including
   `E² = -H² + 2f`, `E³ = -2[pt]`, `E · H² = 0`, `E² · H = -[pt]`, and `E · H = f ≠ 0`.
-/

namespace OMA.S_mo_216382

/-- An explicit abelian group structure (for Chow groups `A_k`). -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Int → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  smul_zero : ∀ a, smul 0 a = zero
  smul_one : ∀ a, smul 1 a = a
  smul_neg : ∀ n a, smul (-n) a = neg (smul n a)
  smul_add : ∀ n a b, smul n (add a b) = add (smul n a) (smul n b)

/--
Fulton's intersection-theoretic blow-up data for `σ : X̃ → X` along a smooth curve `C ⊂ X`
in a smooth complete 3-fold `X`.
-/
structure Blowup3FoldData where
  /-- 1-cycle Chow group `A₁(E)` of the ruled surface `E = ℙ(N_{C/X})`. -/
  A1E : AbGrp
  /-- 1-cycle Chow group `A₁(X̃)` of the blow-up `X̃`. -/
  A1Xtilde : AbGrp
  /-- Degree `d_N = deg(N_{C/X}) ∈ ℤ`. -/
  degN : Int
  /-- Tautological class `ξ = c₁(O_E(1)) ∈ A₁(E)`. -/
  xi : A1E.Carrier
  /-- Fiber class `f ∈ A₁(E)`. -/
  fE : A1E.Carrier
  /-- Excess normal class `c₁(Q) ∈ A₁(E)` from `0 → O_E(-1) → p*N → Q → 0`. -/
  c1Q : A1E.Carrier
  /-- `c₁(Q) = c₁(p*N) - c₁(O_E(-1)) = (deg N) · f + ξ`. -/
  c1Q_eq : c1Q = A1E.add xi (A1E.smul degN fE)
  /-- Gysin pushforward `j_* : A₁(E) → A₁(X̃)`. -/
  jPush : A1E.Carrier → A1Xtilde.Carrier
  jPush_add : ∀ a b, jPush (A1E.add a b) = A1Xtilde.add (jPush a) (jPush b)
  jPush_neg : ∀ a, jPush (A1E.neg a) = A1Xtilde.neg (jPush a)
  jPush_smul : ∀ n a, jPush (A1E.smul n a) = A1Xtilde.smul n (jPush a)
  /-- Self-intersection `E² = j_*(c₁(N_{E/X̃})) = j_*(-ξ) ∈ A₁(X̃)`. -/
  E2 : A1Xtilde.Carrier
  E2_eq : E2 = jPush (A1E.neg xi)
  /-- Fulton Theorem 6.7(a): l.c.i. pullback `σ*C = j_*(c₁(Q) ∩ [E]) ∈ A₁(X̃)`. -/
  sigmaStarC : A1Xtilde.Carrier
  sigmaStarC_eq : sigmaStarC = jPush c1Q
  /-- Intersection pairing `E · α ∈ ℤ` for `α ∈ A₁(X̃)`. -/
  intE : A1Xtilde.Carrier → Int
  intE_add : ∀ a b, intE (A1Xtilde.add a b) = intE a + intE b
  intE_neg : ∀ a, intE (A1Xtilde.neg a) = -intE a
  intE_smul : ∀ n a, intE (A1Xtilde.smul n a) = n * intE a
  /-- Intersection on `E`: `j_*(ξ) · E = -∫_E ξ² = deg N` and `j_*(f) · E = -∫_E (ξ · f) = -1`. -/
  intE_jPush_xi : intE (jPush xi) = degN
  intE_jPush_fE : intE (jPush fE) = -1
  /-- Intersection pairing `σ*D · α ∈ ℤ` for a divisor `D` with intersection number `D · C = dC`. -/
  intPullDiv : Int → A1Xtilde.Carrier → Int
  intPullDiv_add : ∀ dC a b, intPullDiv dC (A1Xtilde.add a b) =
    intPullDiv dC a + intPullDiv dC b
  intPullDiv_neg : ∀ dC a, intPullDiv dC (A1Xtilde.neg a) = -intPullDiv dC a
  intPullDiv_smul : ∀ dC n a, intPullDiv dC (A1Xtilde.smul n a) = n * intPullDiv dC a
  /-- Projection formula: `σ*D · σ*C = D · C` and `σ*D · j_*(f) = 0`. -/
  intPullDiv_sigmaStarC : ∀ dC, intPullDiv dC sigmaStarC = dC
  intPullDiv_f : ∀ dC, intPullDiv dC (jPush fE) = 0

/--
Concrete graded Chow ring `A*(Bl_L ℙ³)` of the blow-up of `ℙ³` along a line `L ⊂ ℙ³`
in the basis `(1, H, E, H², f, [pt])`.
-/
structure ChowBlLineP3 where
  c0 : Int
  cH : Int
  cE : Int
  cH2 : Int
  cf : Int
  cpt : Int

/-- Addition in `A*(Bl_L ℙ³)`. -/
def blAdd (x y : ChowBlLineP3) : ChowBlLineP3 :=
  ⟨x.c0 + y.c0, x.cH + y.cH, x.cE + y.cE, x.cH2 + y.cH2, x.cf + y.cf, x.cpt + y.cpt⟩

/-- Negation in `A*(Bl_L ℙ³)`. -/
def blNeg (x : ChowBlLineP3) : ChowBlLineP3 :=
  ⟨-x.c0, -x.cH, -x.cE, -x.cH2, -x.cf, -x.cpt⟩

/--
Multiplication in `A*(Bl_L ℙ³)` determined by:
- `H · H = H²`, `H · E = f`, `E · E = -H² + 2f`,
- `H · H² = [pt]`, `H · f = 0`, `E · H² = 0`, `E · f = -[pt]`.
-/
def blMul (x y : ChowBlLineP3) : ChowBlLineP3 where
  c0 := x.c0 * y.c0
  cH := x.c0 * y.cH + x.cH * y.c0
  cE := x.c0 * y.cE + x.cE * y.c0
  cH2 := x.c0 * y.cH2 + x.cH * y.cH - x.cE * y.cE + x.cH2 * y.c0
  cf := x.c0 * y.cf + x.cH * y.cE + x.cE * y.cH + 2 * (x.cE * y.cE) + x.cf * y.c0
  cpt := x.c0 * y.cpt + x.cH * y.cH2 - x.cE * y.cf + x.cH2 * y.cH - x.cf * y.cE + x.cpt * y.c0

/-- Zero element of `A*(Bl_L ℙ³)`. -/
def blZero : ChowBlLineP3 := ⟨0, 0, 0, 0, 0, 0⟩

/-- Unit `1 ∈ A⁰(Bl_L ℙ³)`. -/
def blOne : ChowBlLineP3 := ⟨1, 0, 0, 0, 0, 0⟩

/-- Hyperplane pullback `H = σ* H_{ℙ³} ∈ A¹(Bl_L ℙ³)`. -/
def blH : ChowBlLineP3 := ⟨0, 1, 0, 0, 0, 0⟩

/-- Exceptional divisor `E ∈ A¹(Bl_L ℙ³)`. -/
def blE : ChowBlLineP3 := ⟨0, 0, 1, 0, 0, 0⟩

/-- Pulled-back line class `H² = σ* L ∈ A²(Bl_L ℙ³)`. -/
def blH2 : ChowBlLineP3 := ⟨0, 0, 0, 1, 0, 0⟩

/-- Fiber class `f = j_*(f_E) ∈ A²(Bl_L ℙ³)`. -/
def blF : ChowBlLineP3 := ⟨0, 0, 0, 0, 1, 0⟩

/-- Point class `[pt] ∈ A³(Bl_L ℙ³)`. -/
def blPt : ChowBlLineP3 := ⟨0, 0, 0, 0, 0, 1⟩

/--
Main theorem for MathOverflow 216382:
1. For any smooth 3-fold blow-up `B : Blowup3FoldData` along a smooth curve `C ⊂ X`:
   - (Iskovskikh–Prokhorov / Fulton Thm 6.7) `E² = -σ*C + (deg N_{C/X}) · j_*(f)` in `A₁(X̃)`.
   - (Projection formula on `σ*C`) `E · σ*C = 0`.
   - (Triple self-intersection) `E³ = -deg N_{C/X}`.
   - (Divisor pullback intersections) For any divisor `D` with `D · C = dC`:
     `E² · σ*D = -dC`, and `E · (dC · j_*(f)) = -dC`, while `σ*D · (dC · j_*(f)) = 0`.
2. In the concrete Chow ring `A*(Bl_L ℙ³)` (blow-up of `ℙ³` along a line `L`, `deg N_{L/ℙ³} = 2`):
   - `(ChowBlLineP3, blZero, blOne, blAdd, blNeg, blMul)` is a commutative ring,
   - `E² = -H² + 2f`,
   - `E³ = -2[pt]`,
   - `E · H² = 0`, `E² · H = -[pt]`, and `E · H = f ≠ 0` (clarifying that `E · σ*D = (D · C) f`
     is nonzero in `A₁(X̃)` when `D · C ≠ 0`, while `E · σ*D₁ · σ*D₂ = 0`).
-/
theorem main :
    (∀ B : Blowup3FoldData,
      B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
        (B.A1Xtilde.smul B.degN (B.jPush B.fE)) ∧
      B.intE B.sigmaStarC = 0 ∧
      B.intE B.E2 = -B.degN ∧
      (∀ dC : Int,
        B.intPullDiv dC B.E2 = -dC ∧
        B.intE (B.A1Xtilde.smul dC (B.jPush B.fE)) = -dC ∧
        B.intPullDiv dC (B.A1Xtilde.smul dC (B.jPush B.fE)) = 0)) ∧
    ((∀ a b c : ChowBlLineP3, blAdd (blAdd a b) c = blAdd a (blAdd b c)) ∧
     (∀ a b : ChowBlLineP3, blAdd a b = blAdd b a) ∧
     (∀ a : ChowBlLineP3, blAdd blZero a = a) ∧
     (∀ a : ChowBlLineP3, blAdd a (blNeg a) = blZero) ∧
     (∀ a b c : ChowBlLineP3, blMul (blMul a b) c = blMul a (blMul b c)) ∧
     (∀ a b : ChowBlLineP3, blMul a b = blMul b a) ∧
     (∀ a : ChowBlLineP3, blMul blOne a = a) ∧
     (∀ a b c : ChowBlLineP3, blMul a (blAdd b c) = blAdd (blMul a b) (blMul a c)) ∧
     blMul blE blE = blAdd (blNeg blH2) (blAdd blF blF) ∧
     blMul (blMul blE blE) blE = blNeg (blAdd blPt blPt) ∧
     blMul blE blH2 = blZero ∧
     blMul (blMul blE blE) blH = blNeg blPt ∧
     blMul blE blH = blF ∧
     blMul blE blH ≠ blZero) := by
  sorry

end OMA.S_mo_216382
