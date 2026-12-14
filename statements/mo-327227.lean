import Mathlib.Data.Rat.Floor

/-!
# Continuous Analogues of Schützenberger Promotion on Order Polytopes (MO-327227)

Given a finite nonempty poset `P` on `Fin n`, its order polytope `O(P)` consists of
order-preserving labellings `L : Fin n → ℚ` with values in `[0, 1]`. The generic subset
`O_*(P)` consists of injective labellings in `O(P)`, with bottom face `O_0(P)`
(`∃ x, L x = 0`) and top face `O_1(P)` (`∃ x, L x = 1`).

Following James Propp (MathOverflow 327227), we formalize:
1. The Schützenberger identification `σ : O_1 \ O_0 → O_0 \ O_1` (jeu de taquin slide down
   from the unique label-1 maximal element along a covering chain to a minimal element)
   and its two-sided inverse `τ : O_0 \ O_1 → O_1 \ O_0` (slide up from label 0), together
   with label-set shift `im(σ(L)) = (im(L) \ {1}) ∪ {0}`.
2. The continuous-time flow `Φ_t` in the `(1, ..., 1)` direction on `O_*(P) \ O_1(P)`
   reentering `O_0 \ O_1` via `σ` upon hitting `O_1`: `Φ_t` satisfies the semigroup law
   `Φ_{s+t} = Φ_t ∘ Φ_s`, preserves the label set at `t = 1`, and is equivariant with
   discrete Schützenberger promotion `∂` on induced linear extensions (so `Φ_1` induces
   total promotion `∂^n`).
3. Universal continuous-time homomesy of the total label sum: for every finite nonempty
   poset `P` of size `n` and every `L ∈ O_*(P) \ O_1(P)`, the unit-time average of
   `∑ x, Φ_t(L)(x)` equals `n / 2`.
4. Propp's `[2] × [2]` example `(1/7, 2/7, 3/7, 4/7)` jumping at `t = 3/7` to
   `(0, 5/7, 4/7, 6/7)`, period-1 return `Φ_1(L) = L`, universal pairwise continuous-time
   homomesy `avg(0) + avg(3) = 1` and `avg(1) + avg(2) = 1`, and separation between
   discrete-time and continuous-time homomesy (every individual coordinate rank is
   homomesic under discrete promotion on `[2] × [2]`, whereas no individual coordinate is
   homomesic under the continuous-time flow).
-/

namespace OMA.S_mo_327227

/-- A finite poset on `Fin n` with decidable order relation. -/
structure FinPoset (n : Nat) where
  le : Fin n → Fin n → Prop
  le_refl : ∀ x, le x x
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_trans : ∀ x y z, le x y → le y z → le x z
  decLe : DecidableRel le

/-- `x` is covered by `y` in `P` (`x ⋖ y`). -/
def IsCover {n : Nat} (P : FinPoset n) (x y : Fin n) : Prop :=
  P.le x y ∧ x ≠ y ∧ ∀ z, P.le x z → P.le z y → z = x ∨ z = y

/-- A descending covering chain `x_0 ⋗ x_1 ⋗ ... ⋗ x_r`. -/
def IsCoverChainDown {n : Nat} (P : FinPoset n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => IsCover P y x ∧ IsCoverChainDown P (y :: rest)

/-- An ascending covering chain `y_0 ⋖ y_1 ⋖ ... ⋖ y_s`. -/
def IsCoverChainUp {n : Nat} (P : FinPoset n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => IsCover P x y ∧ IsCoverChainUp P (y :: rest)

/-- Order polytope `O(P)` of rational labellings `L : Fin n → [0, 1]`. -/
def InOrderPolytope {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) : Prop :=
  (∀ x, 0 ≤ L x ∧ L x ≤ 1) ∧ (∀ x y, P.le x y → L x ≤ L y)

/-- Generic order polytope `O_*(P)` of injective labellings in `O(P)`. -/
def InOStar {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) : Prop :=
  InOrderPolytope P L ∧ (∀ x y, x ≠ y → L x ≠ L y)

/-- Bottom face `O_0(P)`: generic labellings attaining `0`. -/
def InO0 {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) : Prop :=
  InOStar P L ∧ ∃ x, L x = 0

/-- Top face `O_1(P)`: generic labellings attaining `1`. -/
def InO1 {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) : Prop :=
  InOStar P L ∧ ∃ x, L x = 1

/-- Sum of a rational-valued function on `Fin n`. -/
def finSumRat {n : Nat} (f : Fin n → ℚ) : ℚ :=
  match n with
  | 0 => 0
  | k + 1 => finSumRat (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

/-- Auxiliary argmax over `{0, ..., k}` in `Fin n`. -/
def argMaxAux {n : Nat} (L : Fin n → ℚ) : (k : Nat) → k < n → Fin n
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
    let prev := argMaxAux L k (Nat.lt_of_succ_lt hk)
    let cur : Fin n := ⟨k + 1, hk⟩
    if L prev < L cur then cur else prev

/-- Index achieving the maximum of `L` on `Fin n` (`0 < n`). -/
def argMax {n : Nat} (hn : 0 < n) (L : Fin n → ℚ) : Fin n :=
  argMaxAux L (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-- Maximum value of `L` on `Fin n` (`0 < n`). -/
def maxVal {n : Nat} (hn : 0 < n) (L : Fin n → ℚ) : ℚ :=
  L (argMax hn L)

/-- Auxiliary argmin over `{0, ..., k}` in `Fin n`. -/
def argMinAux {n : Nat} (L : Fin n → ℚ) : (k : Nat) → k < n → Fin n
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
    let prev := argMinAux L k (Nat.lt_of_succ_lt hk)
    let cur : Fin n := ⟨k + 1, hk⟩
    if L cur < L prev then cur else prev

/-- Index achieving the minimum of `L` on `Fin n` (`0 < n`). -/
def argMin {n : Nat} (hn : 0 < n) (L : Fin n → ℚ) : Fin n :=
  argMinAux L (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-- Auxiliary search for the strictly smaller element below `x` with largest `L`-label. -/
def maxBelowAux {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) (x : Fin n) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    let prev := maxBelowAux P L x k (Nat.le_of_succ_le hk)
    let cur : Fin n := ⟨k, hk⟩
    letI := P.decLe
    if P.le cur x ∧ cur ≠ x then
      match prev with
      | none => some cur
      | some p => if L p < L cur then some cur else some p
    else prev

/-- Strictly smaller element below `x` maximizing `L`, or `none` if `x` is minimal. -/
def maxBelow {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) (x : Fin n) : Option (Fin n) :=
  maxBelowAux P L x n (Nat.le_refl n)

/-- Auxiliary search for the strictly larger element above `x` with smallest `L`-label. -/
def minAboveAux {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) (x : Fin n) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    let prev := minAboveAux P L x k (Nat.le_of_succ_le hk)
    let cur : Fin n := ⟨k, hk⟩
    letI := P.decLe
    if P.le x cur ∧ x ≠ cur then
      match prev with
      | none => some cur
      | some p => if L cur < L p then some cur else some p
    else prev

/-- Strictly larger element above `x` minimizing `L`, or `none` if `x` is maximal. -/
def minAbove {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) (x : Fin n) : Option (Fin n) :=
  minAboveAux P L x n (Nat.le_refl n)

/-- Trace the descending jeu de taquin chain from `x` with recursion fuel. -/
def slideDownChainAux {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) : Nat → Fin n → List (Fin n)
  | 0, x => [x]
  | fuel + 1, x =>
    match maxBelow P L x with
    | none => [x]
    | some y => x :: slideDownChainAux P L fuel y

/-- Descending Schützenberger chain starting at the maximum-label element of `L`. -/
def slideDownChain {n : Nat} (P : FinPoset n) (hn : 0 < n) (L : Fin n → ℚ) : List (Fin n) :=
  slideDownChainAux P L n (argMax hn L)

/-- Trace the ascending jeu de taquin chain from `x` with recursion fuel. -/
def slideUpChainAux {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) : Nat → Fin n → List (Fin n)
  | 0, x => [x]
  | fuel + 1, x =>
    match minAbove P L x with
    | none => [x]
    | some y => x :: slideUpChainAux P L fuel y

/-- Ascending Schützenberger chain starting at the minimum-label element of `L`. -/
def slideUpChain {n : Nat} (P : FinPoset n) (hn : 0 < n) (L : Fin n → ℚ) : List (Fin n) :=
  slideUpChainAux P L n (argMin hn L)

/-- Shift labels along a chain `[x_0, ..., x_r]`, placing `endVal` at `x_r`. -/
def applySlide {n : Nat} (L : Fin n → ℚ) (endVal : ℚ) : List (Fin n) → Fin n → ℚ
  | [], x => L x
  | [a], x => if x = a then endVal else L x
  | a :: b :: rest, x => if x = a then L b else applySlide L endVal (b :: rest) x

/-- Schützenberger identification `σ : O_1 \ O_0 → O_0 \ O_1`. -/
def schutzenbergerDown {n : Nat} (P : FinPoset n) (hn : 0 < n) (L : Fin n → ℚ) : Fin n → ℚ :=
  applySlide L 0 (slideDownChain P hn L)

/-- Inverse Schützenberger identification `τ : O_0 \ O_1 → O_1 \ O_0`. -/
def schutzenbergerUp {n : Nat} (P : FinPoset n) (hn : 0 < n) (L : Fin n → ℚ) : Fin n → ℚ :=
  applySlide L 1 (slideUpChain P hn L)

/-- One-jump map: flow upward until hitting `O_1`, then jump to `O_0` via `σ`. -/
def jumpMap {n : Nat} (P : FinPoset n) (hn : 0 < n) (L : Fin n → ℚ) : Fin n → ℚ :=
  let dt := 1 - maxVal hn L
  schutzenbergerDown P hn (fun x => L x + dt)

/-- Continuous-time flow with an explicit upper bound on the number of jumps. -/
def contFlowSteps {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    Nat → (Fin n → ℚ) → ℚ → (Fin n → ℚ)
  | 0, L, t => fun x => L x + t
  | k + 1, L, t =>
    let dt := 1 - maxVal hn L
    if t < dt then fun x => L x + t
    else contFlowSteps P hn k (jumpMap P hn L) (t - dt)

/-- Continuous-time Schützenberger promotion flow `Φ_t(L)` on `O_*(P) \ O_1(P)` for `t ≥ 0`. -/
def contFlow {n : Nat} (P : FinPoset n) (hn : 0 < n) (L : Fin n → ℚ) (t : ℚ) : Fin n → ℚ :=
  contFlowSteps P hn ((t.floor.toNat + 1) * n) L t

/-- Exact piecewise-linear integral of `Φ_s(L)` over `s ∈ [0, t]` with jump fuel. -/
def contFlowIntegralSteps {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    Nat → (Fin n → ℚ) → ℚ → (Fin n → ℚ)
  | 0, L, t => fun x => t * (L x + t / 2)
  | k + 1, L, t =>
    let dt := 1 - maxVal hn L
    if t < dt then fun x => t * (L x + t / 2)
    else
      let rest := contFlowIntegralSteps P hn k (jumpMap P hn L) (t - dt)
      fun x => dt * (L x + dt / 2) + rest x

/-- Unit-time average `∫_0^1 Φ_t(L)(x) dt` along the continuous-time flow. -/
def unitTimeAvg {n : Nat} (P : FinPoset n) (hn : 0 < n) (L : Fin n → ℚ) : Fin n → ℚ :=
  contFlowIntegralSteps P hn n L 1

/-- Count elements in `{0, ..., k - 1}` with strictly smaller `L`-label than `x`. -/
def countLtAux {n : Nat} (L : Fin n → ℚ) (x : Fin n) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countLtAux L x k (Nat.le_of_succ_le hk) + if L ⟨k, hk⟩ < L x then 1 else 0

/-- Linear extension (0-indexed rank function `Fin n → {0, ..., n-1}`) induced by `L`. -/
def inducedLinExt {n : Nat} (L : Fin n → ℚ) (x : Fin n) : Nat :=
  countLtAux L x n (Nat.le_refl n)

/-- Discrete Schützenberger promotion `∂` on 0-indexed linear extensions of `P`. -/
def discretePromotion {n : Nat} (P : FinPoset n) (hn : 0 < n) (e : Fin n → Nat) : Fin n → Nat :=
  let L : Fin n → ℚ := fun x => (e x : ℚ)
  let c := slideDownChain P hn L
  let rec applyDisc : List (Fin n) → Fin n → Nat
    | [], x => e x + 1
    | [a], x => if x = a then 0 else e x + 1
    | a :: b :: rest, x => if x = a then e b + 1 else applyDisc (b :: rest) x
  applyDisc c

/-- The diamond poset `[2] × [2]` with `0 = (1,1)`, `1 = (1,2)`, `2 = (2,1)`, `3 = (2,2)`. -/
def poset2x2 : FinPoset 4 where
  le x y := x = y ∨ x.val = 0 ∨ y.val = 3
  le_refl _ := Or.inl rfl
  le_antisymm x y h1 h2 := by
    rcases h1 with rfl | h1 | h1
    · rfl
    · rcases h2 with rfl | h2 | h2
      · rfl
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
    · rcases h2 with rfl | h2 | h2
      · rfl
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
  le_trans x y z h1 h2 := by
    rcases h1 with rfl | h1 | h1
    · exact h2
    · exact Or.inr (Or.inl h1)
    · rcases h2 with rfl | h2 | h2
      · exact Or.inr (Or.inr h1)
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact Or.inr (Or.inr h2)
  decLe _ _ := inferInstance

/-- James Propp's worked example labelling on `[2] × [2]`: `(1/7, 2/7, 3/7, 4/7)`. -/
def proppEx2x2 : Fin 4 → ℚ
  | ⟨0, _⟩ => 1 / 7
  | ⟨1, _⟩ => 2 / 7
  | ⟨2, _⟩ => 3 / 7
  | ⟨3, _⟩ => 4 / 7

/-- Main theorem (MO-327227): Continuous Schützenberger promotion flow on order polytopes. -/
theorem main :
    -- Part 1: Bijectivity, covering-chain property, and value-set shift of σ and τ
    (∀ (n : Nat) (hn : 0 < n) (P : FinPoset n),
      (∀ L, InO1 P L → ¬InO0 P L →
        InO0 P (schutzenbergerDown P hn L) ∧
        ¬InO1 P (schutzenbergerDown P hn L) ∧
        IsCoverChainDown P (slideDownChain P hn L) ∧
        schutzenbergerUp P hn (schutzenbergerDown P hn L) = L ∧
        (∀ v : ℚ, (∃ x, schutzenbergerDown P hn L x = v) ↔ (v = 0 ∨ (v ≠ 1 ∧ ∃ x, L x = v)))) ∧
      (∀ L', InO0 P L' → ¬InO1 P L' →
        InO1 P (schutzenbergerUp P hn L') ∧
        ¬InO0 P (schutzenbergerUp P hn L') ∧
        IsCoverChainUp P (slideUpChain P hn L') ∧
        schutzenbergerDown P hn (schutzenbergerUp P hn L') = L')) ∧
    -- Part 2: Continuous-time flow semigroup law, time-1 label-set invariance, and promotion equivariance
    (∀ (n : Nat) (hn : 0 < n) (P : FinPoset n) (L : Fin n → ℚ),
      InOStar P L → ¬InO1 P L →
        (∀ t : ℚ, 0 ≤ t → InOStar P (contFlow P hn L t) ∧ ¬InO1 P (contFlow P hn L t)) ∧
        contFlow P hn L 0 = L ∧
        (∀ s t : ℚ, 0 ≤ s → 0 ≤ t →
          contFlow P hn L (s + t) = contFlow P hn (contFlow P hn L s) t) ∧
        (∀ v : ℚ, (∃ x, contFlow P hn L 1 x = v) ↔ (∃ x, L x = v)) ∧
        inducedLinExt (jumpMap P hn L) = discretePromotion P hn (inducedLinExt L) ∧
        inducedLinExt (contFlow P hn L 1) = (discretePromotion P hn)^[n] (inducedLinExt L)) ∧
    -- Part 3: Universal continuous-time homomesy of the total label sum
    (∀ (n : Nat) (hn : 0 < n) (P : FinPoset n) (L : Fin n → ℚ),
      InOStar P L → ¬InO1 P L →
        finSumRat (unitTimeAvg P hn L) = (n : ℚ) / 2) ∧
    -- Part 4: Propp's [2] x [2] example, period-1 return, pairwise homomesy, and discrete vs continuous separation
    (let h4 : 0 < 4 := by decide
      (InOStar poset2x2 proppEx2x2 ∧ ¬InO1 poset2x2 proppEx2x2 ∧
       contFlow poset2x2 h4 proppEx2x2 (3 / 7) ⟨0, by decide⟩ = 0 ∧
       contFlow poset2x2 h4 proppEx2x2 (3 / 7) ⟨1, by decide⟩ = 5 / 7 ∧
       contFlow poset2x2 h4 proppEx2x2 (3 / 7) ⟨2, by decide⟩ = 4 / 7 ∧
       contFlow poset2x2 h4 proppEx2x2 (3 / 7) ⟨3, by decide⟩ = 6 / 7) ∧
      (∀ L, InOStar poset2x2 L → ¬InO1 poset2x2 L →
        contFlow poset2x2 h4 L 1 = L ∧
        unitTimeAvg poset2x2 h4 L ⟨0, by decide⟩ + unitTimeAvg poset2x2 h4 L ⟨3, by decide⟩ = 1 ∧
        unitTimeAvg poset2x2 h4 L ⟨1, by decide⟩ + unitTimeAvg poset2x2 h4 L ⟨2, by decide⟩ = 1 ∧
        ((inducedLinExt L ⟨0, by decide⟩ + discretePromotion poset2x2 h4 (inducedLinExt L) ⟨0, by decide⟩ : Nat) = 0 ∧
         (inducedLinExt L ⟨1, by decide⟩ + discretePromotion poset2x2 h4 (inducedLinExt L) ⟨1, by decide⟩ : Nat) = 3 ∧
         (inducedLinExt L ⟨2, by decide⟩ + discretePromotion poset2x2 h4 (inducedLinExt L) ⟨2, by decide⟩ : Nat) = 3 ∧
         (inducedLinExt L ⟨3, by decide⟩ + discretePromotion poset2x2 h4 (inducedLinExt L) ⟨3, by decide⟩ : Nat) = 6)) ∧
      (∃ L1 L2 : Fin 4 → ℚ,
        InOStar poset2x2 L1 ∧ ¬InO1 poset2x2 L1 ∧
        InOStar poset2x2 L2 ∧ ¬InO1 poset2x2 L2 ∧
        ∀ x : Fin 4, unitTimeAvg poset2x2 h4 L1 x ≠ unitTimeAvg poset2x2 h4 L2 x)) := by
  sorry

end OMA.S_mo_327227
