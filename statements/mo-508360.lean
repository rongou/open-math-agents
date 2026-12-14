import Mathlib

namespace OMA.S_mo_508360

abbrev OmegaOne := Set.Iio (Ordinal.omega 1 : Ordinal.{0})

abbrev LimitOrdinal := {α : OmegaOne // Order.IsSuccLimit α.val}

/-- The derived set Λ₂ of the nonzero limit ordinals Λ. -/
def IsLimitOfLimits (α : LimitOrdinal) : Prop :=
  ∀ δ : OmegaOne, δ < α.val → ∃ β : LimitOrdinal, δ < β.val ∧ β.val < α.val

structure LadderSystem where
  rung : LimitOrdinal → ℕ → OmegaOne
  increasing : ∀ α, StrictMono (rung α)
  below : ∀ α n, rung α n < α.val
  cofinal : ∀ (α : LimitOrdinal) (δ : OmegaOne), δ < α.val → ∃ n, δ < rung α n

def GuessesClubs (L : LadderSystem) : Prop :=
  ∀ C : Set OmegaOne, IsClub C → ∃ α : LimitOrdinal, Set.range (L.rung α) ⊆ C

def NyikosLadderConventions (L : LadderSystem) : Prop :=
  (∀ (α : LimitOrdinal) (n : ℕ), α.val.val = Ordinal.omega0 * Ordinal.omega0 →
    (L.rung α n).val = Ordinal.omega0 * (↑(n + 1) : Ordinal)) ∧
  (∀ (α : LimitOrdinal) (n : ℕ), ¬ IsLimitOfLimits α →
    ∃ β : Ordinal, (L.rung α n).val = Order.succ β)

abbrev LongRayWithZero := Lex (OmegaOne × Set.Ico (0 : ℝ) 1)

instance : TopologicalSpace LongRayWithZero := Preorder.topology _

def ordinalPoint (α : OmegaOne) : LongRayWithZero :=
  toLex (α, ⟨0, le_rfl, zero_lt_one⟩)

def zeroPoint : LongRayWithZero :=
  ordinalPoint ⟨0, Ordinal.omega_pos 1⟩

/-- The chart interval (0, α + 1) in the open long ray. -/
def chartDomain (α : OmegaOne) : Set LongRayWithZero :=
  {p | zeroPoint < p ∧ (ofLex p).1 ≤ α}

abbrev Circle := AddCircle (2 * Real.pi)

/-- The zero-angle arcs have coordinates a α p in the fiber over p.
The change of trivialization on an overlap is translation by their difference. -/
def CompatibleArcs (a : OmegaOne → LongRayWithZero → Circle) : Prop :=
  ∀ α β : OmegaOne, β < α → ContinuousOn (fun p => a α p - a β p) (chartDomain β)

/-- Following the upper arc to β and then the lower arc to p arrives one radian
above the point obtained by following the upper arc directly to p. -/
def Jolts (a : OmegaOne → LongRayWithZero → Circle)
    (α β : OmegaOne) (p : LongRayWithZero) : Prop :=
  β < α ∧ zeroPoint < p ∧ p ≤ ordinalPoint β ∧
    a β p + (a α (ordinalPoint β) - a β (ordinalPoint β)) =
      a α p + ((1 : ℝ) : Circle)

def ApproachesFromBelow (s : ℕ → OmegaOne) (α : OmegaOne) : Prop :=
  (∀ n, s n < α) ∧
  ∀ δ : OmegaOne, δ < α → ∃ N : ℕ, ∀ n ≥ N, δ < s n

def NyikosJolts (L : LadderSystem) (a : OmegaOne → LongRayWithZero → Circle) : Prop :=
  (∀ (α : LimitOrdinal), IsLimitOfLimits α → ∀ β : ℕ → LimitOrdinal,
    ApproachesFromBelow (fun n => (β n).val) α.val →
    ∃ k : ℕ → ℕ,
      ApproachesFromBelow (fun n => L.rung (β n) (k n)) α.val ∧
      ∀ n, Jolts a α.val (β n).val (ordinalPoint (L.rung (β n) (k n)))) ∧
  (∀ (β γ : LimitOrdinal) (k : ℕ), IsLimitOfLimits β →
    L.rung β k < γ.val → γ.val ≤ L.rung β (k + 1) →
    ∃ p : LongRayWithZero, ordinalPoint (L.rung β k) < p ∧ p < ordinalPoint γ.val ∧
      Jolts a β.val γ.val p)

/--
MathOverflow question 508360 by Mathieu Baillif.
https://mathoverflow.net/questions/508360

Under ♣C, Nyikos can choose compatible arc charts for the principal circle bundle over
the open long ray satisfying the two jolt conditions on page 11 of his draft.
The first condition chooses every witness ξₙ on L_{βₙ}, with the witnesses
converging to α. The second places a jolt strictly between σβ(k) and γ when
σβ(k) < γ ≤ σβ(k+1). This is the induction condition Baillif singles out
in his comment asking how it can hold for every β in Λ₂.
https://people.math.sc.edu/nyikos/A.pdf#page=11

The draft defines a jolt for α > β, so the input sequences in condition (1)
approach α from below. The circle is ℝ modulo 2π, and the jolt uses the draft's
positive direction for the lower arc relative to the upper arc. Section 4 uses
charts over (0, α+1). The ambient lexicographic ray keeps zero to express these
intervals, with the open ray given by removing zero as in Baillif's follow-up.
Arc coordinates outside a chart domain are unused. The ladder at ω·ω and the
successor rungs at limits outside Λ₂ are the conventions stated on page 11.
The antecedent uses the closed unbounded set formulation of ♣C in the draft.

As a check, compared the two-step angle transport with the direct upper arc
modulo 2π at three sample fibers, including a wrap through zero. In the first
three gaps of the ω·ω ladder, checked that γ = ω·(n+1) is included and that
ω·n+1 lies strictly between ω·n and γ, as a sample rung of Lγ.
Baillif gives the witnesses on the lower ladders in Section 3 and Lemma 5.1.
His jolt formula subtracts the transported lower arc from the upper arc.
Reflecting the fiber angles converts it to the orientation in Nyikos' draft.
https://arxiv.org/abs/2607.05535

Not stated here: the literature request or the consequences for countable
compactness, noncompactness and the absence of a copy of ω₁. The statement
isolates the construction step raised in Baillif's comment.
-/
theorem main :
    (∃ L : LadderSystem, GuessesClubs L) →
    ∃ (L : LadderSystem) (a : OmegaOne → LongRayWithZero → Circle),
      GuessesClubs L ∧ NyikosLadderConventions L ∧ CompatibleArcs a ∧ NyikosJolts L a := by
  sorry

end OMA.S_mo_508360
