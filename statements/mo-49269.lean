import Mathlib

/-!
# Iwasawa main conjectures vs Bloch-Kato conjectures

Source: https://mathoverflow.net/questions/49269/iwasawa-main-conjectures-vs-bloch-kato-conjectures
Credit: @Eloitor

The author's clarification under https://mathoverflow.net/a/49407 asks
for a vanishing criterion following from the main conjecture alone. We
use the cyclotomic Greenberg formulation. At each integer n take the
branch of Lₚ(ρ,s) corresponding to W = ρᵛ(1-n), so evaluation at n is
augmentation for the twisted module. L denotes the analytic characteristic
element in this normalization. In a formulation with a denominator, L
denotes the numerator specified by the characteristic-ideal identity.
Only its germ at n matters. No interpolation or regulator hypothesis
enters the implication, so L can be any representative of this germ up
to an analytic unit.

For the Greenberg local conditions see Ochi and Venjakob, §5, (23),
https://www.mathi.uni-heidelberg.de/~otmar/papervenjakob/iwamod.pdf.
Use absolute Galois groups and impose unramifiedness also outside S.
There the action is unramified, so the cocycle must vanish on inertia
and descends to the quotient unramified outside S. At p transport the
chosen plus spaces with the twist, without recomputing a filtration.
The geometric and Panchishkin hypotheses in the application motivate
the choice of spaces and the main conjecture. The comparison uses only
the indicated Galois data and the local characteristic identity.

On rational classes we test inertia over the cyclotomic tower. This
incorporates the local correction at p into the Selmer condition. In
particular we do not impose the crystalline condition at every twist.
The global correction comes from inflation-restriction for Γ ≃ ℤₚ.
The kernel H¹(Γ,W^Gal(K̄/K∞)) has dimension dim H⁰(K,W). After passage
to rational Tate modules the Γ-invariants of the discrete tower Selmer
group thus account for r - h. This is the dimension of the fiber of X
at augmentation, whereas the characteristic ideal counts multiplicity.
-/

namespace OMA.S_mo_49269

noncomputable section

open scoped TensorProduct
open Module Filter Topology

universe u

abbrev G (K : Type u) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev Integers (K : Type u) [Field K] := integralClosure ℤ (AlgebraicClosure K)
abbrev Place (K : Type u) [Field K] := MaximalSpectrum (Integers K)
abbrev W (p d : ℕ) [Fact p.Prime] := Module.Dual ℚ_[p] (Fin d → ℚ_[p])

variable {K : Type u} [Field K] {p d : ℕ} [Fact p.Prime]

def cyclo (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] : G K →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure K) p).comp
    (MulSemiringAction.toRingAut (G K) (AlgebraicClosure K))

/-- Absolute Galois group of the cyclotomic ℤₚ-extension. Killing the
finite part in the quotient also handles the sign at p = 2. -/
def tower (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] : Subgroup (G K) :=
  (CommGroup.torsion ℤ_[p]ˣ).comap (cyclo K p)

/-- Index by primes of the algebraic closure, so every conjugate is tested. -/
def inertia (v : Place K) (g : G K) : Prop :=
  ∀ x y : Integers K, g x.val = y.val → y - x ∈ v.asIdeal

def moves (g : G K) (v w : Place K) : Prop :=
  ∀ x y : Integers K, g x.val = y.val → (x ∈ v.asIdeal ↔ y ∈ w.asIdeal)

variable (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ)

def act (g : G K) : Module.End ℚ_[p] (W p d) :=
  (((cyclo K p g ^ (1 - n)).val : ℤ_[p]) : ℚ_[p]) • ρ.dual g

/-- The arithmetic data used by the comparison. The plus spaces at p are
the Panchishkin local data, transported with the twist. They enter only
through equivariance. The implication needs no Hodge-theoretic hypotheses
to deduce the comparison once the characteristic identity is given. -/
structure Datum where
  irreducible : ρ.IsIrreducible
  continuous : ∀ x, Continuous (fun g => ρ g x)
  unramified : ∃ m : ℕ, m ≠ 0 ∧ ∀ v : Place K, (m : Integers K) ∉ v.asIdeal →
    ∀ g, inertia v g → ρ g = 1
  T : Submodule ℤ_[p] (W p d)
  lattice : T.IsLattice ℚ_[p]
  stable : ∀ g x, x ∈ T → act ρ n g x ∈ T
  plus : Place K → Submodule ℚ_[p] (W p d)
  away : ∀ v, (p : Integers K) ∉ v.asIdeal → plus v = ⊥
  equivariant : ∀ g v w, moves g v w → ∀ x, x ∈ plus v → act ρ n g x ∈ plus w

variable {ρ n} (D : Datum ρ n)

/-- Continuous rational cocycles, locally coboundaries modulo the plus
space on I_v ∩ Gal(K̄/K∞). Away from p this is ordinary unramifiedness.
Spans here and below bundle sets already closed under linear combinations. -/
def rationalZ : Submodule ℚ_[p] (G K → W p d) :=
  Submodule.span ℚ_[p] {c |
    (∀ x, Continuous (fun g => c g x)) ∧
    (∀ g h, c (g * h) = c g + act ρ n g (c h)) ∧
    ∀ v : Place K, ∃ b : W p d, ∀ g : G K, g ∈ tower K p → inertia v g →
      c g - (act ρ n g b - b) ∈ D.plus v}

def rationalB (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ) :
    Submodule ℚ_[p] (G K → W p d) :=
  Submodule.span ℚ_[p] {c | ∃ b, ∀ g, c g = act ρ n g b - b}

abbrev Selmer :=
  ↥(rationalZ D) ⧸ (rationalB ρ n).comap (rationalZ D).subtype

def fixed (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ) :
    Submodule ℚ_[p] (W p d) :=
  ⨅ g : G K, LinearMap.ker (act ρ n g - 1)

/-- Greenberg cocycles over K∞ with coefficients in the discrete W/T.
Use locally constant lifts to W. A continuous map to W/T always admits
such a lift by choosing a representative of each value. -/
def towerZ : Submodule ℤ_[p] (tower K p → W p d) :=
  Submodule.span ℤ_[p] {c |
    IsLocallyConstant c ∧
    (∀ g h, c (g * h) - c g - act ρ n g.val (c h) ∈ D.T) ∧
    ∀ v : Place K, ∃ b : W p d, ∀ g : tower K p, inertia v g.val →
      ∃ a ∈ D.plus v, c g - (act ρ n g.val b - b) - a ∈ D.T}

/-- This kills both changes of lifts and global coboundaries. -/
def towerB : Submodule ℤ_[p] (tower K p → W p d) :=
  Submodule.span ℤ_[p] {c | ∃ b : W p d, ∀ g : tower K p,
    c g - (act ρ n g.val b - b) ∈ D.T}

abbrev SelmerInf :=
  ↥(towerZ D) ⧸ (towerB D).comap (towerZ D).subtype

/-- The operator on discrete Selmer classes induced by a lift of a
topological generator of Gal(K∞/K). The action is specified on cocycles
to avoid choosing representatives of quotient classes. -/
def generatorAction (U : Module.End ℤ_[p] (SelmerInf D)) : Prop :=
  ∃ γ : G K, Dense {g : G K | ∃ m : ℤ, g * (γ ^ m)⁻¹ ∈ tower K p} ∧
    ∀ c : towerZ D, ∃ e : towerZ D,
      (∀ h k : tower K p, γ⁻¹ * h.val * γ = k.val →
        e.val h - act ρ n γ (c.val k) ∈ D.T) ∧
      U (Submodule.Quotient.mk c) = Submodule.Quotient.mk e

abbrev Divisible (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⧸ (Algebra.linearMap ℤ_[p] ℚ_[p]).range

/-- The Pontryagin dual of the discrete Selmer group, with p inverted. -/
abbrev X :=
  ℚ_[p] ⊗[ℤ_[p]] (SelmerInf D →ₗ[ℤ_[p]] Divisible p)

def dualAction (U : Module.End ℤ_[p] (SelmerInf D)) : Module.End ℚ_[p] (X D) :=
  LinearMap.baseChange ℚ_[p] (LinearMap.lcomp ℤ_[p] (Divisible p) U)

def characteristic {E : Type*} [AddCommGroup E] [Module ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] (f : Module.End ℚ_[p] E) : Polynomial ℚ_[p] :=
  f.charpoly

/-- The characteristic-ideal identity of the cyclotomic IMC localized at
the chosen character. After inverting p the distinguished factor is the
characteristic polynomial of the generator on X, in the variable 1+T.
Transposing instead of inverse-transposing has the same divisor at 1.
The local coordinate T = s-n differs from the cyclotomic parameter by a
unit in the analytic local ring. No semisimplicity is assumed. -/
def LocalMainConjecture (L : ℚ_[p] → ℚ_[p]) : Prop :=
  ∃ U : Module.End ℤ_[p] (SelmerInf D), generatorAction D U ∧
    ∃ _ : FiniteDimensional ℚ_[p] (X D), ∃ e : ℚ_[p] → ℚ_[p],
      AnalyticAt ℚ_[p] e (n : ℚ_[p]) ∧ e n ≠ 0 ∧
      ∀ᶠ s in 𝓝 (n : ℚ_[p]),
        L s = e s * (characteristic (dualAction D U)).eval (1 + (s - n))

/-- The main conjecture alone gives the vanishing criterion and an upper
bound for the corrected Selmer dimension. Higher multiplicities can occur
in the characteristic polynomial without increasing the eigenspace. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [NumberField K]
      (d : ℕ) (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p]))
      (n : ℤ) (D : Datum ρ n) (L : ℚ_[p] → ℚ_[p]),
      LocalMainConjecture D L →
      FiniteDimensional ℚ_[p] (Selmer D) ∧
      let r := finrank ℚ_[p] (Selmer D)
      let h := finrank ℚ_[p] (fixed ρ n)
      h ≤ r ∧ (L n = 0 ↔ h < r) ∧
        (↑(r - h) : ℕ∞) ≤ analyticOrderAt L (n : ℚ_[p]) := by
  sorry

end

end OMA.S_mo_49269
