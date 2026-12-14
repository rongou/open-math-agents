import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

namespace OMA.S_mo_464069

open MeasureTheory Filter Set

/-- The fair coin probability measure on `Bool`, assigning mass `1/2` to each outcome. -/
noncomputable def fairCoin : Measure Bool :=
  (PMF.uniformOfFintype Bool).toMeasure

/-- The canonical Lebesgue (Haar / fair-coin product) probability measure on Cantor space `ℕ → Bool`. -/
noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairCoin)

/-- The subset of Cantor space `ℕ → Bool` corresponding to a filter `F` on `ℕ` via indicator functions. -/
def filterSet (F : Filter ℕ) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | {k : ℕ | x k = true} ∈ F}

/-- A filter `F` on `ℕ` is rapid if for every strictly increasing function `f : ℕ → ℕ`, there is
an element `b ∈ filterSet F` with at most `n` ones below `f n` for every `n`. -/
def IsRapid (F : Filter ℕ) : Prop :=
  ∀ f : ℕ → ℕ, StrictMono f →
    ∃ b ∈ filterSet F, ∀ n : ℕ, ((Finset.range (f n)).filter (fun k => b k = true)).card ≤ n

/-- The upward-closed core `J⋆` of a set `J` of finite binary assignments on a finite set `I`:
those `s ∈ J` such that every pointwise larger assignment `t ≥ s` also lies in `J`. -/
def upwardCore {I : Finset ℕ} (J : Finset (I → Bool)) : Finset (I → Bool) :=
  J.filter (fun s => ∀ t : I → Bool, (∀ k : I, s k = true → t k = true) → t ∈ J)

/-- Mokobodzki's Theorem (Schindler, Theorem 9.16), the Bartoszyński–Talagrand smallness
characterization (Schindler, Lemma 9.14), and the upward-closed core / minimum-weight lower
bound `⧫(n) ≥ n + 1` in the proof that no rapid filter is Lebesgue measurable. -/
theorem main :
    (∀ (F : Filter ℕ), F.NeBot → F ≤ Filter.cofinite → IsRapid F →
      ¬ NullMeasurableSet (filterSet F) cantorMeasure) ∧
    (∀ (F : Filter ℕ), F.NeBot → F ≤ Filter.cofinite →
      NullMeasurableSet (filterSet F) cantorMeasure →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ (I : ℕ → Finset ℕ) (J : (n : ℕ) → Finset (I n → Bool)),
          Pairwise (fun m n => Disjoint (I m) (I n)) ∧
          (∀ n, cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) < ENNReal.ofReal (ε n)) ∧
          (∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ J n)) ∧
    (∀ (F : Filter ℕ) (I : ℕ → Finset ℕ) (J : (n : ℕ) → Finset (I n → Bool)),
      F.NeBot →
      Pairwise (fun m n => Disjoint (I m) (I n)) →
      (∀ n, cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) < (2 : ENNReal)⁻¹ ^ (n + 1)) →
      (∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ J n) →
      (∀ n s, s ∈ upwardCore (J n) → ∀ t, (∀ k : I n, s k = true → t k = true) →
        t ∈ upwardCore (J n)) ∧
      (∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ upwardCore (J n)) ∧
      (∀ n s, s ∈ upwardCore (J n) →
        n + 1 ≤ (Finset.univ.filter (fun k : I n => s k = true)).card)) := by
  sorry

end OMA.S_mo_464069
