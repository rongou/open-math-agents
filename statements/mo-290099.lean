import Mathlib

/-!
MathOverflow 290099, https://mathoverflow.net/questions/290099
The horizontal variable is the sample count, with mesh size held fixed.
We count distinct half-open grid boxes, allowing any grid origin.
The orbit count and the whole-attractor count need not have the same limit.
The last clause concerns uniformity over starting times of a single orbit.
It does not assume a probability law or estimate an ensemble average.
-/

noncomputable section
open Filter Topology
namespace OMA.S_mo_290099

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Index (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

def box (o : Point d) (ε : ℝ) (x : Point d) : Index d :=
  fun i => ⌊(x i - o i) / ε⌋

def seen (o : Point d) (ε : ℝ) (x : ℕ → Point d) (n : ℕ) : Set (Index d) :=
  box o ε '' (x '' Set.Iio n)

def count (o : Point d) (ε : ℝ) (x : ℕ → Point d) (n : ℕ) : ℕ :=
  (seen o ε x n).ncard

theorem main :
    ∀ (d : ℕ) (o : Point d) (ε : ℝ), 0 < ε →
    (∀ (y : Point d) (b : Index d), box o ε y = b ↔
      ∀ i, o i + b i * ε ≤ y i ∧ y i < o i + ((b i : ℝ) + 1) * ε) ∧
    (∀ (A : Set (Point d)) (l u : Point d), A ⊆ Set.Icc l u →
      ∀ x : ℕ → Point d, Set.range x ⊆ A →
      let B := box o ε '' A
      let R := Set.range (box o ε ∘ x)
      B.Finite ∧ R.Finite ∧ Monotone (count o ε x) ∧
      (∀ᶠ n in atTop, seen o ε x n = R ∧ count o ε x n = R.ncard) ∧
      (∀ w : ℕ → ℝ, Tendsto
        (fun n => w n * ((R.ncard : ℝ) - count o ε x n)) atTop (𝓝 0)) ∧
      (∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n, 0 ≤ r n) →
        ((∀ᶠ n in atTop, (B.ncard : ℝ) - count o ε x n ≤ r n) ↔
          ∀ y ∈ A, ∃ k, box o ε (x k) = box o ε y))) ∧
    (∀ (f : Point d → Point d) (a p : Point d) (b : Index d),
      Continuous f → f p = p →
      let x := fun k : ℕ => f^[k] a
      p ∈ closure (Set.range x) →
      p ∉ closure {y | box o ε y = b} →
      (∀ s : ℕ, ∃ k : ℕ, box o ε (x (k + s)) = b) →
      ∀ n : ℕ, ∃ s : ℕ, ∃ m > n,
        count o ε (fun k => x (k + s)) n < count o ε (fun k => x (k + s)) m) := by sorry

end OMA.S_mo_290099
