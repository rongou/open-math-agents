import Mathlib
/-! # Strong order property in continuous logic
Source: https://mathoverflow.net/questions/138698
`F m` indexes formulas in m tuple variables; `val` interprets them in [0,1].
Saturation is stated as countable realization from finite approximate satisfiability.
-/
namespace OMA.S_mo_138698
universe u v
def Saturated {A : Type u} {F : ℕ → Type v}
    (val : ∀ {m}, F m → (Fin m → A) → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ (m : ℕ) (f : ℕ → F m) (r : ℕ → ℝ),
    (∀ (s : Finset ℕ) (ε : ℝ), 0 < ε →
      ∃ x : Fin m → A, ∀ k ∈ s, (val (f k) x : ℝ) ≤ r k + ε) →
    ∃ x : Fin m → A, ∀ k, (val (f k) x : ℝ) ≤ r k
noncomputable def cycleMax {A : Type u} {n : ℕ} (hn : 0 < n)
    (φ : A → A → Set.Icc (0 : ℝ) 1) (x : Fin n → A) : ℝ :=
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  (Finset.univ.image fun i : Fin n => (φ (x i) (x (finRotate n i)) : ℝ)).max'
    (Finset.univ_nonempty.image _)
/-- Exact zero-cycle exclusion is equivalent to a positive infimum gap,
with the same zero-valued forward chain, in a countably saturated model. -/
theorem main :
    ∀ {A : Type u} [Nonempty A] {F : ℕ → Type v}
      (val : ∀ {m}, F m → (Fin m → A) → Set.Icc (0 : ℝ) 1),
    Saturated val →
    ∀ (n : ℕ) (hn : 3 ≤ n) (φ : A → A → Set.Icc (0 : ℝ) 1)
      (edge : Fin n → F n),
    (∀ i x, val (edge i) x = φ (x i) (x (finRotate n i))) →
    ((∃ a : ℕ → A, (∀ i j, i < j → (φ (a i) (a j) : ℝ) = 0) ∧
        ¬ ∃ x : Fin n → A, ∀ i, (φ (x i) (x (finRotate n i)) : ℝ) = 0) ↔
     (∃ a : ℕ → A, (∀ i j, i < j → (φ (a i) (a j) : ℝ) = 0) ∧
        0 < sInf (Set.range (cycleMax (show 0 < n by omega) φ)))) := by
  sorry
end OMA.S_mo_138698
