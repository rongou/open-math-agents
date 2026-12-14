import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1
import Mathlib

/-!
# Reduction `EisenbudGreenHarris.eisenbud_green_harris.R1.H2.R1`

Refines the characteristic-zero slow-growing regime `EisenbudGreenHarris.eisenbud_green_harris.R1.H2`:
1. Eliminates the unit ideal `I = ⊤` unconditionally via `MvPolynomial.isLexIdeal_top`.
2. Proves `I ≠ ⊥` unconditionally from `3 ≤ c`, `f 0 ∈ I`, and regularity of the first element of
   the regular sequence `List.ofFn f`.
3. Splits the remaining proper nonzero homogeneous ideals into the intermediate codimension range
   `3 ≤ c ≤ 5` (`H1`) and the high-codimension range `6 ≤ c` (`H2`).
-/

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1

open MvPolynomial

/-- Intermediate codimension (`3 ≤ c ≤ 5`) for proper nonzero homogeneous ideals in characteristic
zero with slow-growing regular sequences of degrees `≥ 2`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [CharZero K],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n), 3 ≤ c → c ≤ 5 →
      ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
        (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
        ∀ (I : Ideal (MvPolynomial (Fin n) K)),
          I ≠ ⊤ → I ≠ ⊥ → I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
          ∀ (f : Fin c → MvPolynomial (Fin n) K),
            (∀ i, (f i).IsHomogeneous (d i)) → (∀ i, f i ∈ I) →
            RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
            ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
              ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

/-- High codimension (`6 ≤ c`) for proper nonzero homogeneous ideals in characteristic zero with
slow-growing regular sequences of degrees `≥ 2`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [CharZero K],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n), 6 ≤ c →
      ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
        (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
        ∀ (I : Ideal (MvPolynomial (Fin n) K)),
          I ≠ ⊤ → I ≠ ⊥ → I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
          ∀ (f : Fin c → MvPolynomial (Fin n) K),
            (∀ i, (f i).IsHomogeneous (d i)) → (∀ i, f i ∈ I) →
            RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
            ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
              ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

lemma head_ne_zero_of_isRegular {R : Type*} [CommRing R] [Nontrivial R]
    {a : R} {tl : List R} (hreg : RingTheory.Sequence.IsRegular R (a :: tl)) : a ≠ 0 := by
  intro ha0
  subst ha0
  have h0 : IsSMulRegular R (0 : R) := by
    have hweak := hreg.1
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hweak
    exact hweak.1
  exact zero_ne_one (h0 (by simp : (0 : R) • (0 : R) = (0 : R) • (1 : R)))

theorem main : H1 → H2 → OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1.H2 := by
  intro h1 h2 n K _ _ c hc hc3 d hd hd2 hslow I hI f hfd hfI hf
  by_cases htop : I = ⊤
  · refine ⟨⊤, isLexIdeal_top, ?_⟩
    intro e
    have hadd : (⊤ : Ideal (MvPolynomial (Fin n) K)) + purePowersIdeal hc d = ⊤ :=
      le_antisymm le_top le_sup_left
    rw [htop, hadd]
  · have hbot : I ≠ ⊥ := by
      intro hIb
      have hc0 : 0 < c := by omega
      let i0 : Fin c := ⟨0, hc0⟩
      have hcons : ∃ tl, List.ofFn f = f i0 :: tl := by
        cases hlist : List.ofFn f with
        | nil =>
          have hlen := congrArg List.length hlist
          simp at hlen
          omega
        | cons a tl =>
          have ha : a = f i0 := by
            have hget := congrArg (fun l => l[0]?) hlist
            simp [hc0] at hget
            exact hget.symm
          exact ⟨tl, by rw [ha]⟩
      rcases hcons with ⟨tl, htl⟩
      have hf0_ne : f i0 ≠ 0 := head_ne_zero_of_isRegular (htl ▸ hf)
      have hf0_mem : f i0 ∈ (⊥ : Ideal (MvPolynomial (Fin n) K)) := hIb ▸ hfI i0
      exact hf0_ne (Ideal.mem_bot.mp hf0_mem)
    by_cases hc5 : c ≤ 5
    · exact h1 n K hc hc3 hc5 d hd hd2 hslow I htop hbot hI f hfd hfI hf
    · exact h2 n K hc (by omega) d hd hd2 hslow I htop hbot hI f hfd hfI hf

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1
