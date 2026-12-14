import OMAReductions.R_oeis_a359337_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a359337_R1_H2_R1
open Polynomial

/-- The odd subsequence has no valley between two larger coefficients. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let b : ℕ[X] := ∏ k ∈ Finset.range n,
      ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
    ∀ i j k : ℕ, i ≤ j → j ≤ k →
      min (b.coeff (2*i+1)) (b.coeff (2*k+1)) ≤ b.coeff (2*j+1)

/-- At one positive even mode the odd coefficients rise into and fall out of
its two neighboring positions. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let b : ℕ[X] := ∏ k ∈ Finset.range n,
      ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
    ∃ e : ℕ, 2 ≤ e ∧ 0 < b.coeff (2*e) ∧
      (∀ i : ℕ, b.coeff (2*i) ≤ b.coeff (2*e)) ∧
      b.coeff (2*(e-2)+1) < b.coeff (2*(e-1)+1) ∧
      b.coeff (2*(e+1)+1) < b.coeff (2*e+1)

private theorem neighbor_bounds (f : ℕ → ℕ) {e : ℕ} (he : 2 ≤ e)
    (hquasi : ∀ i j k : ℕ, i ≤ j → j ≤ k → min (f i) (f k) ≤ f j)
    (hleft : f (e-2) < f (e-1)) (hright : f (e+1) < f e) :
    ∀ j : ℕ, f j ≤ max (f (e-1)) (f e) := by
  intro j
  by_cases hj : j < e-1
  · have hh := hquasi j (e-2) (e-1) (by omega) (by omega)
    have hlt : f j < f (e-1) := by
      by_contra! hle
      rw [min_eq_right hle] at hh
      omega
    exact hlt.le.trans (le_max_left _ _)
  · by_cases hk : e < j
    · have hh := hquasi e (e+1) j (by omega) (by omega)
      have hlt : f j < f e := by
        by_contra! hle
        rw [min_eq_left hle] at hh
        omega
      exact hlt.le.trans (le_max_right _ _)
    · have hje : j = e-1 ∨ j = e := by omega
      rcases hje with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _

theorem main : H1 → H2 → OMA.R_oeis_a359337_R1.H2 := by
  intro quasi slopes n hn
  let b : ℕ[X] := ∏ k ∈ Finset.range n,
    ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
  let E (i : ℕ) := b.coeff (2*i)
  let O (i : ℕ) := b.coeff (2*i+1)
  have hq : ∀ i j k : ℕ, i ≤ j → j ≤ k → min (O i) (O k) ≤ O j := quasi n hn
  have hs : ∃ e : ℕ, 2 ≤ e ∧ 0 < E e ∧ (∀ i : ℕ, E i ≤ E e) ∧
      O (e-2) < O (e-1) ∧ O (e+1) < O e := slopes n hn
  obtain ⟨e, he, hepos, emax, sl, sr⟩ := hs
  have bnd := neighbor_bounds O he hq sl sr
  have lc : 0 < O (e-1) := by omega
  have rc : 0 < O e := by omega
  have even (i : ℕ) (h : i % 2 = 0) : b.coeff i ≤ E e := by
    have hi : i = 2*(i/2) := by omega
    calc
      b.coeff i = E (i/2) := congrArg (fun t => b.coeff t) hi
      _ ≤ E e := emax _
  have odd (i : ℕ) (h : i % 2 = 1) : b.coeff i ≤ max (O (e-1)) (O e) := by
    have hi : i = 2*(i/2)+1 := by omega
    calc
      b.coeff i = O (i/2) := congrArg (fun t => b.coeff t) hi
      _ ≤ _ := bnd _
  change ∃ m : ℕ, 0 < b.coeff m ∧ 0 < b.coeff (m+1) ∧
    (∀ i : ℕ, i % 2 = m % 2 → b.coeff i ≤ b.coeff m) ∧
    (∀ i : ℕ, i % 2 = (m+1) % 2 → b.coeff i ≤ b.coeff (m+1))
  by_cases h : O e ≤ O (e-1)
  · let m := 2*(e-1)+1
    have hm : m+1 = 2*e := by dsimp [m]; omega
    refine ⟨m, lc, ?_, ?_, ?_⟩
    · rw [hm]
      exact hepos
    · intro i hi
      have hio : i%2 = 1 := by dsimp [m] at hi; omega
      simpa only [max_eq_left h] using odd i hio
    · intro i hi
      rw [hm] at hi ⊢
      exact even i (by omega)
  · have h' : O (e-1) ≤ O e := by omega
    refine ⟨2*e, hepos, rc, ?_, ?_⟩
    · intro i hi
      exact even i (by omega)
    · intro i hi
      have hio : i%2 = 1 := by omega
      simpa only [max_eq_right h'] using odd i hio

end OMA.R_oeis_a359337_R1_H2_R1
