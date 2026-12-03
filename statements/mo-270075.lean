import Mathlib
/-! # Littlewood-Richardson sequences and Littlewood-Richardson coefficients
https://mathoverflow.net/questions/270075 -/
namespace OMA.S_mo_270075
open Finset
abbrev Shape (n : ℕ) := Fin n → ℕ
/-- Each column of the conjugate skew shape is stored as a set of entries, read in increasing order. -/
abbrev Filling (n r : ℕ) := Fin n → Finset (Fin r)
def height {n r} (a : Shape n) (T : Filling n r) (h : ℕ) (i : Fin n) := a i + ((T i).filter (fun x => x.val < h)).card
def bit {n r} (T : Filling n r) (h : Fin r) (i : Fin n) : ℕ := if h ∈ T i then 1 else 0
def tailSum {n} (v : Shape n) (k : Fin n) := ∑ i : Fin n, if k ≤ i then v i else 0
def weight {n} (b : Shape n) (h : ℕ) := (univ.filter (fun i => h < b i)).card
/-- Semistandardness via sublevel shapes, content via multiplicities, and the lattice condition via right-to-left column reading. Within each column the smaller letter occurs first, so testing column boundaries suffices. -/
def valid {n r} (a b l : Shape n) (T : Filling n r) : Prop := height a T r = l ∧ (∀ h ≤ r, Antitone (height a T h)) ∧ (∀ h, ∑ i, bit T h i = weight b h) ∧ ∀ (h j : Fin r), j.val = h.val + 1 → ∀ k, tailSum (bit T j) k ≤ tailSum (bit T h) k
/-- Tableau definition, using invariance under simultaneous conjugation. -/
noncomputable def coeff {n} (a b l : Shape n) (r : ℕ) : ℕ := by
 classical
 exact (univ.filter (valid (r := r) a b l)).card
def seq {n} (a b l : Shape n) (r : ℕ) := ∃ A : ℕ → Shape n, A 0 = a ∧ A r = l ∧ (∀ h ≤ r, Antitone (A h)) ∧ (∀ (h : Fin r) i, A h i ≤ A (h.val+1) i ∧ A (h.val+1) i ≤ A h i + 1) ∧ (∀ h : Fin r, ∑ i, (A (h.val+1) i - A h i) = weight b h) ∧ ∀ (h j : Fin r), j.val = h.val+1 → ∀ k, tailSum (fun i => A (j.val+1) i - A j i) k ≤ tailSum (fun i => A (h.val+1) i - A h i) k
theorem main : ∀ {n r} (a b l : Shape n), Antitone a → Antitone b → Antitone l → (∀ i, b i ≤ r) → (seq a b l r ↔ coeff a b l r ≠ 0) := by sorry
end OMA.S_mo_270075
