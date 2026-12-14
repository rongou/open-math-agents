import OMAReductions.R_oeis_a345079_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial

namespace A345079Certificate

noncomputable def poly : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * poly cs

def L1 : List ℤ := [-1, 1]

def L2 : List ℤ := [1, 1]

def L3 : List ℤ := [1, 1, 1]

def L4 : List ℤ := [1, 0, 1]

def L15 : List ℤ := [1, -1, 0, 1, -1, 1, 0, -1, 1]

def L30 : List ℤ := [1, 1, 0, -1, -1, -1, 0, 1, 1]

def L105 : List ℤ := [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]

def L330 : List ℤ := [1, -1, 1, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, -1, 2, -2, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2, 2, -2, 1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 2, -2, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2, 2, -1, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, 0, 1, -1, 1]

theorem phi1 : cyclotomic 1 ℤ = poly L1 := by
  rw [cyclotomic_one]
  simp [L1, poly] <;> ring

theorem phi2 : cyclotomic 2 ℤ = poly L2 := by
  rw [cyclotomic_two]
  simp [L2, poly] <;> ring

theorem phi3 : cyclotomic 3 ℤ = poly L3 := by
  rw [cyclotomic_three]
  simp [L3, poly] <;> ring

theorem phi4 : cyclotomic 4 ℤ = poly L4 := by
  have h := cyclotomic_expand_eq_cyclotomic (n := 2) (p := 2) (by decide) (by decide) ℤ
  change expand ℤ 2 (cyclotomic 2 ℤ) = cyclotomic 4 ℤ at h
  rw [← h, phi2]
  simp [poly, L2, L4, expand_X] <;> ring

private theorem fromFactor (n p : ℕ) (u v : List ℤ)
    (hp : p.Prime) (hd : ¬ p ∣ n) (hu : cyclotomic n ℤ = poly u)
    (hv : poly v * poly u = expand ℤ p (poly u)) :
    cyclotomic (n * p) ℤ = poly v := by
  apply mul_right_cancel₀ (cyclotomic_ne_zero n ℤ)
  rw [← cyclotomic_expand_eq_cyclotomic_mul hp hd ℤ, hu, hv]

set_option maxHeartbeats 4000000 in
theorem phi15 : cyclotomic 15 ℤ = poly L15 := by
  apply fromFactor 3 5 L3 L15 (by decide) (by decide) phi3
  simp [poly, L15, L3, expand_X] <;> ring

set_option maxHeartbeats 4000000 in
theorem phi30 : cyclotomic 30 ℤ = poly L30 := by
  apply fromFactor 15 2 L15 L30 (by decide) (by decide) phi15
  simp [poly, L30, L15, expand_X] <;> ring

set_option maxHeartbeats 4000000 in
theorem phi105 : cyclotomic 105 ℤ = poly L105 := by
  apply fromFactor 15 7 L15 L105 (by decide) (by decide) phi15
  simp [poly, L105, L15, expand_X] <;> ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem phi330 : cyclotomic 330 ℤ = poly L330 := by
  apply fromFactor 30 11 L30 L330 (by decide) (by decide) phi30
  simp [poly, L330, L30, expand_X] <;> ring

theorem coeff_poly (s : List ℤ) (i : ℕ) : (poly s).coeff i = s.getD i 0 := by
  induction s generalizing i with
  | nil => simp [poly]
  | cons c cs ih =>
    cases i with
    | zero => simp [poly, List.getD]
    | succ i =>
      rw [poly, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
      exact ih i

def spread (d : ℕ) (s : List ℤ) : ℤ :=
  (Finset.range (d+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun i => s.getD i 0) -
  (Finset.range (d+1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun i => s.getD i 0)

theorem spread_of_cyclotomic (n : ℕ) (s : List ℤ) (h : cyclotomic n ℤ = poly s) :
    OMA.S_oeis_a345079.a n = spread n.totient s := by
  unfold OMA.S_oeis_a345079.a spread
  simp only [natDegree_cyclotomic]
  simp only [h, coeff_poly]

end A345079Certificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
open A345079Certificate in
theorem OMA.solution : OMA.R_oeis_a345079_R1.H1 := by
  intro k hk
  interval_cases k
  · refine ⟨2, by decide, ?_⟩
    rw [spread_of_cyclotomic _ _ phi2]
    decide
  · refine ⟨4, by decide, ?_⟩
    rw [spread_of_cyclotomic _ _ phi4]
    decide
  · refine ⟨1, by decide, ?_⟩
    rw [spread_of_cyclotomic _ _ phi1]
    decide
  · refine ⟨105, by decide, ?_⟩
    rw [spread_of_cyclotomic _ _ phi105]
    decide
  · refine ⟨330, by decide, ?_⟩
    rw [spread_of_cyclotomic _ _ phi330]
    decide
