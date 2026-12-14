import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1
import Mathlib
/-!
# Six-element subset-average reduction

Normalize a six-element set by subtracting its minimum. A finite certificate
checks every normalized six-element set of diameter at most 30.
The 124 linear equalities each supply two distinct subsets with the same mean.
The two remaining hypotheses cover sizes 7 through 8 and 9 through 10.
-/

namespace SixGapCertificate

open scoped BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma compact_certificate :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ r ∈ Finset.Icc 3 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 2 r s t = true) ∧
  (∀ r ∈ Finset.Icc 4 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 3 r s t = true) ∧
  (∀ r ∈ Finset.Icc 5 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 4 r s t = true) ∧
  (∀ r ∈ Finset.Icc 6 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 5 r s t = true) ∧
  (∀ r ∈ Finset.Icc 7 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 6 r s t = true) ∧
  (∀ r ∈ Finset.Icc 8 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 7 r s t = true) ∧
  (∀ r ∈ Finset.Icc 9 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 8 r s t = true) ∧
  (∀ r ∈ Finset.Icc 10 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 9 r s t = true) ∧
  (∀ r ∈ Finset.Icc 11 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 10 r s t = true) ∧
  (∀ r ∈ Finset.Icc 12 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 11 r s t = true) ∧
  (∀ r ∈ Finset.Icc 13 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 12 r s t = true) ∧
  (∀ r ∈ Finset.Icc 14 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 13 r s t = true) ∧
  (∀ r ∈ Finset.Icc 15 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 14 r s t = true) ∧
  (∀ r ∈ Finset.Icc 16 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 15 r s t = true) ∧
  (∀ r ∈ Finset.Icc 17 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 16 r s t = true) ∧
  (∀ r ∈ Finset.Icc 18 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 17 r s t = true) ∧
  (∀ r ∈ Finset.Icc 19 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 18 r s t = true) ∧
  (∀ r ∈ Finset.Icc 20 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 19 r s t = true) ∧
  (∀ r ∈ Finset.Icc 21 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 20 r s t = true) ∧
  (∀ r ∈ Finset.Icc 22 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 21 r s t = true) ∧
  (∀ r ∈ Finset.Icc 23 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 22 r s t = true) ∧
  (∀ r ∈ Finset.Icc 24 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 23 r s t = true) ∧
  (∀ r ∈ Finset.Icc 25 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 24 r s t = true) ∧
  (∀ r ∈ Finset.Icc 26 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 25 r s t = true) ∧
  (∀ r ∈ Finset.Icc 27 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 26 r s t = true) ∧
  (∀ r ∈ Finset.Icc 28 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 1 27 r s t = true) ∧
  (∀ r ∈ Finset.Icc 4 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 3 r s t = true) ∧
  (∀ r ∈ Finset.Icc 5 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 4 r s t = true) ∧
  (∀ r ∈ Finset.Icc 6 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 5 r s t = true) ∧
  (∀ r ∈ Finset.Icc 7 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 6 r s t = true) ∧
  (∀ r ∈ Finset.Icc 8 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 7 r s t = true) ∧
  (∀ r ∈ Finset.Icc 9 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 8 r s t = true) ∧
  (∀ r ∈ Finset.Icc 10 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 9 r s t = true) ∧
  (∀ r ∈ Finset.Icc 11 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 10 r s t = true) ∧
  (∀ r ∈ Finset.Icc 12 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 11 r s t = true) ∧
  (∀ r ∈ Finset.Icc 13 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 12 r s t = true) ∧
  (∀ r ∈ Finset.Icc 14 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 13 r s t = true) ∧
  (∀ r ∈ Finset.Icc 15 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 14 r s t = true) ∧
  (∀ r ∈ Finset.Icc 16 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 15 r s t = true) ∧
  (∀ r ∈ Finset.Icc 17 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 16 r s t = true) ∧
  (∀ r ∈ Finset.Icc 18 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 17 r s t = true) ∧
  (∀ r ∈ Finset.Icc 19 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 18 r s t = true) ∧
  (∀ r ∈ Finset.Icc 20 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 19 r s t = true) ∧
  (∀ r ∈ Finset.Icc 21 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 20 r s t = true) ∧
  (∀ r ∈ Finset.Icc 22 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 21 r s t = true) ∧
  (∀ r ∈ Finset.Icc 23 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 22 r s t = true) ∧
  (∀ r ∈ Finset.Icc 24 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 23 r s t = true) ∧
  (∀ r ∈ Finset.Icc 25 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 24 r s t = true) ∧
  (∀ r ∈ Finset.Icc 26 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 25 r s t = true) ∧
  (∀ r ∈ Finset.Icc 27 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 26 r s t = true) ∧
  (∀ r ∈ Finset.Icc 28 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 2 27 r s t = true) ∧
  (∀ p q r s t : ℕ, f p q r s t = true →
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
    ∃ u v : Finset (Fin 6), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro p q r s t h
    simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · refine ⟨{1}, {0, 2}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {2, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{4}, {3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3, 4}, {2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {1, 3}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2}, {0, 3}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {1, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {0, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 4}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 5}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2}, {0, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {0, 3}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 3, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1}, {0, 3}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {1, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {1, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{4}, {2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 5}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 4}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 5}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {0, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 5}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1}, {0, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{4}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 5}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3, 4}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 4}, {1, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 1, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 5}, {2, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 4}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 3}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 5}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3, 4}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 5}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 1, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 2, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 4}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 4}, {1, 3, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 3}, {0, 1, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 3}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 5}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2, 5}, {1, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 1, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 1, 2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3, 4}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{2}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 1, 2, 3}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 4}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 2, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{3, 4}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 3, 4}, {1, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 2, 3, 4}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{0, 2, 3, 4}, {0, 1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 3, 5}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega
    · refine ⟨{1, 2, 3, 5}, {0, 1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
      simp [Finset.sum_insert, Finset.card_insert_of_notMem]
      omega



lemma finite_collision_one : ∀ q ∈ Finset.Icc 2 27, ∀ r ∈ Finset.Icc (q + 1) 28,
    ∀ s ∈ Finset.Icc (r + 1) 29, ∀ t ∈ Finset.Icc (s + 1) 30,
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then 1 else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
    ∃ u v : Finset (Fin 6), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card := by
  have hc := compact_certificate
  dsimp only at hc
  rcases hc with ⟨c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sound⟩
  intro q hq r hr s hs t ht
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hlo, hhi⟩ := hq
  interval_cases q
  · exact sound 1 2 r s t (c2 r hr s hs t ht)
  · exact sound 1 3 r s t (c3 r hr s hs t ht)
  · exact sound 1 4 r s t (c4 r hr s hs t ht)
  · exact sound 1 5 r s t (c5 r hr s hs t ht)
  · exact sound 1 6 r s t (c6 r hr s hs t ht)
  · exact sound 1 7 r s t (c7 r hr s hs t ht)
  · exact sound 1 8 r s t (c8 r hr s hs t ht)
  · exact sound 1 9 r s t (c9 r hr s hs t ht)
  · exact sound 1 10 r s t (c10 r hr s hs t ht)
  · exact sound 1 11 r s t (c11 r hr s hs t ht)
  · exact sound 1 12 r s t (c12 r hr s hs t ht)
  · exact sound 1 13 r s t (c13 r hr s hs t ht)
  · exact sound 1 14 r s t (c14 r hr s hs t ht)
  · exact sound 1 15 r s t (c15 r hr s hs t ht)
  · exact sound 1 16 r s t (c16 r hr s hs t ht)
  · exact sound 1 17 r s t (c17 r hr s hs t ht)
  · exact sound 1 18 r s t (c18 r hr s hs t ht)
  · exact sound 1 19 r s t (c19 r hr s hs t ht)
  · exact sound 1 20 r s t (c20 r hr s hs t ht)
  · exact sound 1 21 r s t (c21 r hr s hs t ht)
  · exact sound 1 22 r s t (c22 r hr s hs t ht)
  · exact sound 1 23 r s t (c23 r hr s hs t ht)
  · exact sound 1 24 r s t (c24 r hr s hs t ht)
  · exact sound 1 25 r s t (c25 r hr s hs t ht)
  · exact sound 1 26 r s t (c26 r hr s hs t ht)
  · exact sound 1 27 r s t (c27 r hr s hs t ht)

open OMA.S_oeis_a259544

/-- Exclude a six-element set of diameter at most 30 when its first two
positive gap from its minimum is 1. -/
theorem six_set_first_gap_one (S : Finset ℕ) (hcard : S.card = 6)
    (hdiam : (S.orderEmbOfFin hcard) 5 ≤ (S.orderEmbOfFin hcard) 0 + 30)
    (hgap1 : (S.orderEmbOfFin hcard) 1 = (S.orderEmbOfFin hcard) 0 + 1)
    :
    ¬ hasDistinctMeans S := by
  intro hmeans
  let e := S.orderEmbOfFin hcard
  let v : Fin 6 → ℕ := e
  have hmem (i : Fin 6) : v i ∈ S := S.orderEmbOfFin_mem hcard i
  have h01 : v 0 < v 1 := e.strictMono (by decide)
  have h12 : v 1 < v 2 := e.strictMono (by decide)
  have h23 : v 2 < v 3 := e.strictMono (by decide)
  have h34 : v 3 < v 4 := e.strictMono (by decide)
  have h45 : v 4 < v 5 := e.strictMono (by decide)
  have hhi : v 5 ≤ v 0 + 30 := hdiam
  let q := v 2 - v 0
  let r := v 3 - v 0
  let s := v 4 - v 0
  let t := v 5 - v 0
  have hg1 : v 1 = v 0 + 1 := hgap1
  have bounds : q ∈ Finset.Icc 2 27 ∧ r ∈ Finset.Icc (q + 1) 28 ∧ s ∈ Finset.Icc (r + 1) 29 ∧
      t ∈ Finset.Icc (s + 1) 30 := by
    simp only [Finset.mem_Icc, q, r, s, t]
    omega
  obtain ⟨u, w, hu, hw, hne, heq⟩ :=
    finite_collision_one q bounds.1 r bounds.2.1 s bounds.2.2.1 t bounds.2.2.2
  let z : Fin 6 → ℕ := fun i =>
    if i = 0 then 0 else if i = 1 then 1 else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
  change (∑ i ∈ u, z i) * w.card = (∑ i ∈ w, z i) * u.card at heq
  have hz (i : Fin 6) : v i = v 0 + z i := by
    fin_cases i <;> simp [z, q, r, s, t] <;> omega
  have hset (a : Finset (Fin 6)) : a.map e.toEmbedding ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hmem i
  have hsum (a : Finset (Fin 6)) :
      (∑ x ∈ a.map e.toEmbedding, x) = a.card * v 0 + ∑ i ∈ a, z i := by
    rw [Finset.sum_map]
    change (∑ i ∈ a, v i) = _
    calc
      _ = ∑ i ∈ a, (v 0 + z i) := Finset.sum_congr rfl (fun i _ => hz i)
      _ = _ := by simp [Finset.sum_add_distrib]
  apply hne
  apply Finset.map_injective e.toEmbedding
  apply hmeans (u.map e.toEmbedding) (w.map e.toEmbedding) (hset u) (hset w)
    (Finset.map_nonempty.mpr hu) (Finset.map_nonempty.mpr hw)
  rw [hsum, hsum, Finset.card_map, Finset.card_map, Nat.add_mul, Nat.add_mul, heq]
  have hbase : u.card * v 0 * w.card = w.card * v 0 * u.card := by ac_rfl
  rw [hbase]



lemma finite_collision_two : ∀ q ∈ Finset.Icc 3 27, ∀ r ∈ Finset.Icc (q + 1) 28,
    ∀ s ∈ Finset.Icc (r + 1) 29, ∀ t ∈ Finset.Icc (s + 1) 30,
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then 2 else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
    ∃ u v : Finset (Fin 6), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card := by
  have hc := compact_certificate
  dsimp only at hc
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, sound⟩
  intro q hq r hr s hs t ht
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hlo, hhi⟩ := hq
  interval_cases q
  · exact sound 2 3 r s t (d3 r hr s hs t ht)
  · exact sound 2 4 r s t (d4 r hr s hs t ht)
  · exact sound 2 5 r s t (d5 r hr s hs t ht)
  · exact sound 2 6 r s t (d6 r hr s hs t ht)
  · exact sound 2 7 r s t (d7 r hr s hs t ht)
  · exact sound 2 8 r s t (d8 r hr s hs t ht)
  · exact sound 2 9 r s t (d9 r hr s hs t ht)
  · exact sound 2 10 r s t (d10 r hr s hs t ht)
  · exact sound 2 11 r s t (d11 r hr s hs t ht)
  · exact sound 2 12 r s t (d12 r hr s hs t ht)
  · exact sound 2 13 r s t (d13 r hr s hs t ht)
  · exact sound 2 14 r s t (d14 r hr s hs t ht)
  · exact sound 2 15 r s t (d15 r hr s hs t ht)
  · exact sound 2 16 r s t (d16 r hr s hs t ht)
  · exact sound 2 17 r s t (d17 r hr s hs t ht)
  · exact sound 2 18 r s t (d18 r hr s hs t ht)
  · exact sound 2 19 r s t (d19 r hr s hs t ht)
  · exact sound 2 20 r s t (d20 r hr s hs t ht)
  · exact sound 2 21 r s t (d21 r hr s hs t ht)
  · exact sound 2 22 r s t (d22 r hr s hs t ht)
  · exact sound 2 23 r s t (d23 r hr s hs t ht)
  · exact sound 2 24 r s t (d24 r hr s hs t ht)
  · exact sound 2 25 r s t (d25 r hr s hs t ht)
  · exact sound 2 26 r s t (d26 r hr s hs t ht)
  · exact sound 2 27 r s t (d27 r hr s hs t ht)

/-- Exclude a six-element set of diameter at most 30 when its first two
positive gap from its minimum is 2. -/
theorem six_set_first_gap_two (S : Finset ℕ) (hcard : S.card = 6)
    (hdiam : (S.orderEmbOfFin hcard) 5 ≤ (S.orderEmbOfFin hcard) 0 + 30)
    (hgap1 : (S.orderEmbOfFin hcard) 1 = (S.orderEmbOfFin hcard) 0 + 2)
    :
    ¬ hasDistinctMeans S := by
  intro hmeans
  let e := S.orderEmbOfFin hcard
  let v : Fin 6 → ℕ := e
  have hmem (i : Fin 6) : v i ∈ S := S.orderEmbOfFin_mem hcard i
  have h01 : v 0 < v 1 := e.strictMono (by decide)
  have h12 : v 1 < v 2 := e.strictMono (by decide)
  have h23 : v 2 < v 3 := e.strictMono (by decide)
  have h34 : v 3 < v 4 := e.strictMono (by decide)
  have h45 : v 4 < v 5 := e.strictMono (by decide)
  have hhi : v 5 ≤ v 0 + 30 := hdiam
  let q := v 2 - v 0
  let r := v 3 - v 0
  let s := v 4 - v 0
  let t := v 5 - v 0
  have hg1 : v 1 = v 0 + 2 := hgap1
  have bounds : q ∈ Finset.Icc 3 27 ∧ r ∈ Finset.Icc (q + 1) 28 ∧ s ∈ Finset.Icc (r + 1) 29 ∧
      t ∈ Finset.Icc (s + 1) 30 := by
    simp only [Finset.mem_Icc, q, r, s, t]
    omega
  obtain ⟨u, w, hu, hw, hne, heq⟩ :=
    finite_collision_two q bounds.1 r bounds.2.1 s bounds.2.2.1 t bounds.2.2.2
  let z : Fin 6 → ℕ := fun i =>
    if i = 0 then 0 else if i = 1 then 2 else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
  change (∑ i ∈ u, z i) * w.card = (∑ i ∈ w, z i) * u.card at heq
  have hz (i : Fin 6) : v i = v 0 + z i := by
    fin_cases i <;> simp [z, q, r, s, t] <;> omega
  have hset (a : Finset (Fin 6)) : a.map e.toEmbedding ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hmem i
  have hsum (a : Finset (Fin 6)) :
      (∑ x ∈ a.map e.toEmbedding, x) = a.card * v 0 + ∑ i ∈ a, z i := by
    rw [Finset.sum_map]
    change (∑ i ∈ a, v i) = _
    calc
      _ = ∑ i ∈ a, (v 0 + z i) := Finset.sum_congr rfl (fun i _ => hz i)
      _ = _ := by simp [Finset.sum_add_distrib]
  apply hne
  apply Finset.map_injective e.toEmbedding
  apply hmeans (u.map e.toEmbedding) (w.map e.toEmbedding) (hset u) (hset w)
    (Finset.map_nonempty.mpr hu) (Finset.map_nonempty.mpr hw)
  rw [hsum, hsum, Finset.card_map, Finset.card_map, Nat.add_mul, Nat.add_mul, heq]
  have hbase : u.card * v 0 * w.card = w.card * v 0 * u.card := by ac_rfl
  rw [hbase]


lemma means_iff (s : Finset ℕ) : hasDistinctMeans s ↔
      ∀ u ∈ s.powerset.filter (fun t => t.Nonempty),
        ∀ v ∈ s.powerset.filter (fun t => t.Nonempty),
          (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  constructor
  · intro h u hu v hv heq
    exact h u v (by simpa using (Finset.mem_filter.mp hu).1)
      (by simpa using (Finset.mem_filter.mp hv).1)
      (by simpa using (Finset.mem_filter.mp hu).2)
      (by simpa using (Finset.mem_filter.mp hv).2) heq
  · intro h u v hu hv hu0 hv0 heq
    exact h u (by simp [hu, hu0]) v (by simp [hv, hv0]) heq


set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma six_witness_1 : ∀ u ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powersetCard 1,
    ∀ v ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma six_witness_2 : ∀ u ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powersetCard 2,
    ∀ v ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma six_witness_3 : ∀ u ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powersetCard 3,
    ∀ v ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma six_witness_4 : ∀ u ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powersetCard 4,
    ∀ v ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma six_witness_5 : ∀ u ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powersetCard 5,
    ∀ v ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma six_witness_6 : ∀ u ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powersetCard 6,
    ∀ v ∈ ({1, 2, 4, 8, 16, 32} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel

lemma witness_six : hasDistinctMeans ({1, 2, 4, 8, 16, 32} : Finset ℕ) := by
  rw [means_iff]
  intro u hu v hv heq
  have hus : u ⊆ ({1, 2, 4, 8, 16, 32} : Finset ℕ) := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
  have hup : 1 ≤ u.card := Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
  have hub : u.card ≤ 6 := by
    have := Finset.card_le_card hus
    norm_num at this
    exact this
  have cases : u.card = 1 ∨ u.card = 2 ∨ u.card = 3 ∨ u.card = 4 ∨ u.card = 5 ∨ u.card = 6 := by omega
  rcases cases with h | h | h | h | h | h
  · exact six_witness_1 u (Finset.mem_powersetCard.mpr ⟨hus, h⟩) v hv heq
  · exact six_witness_2 u (Finset.mem_powersetCard.mpr ⟨hus, h⟩) v hv heq
  · exact six_witness_3 u (Finset.mem_powersetCard.mpr ⟨hus, h⟩) v hv heq
  · exact six_witness_4 u (Finset.mem_powersetCard.mpr ⟨hus, h⟩) v hv heq
  · exact six_witness_5 u (Finset.mem_powersetCard.mpr ⟨hus, h⟩) v hv heq
  · exact six_witness_6 u (Finset.mem_powersetCard.mpr ⟨hus, h⟩) v hv heq



lemma bool_sound (p q r s t : ℕ)
    (h : (fun (p q r s t : ℕ) =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
) p q r s t = true) :
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
    ∃ u v : Finset (Fin 6), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card := by
  have hc := compact_certificate
  dsimp only at hc
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sound⟩
  exact sound p q r s t h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_3_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 4 5, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 6 7, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 8 9, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 10 11, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 12 13, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 14 15, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 16 17, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 18 19, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 3 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_4_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 5 6, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 7 8, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 9 10, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 11 12, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 13 14, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 15 16, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 17 18, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 19 20, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 4 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_5_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 6 7, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 8 9, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 10 11, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 12 13, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 14 15, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 16 17, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 18 19, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 5 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_6_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 7 8, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 9 10, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 11 12, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 13 14, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 15 16, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 17 18, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 19 20, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 6 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_7_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 8 9, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 10 11, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 12 13, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 14 15, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 16 17, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 18 19, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 7 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_8_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 9 10, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 11 12, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 13 14, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 15 16, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 17 18, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 19 20, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 8 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_9_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 10 11, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 12 13, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 14 15, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 16 17, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 18 19, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 9 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_10_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 11 12, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 13 14, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 15 16, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 17 18, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 19 20, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 10 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_11_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 12 13, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 11 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 14 15, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 11 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 16 17, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 11 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 18 19, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 11 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 11 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 11 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 11 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 11 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_12_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 13 14, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 12 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 15 16, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 12 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 17 18, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 12 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 19 20, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 12 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 12 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 12 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 12 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 12 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_13_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 14 15, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 13 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 16 17, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 13 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 18 19, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 13 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 13 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 13 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 13 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 13 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_14_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 15 16, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 14 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 17 18, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 14 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 19 20, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 14 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 14 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 14 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 14 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 14 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_15_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 16 17, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 15 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 18 19, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 15 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 15 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 15 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 15 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 15 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_16_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 17 18, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 16 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 19 20, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 16 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 16 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 16 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 16 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 16 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_17_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 18 19, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 17 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 17 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 17 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 17 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 17 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_18_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 19 20, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 18 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 18 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 18 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 18 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 18 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_19_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 20 21, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 19 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 19 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 19 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 19 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_20_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 21 22, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 20 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 20 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 20 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 20 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_21_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 22 23, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 21 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 21 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 21 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_22_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 23 24, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 22 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 22 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 22 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_23_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 24 25, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 23 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 23 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_24_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 25 26, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 24 q r s t = true) ∧
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 24 q r s t = true) := by
  dsimp only
  refine ⟨?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_25_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 26 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 25 q r s t = true) := by
  dsimp only
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma gap_26_blocks :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s t =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
  (∀ q ∈ Finset.Icc 27 27, ∀ r ∈ Finset.Icc (q+1) 28, ∀ s ∈ Finset.Icc (r+1) 29, ∀ t ∈ Finset.Icc (s+1) 30, f 26 q r s t = true) := by
  dsimp only
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem six_bool_rest : ∀ p ∈ Finset.Icc 3 26, ∀ q ∈ Finset.Icc (p + 1) 27,
    ∀ r ∈ Finset.Icc (q + 1) 28, ∀ s ∈ Finset.Icc (r + 1) 29,
    ∀ t ∈ Finset.Icc (s + 1) 30, (fun (p q r s t : ℕ) =>
  (2 * p == q) ||
  (2 * r == q + s) ||
  (2 * s == r + t) ||
  (2 * r + 2 * s == 2 * q + 2 * t) ||
  (2 * q == p + r) ||
  (2 * p + 2 * q == 2 * r) ||
  (2 * p + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * p + 2 * s == 2 * t) ||
  (2 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * q == s) ||
  (2 * q + 2 * r == 2 * t) ||
  (4 * q + 2 * s == 2 * r + 2 * t) ||
  (2 * r == p + t) ||
  (2 * p + 4 * r == 2 * q + 2 * t) ||
  (4 * s == 2 * p + 2 * q + 2 * t) ||
  (4 * p + 2 * t == 2 * r + 2 * s) ||
  (2 * q + 2 * r == 2 * s) ||
  (2 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * p + 2 * r == 2 * t) ||
  (2 * q + 2 * s == 2 * t) ||
  (2 * p + 2 * q == 2 * s) ||
  (2 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * q == r) ||
  (2 * r == q + t) ||
  (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
  (2 * p == r) ||
  (2 * r == p + s) ||
  (4 * r == 2 * p + 2 * q + 2 * s) ||
  (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
  (2 * q == p + s) ||
  (2 * s == q + t) ||
  (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * r) ||
  (4 * p + 2 * t == 2 * q + 2 * s) ||
  (2 * p + 4 * r == 2 * q + 2 * s) ||
  (4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * p + 2 * r == 2 * q + 2 * s) ||
  (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
  (2 * p + 4 * s == 2 * r + 2 * t) ||
  (4 * p + 2 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q == 2 * t) ||
  (2 * r + 2 * s == 2 * t) ||
  (2 * q == t) ||
  (2 * r == t) ||
  (2 * q == p + t) ||
  (2 * r == s) ||
  (4 * s == 2 * q + 2 * r + 2 * t) ||
  (4 * p + 2 * t == 2 * q + 2 * r) ||
  (2 * p == s) ||
  (2 * s == p + t) ||
  (4 * r == 2 * p + 2 * q + 2 * t) ||
  (4 * q + 2 * t == 2 * r + 2 * s) ||
  (2 * p + 4 * q == 2 * r + 2 * s) ||
  (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
  (2 * s == 2 * p + 2 * q + 2 * r) ||
  (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
  (4 * q + 2 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 4 * s) ||
  (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * t) ||
  (2 * q + 4 * r == 2 * s + 2 * t) ||
  (2 * q + 4 * r == 2 * p + 2 * t) ||
  (4 * q + 2 * r == 2 * s + 2 * t) ||
  (2 * p + 4 * r == 2 * s + 2 * t) ||
  (4 * q + 2 * s == 2 * p + 2 * t) ||
  (2 * p + 2 * q + 2 * r == 3 * s) ||
  (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * r) ||
  (4 * p + 2 * r == 2 * q + 2 * t) ||
  (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
  (2 * t == 2 * p + 2 * q + 2 * s) ||
  (2 * p == t) ||
  (2 * p + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * t) ||
  (2 * q + 4 * s == 2 * r + 2 * t) ||
  (2 * s == t) ||
  (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
  (2 * p + 4 * s == 2 * q + 2 * t) ||
  (4 * p + 2 * s == 2 * r + 2 * t) ||
  (3 * p + 3 * r == 2 * q + 2 * s) ||
  (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 3 * t) ||
  (2 * p + 2 * r + 2 * s == 3 * t) ||
  (s == 2 * p + 2 * r) ||
  (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
  (2 * q + 2 * s == p + 3 * t) ||
  (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
  (4 * q == p + r + t) ||
  (4 * q == p + s + t) ||
  (3 * r == 2 * p + 2 * s) ||
  (2 * q + 4 * r == 2 * p + 2 * s) ||
  (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
  (2 * t == 2 * p + 2 * r + 2 * s) ||
  (3 * q + t == 2 * p + 2 * s) ||
  (3 * q == r + t) ||
  (2 * p + 4 * q == 2 * s + 2 * t) ||
  (3 * r == q + t) ||
  (4 * r == p + s + t) ||
  (p + 4 * r == 3 * q + 3 * s) ||
  (p + 3 * s == 2 * q + 2 * t) ||
  (2 * p + 2 * q + 2 * s == 4 * t) ||
  (4 * r + 2 * s == 2 * p + 2 * t) ||
  (2 * r + 2 * s == p + 3 * t) ||
  (3 * q == p + t) ||
  (3 * q == p + r + t) ||
  (2 * p + 4 * q == 2 * r + 2 * t) ||
  (3 * r == q + s) ||
  (2 * p + 2 * q + 2 * r == 3 * t) ||
  (3 * q + 3 * r == p + 4 * t) ||
  (3 * s == 2 * q + 2 * t) ||
  (3 * p + s == 2 * r) ||
  (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
  (4 * r + 2 * s == 2 * q + 2 * t) ||
  (r + s == 3 * p + 3 * q) ||
  (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
  (5 * q + r + s == 4 * p + 4 * t) ||
  (3 * p + 3 * q + 3 * r == 4 * s + t) ||
  (p + q + 5 * r + t == 4 * s)
) p q r s t = true := by
  intro p hp q hq r hr s hs t ht
  simp only [Finset.mem_Icc] at hp hq
  obtain ⟨hplo, hphi⟩ := hp
  obtain ⟨hqlo, hqhi⟩ := hq
  interval_cases p
  · have hb := gap_3_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
    interval_cases q
    · exact b0 4 (by decide) r hr s hs t ht
    · exact b0 5 (by decide) r hr s hs t ht
    · exact b1 6 (by decide) r hr s hs t ht
    · exact b1 7 (by decide) r hr s hs t ht
    · exact b2 8 (by decide) r hr s hs t ht
    · exact b2 9 (by decide) r hr s hs t ht
    · exact b3 10 (by decide) r hr s hs t ht
    · exact b3 11 (by decide) r hr s hs t ht
    · exact b4 12 (by decide) r hr s hs t ht
    · exact b4 13 (by decide) r hr s hs t ht
    · exact b5 14 (by decide) r hr s hs t ht
    · exact b5 15 (by decide) r hr s hs t ht
    · exact b6 16 (by decide) r hr s hs t ht
    · exact b6 17 (by decide) r hr s hs t ht
    · exact b7 18 (by decide) r hr s hs t ht
    · exact b7 19 (by decide) r hr s hs t ht
    · exact b8 20 (by decide) r hr s hs t ht
    · exact b8 21 (by decide) r hr s hs t ht
    · exact b9 22 (by decide) r hr s hs t ht
    · exact b9 23 (by decide) r hr s hs t ht
    · exact b10 24 (by decide) r hr s hs t ht
    · exact b10 25 (by decide) r hr s hs t ht
    · exact b11 26 (by decide) r hr s hs t ht
    · exact b11 27 (by decide) r hr s hs t ht
  · have hb := gap_4_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
    interval_cases q
    · exact b0 5 (by decide) r hr s hs t ht
    · exact b0 6 (by decide) r hr s hs t ht
    · exact b1 7 (by decide) r hr s hs t ht
    · exact b1 8 (by decide) r hr s hs t ht
    · exact b2 9 (by decide) r hr s hs t ht
    · exact b2 10 (by decide) r hr s hs t ht
    · exact b3 11 (by decide) r hr s hs t ht
    · exact b3 12 (by decide) r hr s hs t ht
    · exact b4 13 (by decide) r hr s hs t ht
    · exact b4 14 (by decide) r hr s hs t ht
    · exact b5 15 (by decide) r hr s hs t ht
    · exact b5 16 (by decide) r hr s hs t ht
    · exact b6 17 (by decide) r hr s hs t ht
    · exact b6 18 (by decide) r hr s hs t ht
    · exact b7 19 (by decide) r hr s hs t ht
    · exact b7 20 (by decide) r hr s hs t ht
    · exact b8 21 (by decide) r hr s hs t ht
    · exact b8 22 (by decide) r hr s hs t ht
    · exact b9 23 (by decide) r hr s hs t ht
    · exact b9 24 (by decide) r hr s hs t ht
    · exact b10 25 (by decide) r hr s hs t ht
    · exact b10 26 (by decide) r hr s hs t ht
    · exact b11 27 (by decide) r hr s hs t ht
  · have hb := gap_5_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
    interval_cases q
    · exact b0 6 (by decide) r hr s hs t ht
    · exact b0 7 (by decide) r hr s hs t ht
    · exact b1 8 (by decide) r hr s hs t ht
    · exact b1 9 (by decide) r hr s hs t ht
    · exact b2 10 (by decide) r hr s hs t ht
    · exact b2 11 (by decide) r hr s hs t ht
    · exact b3 12 (by decide) r hr s hs t ht
    · exact b3 13 (by decide) r hr s hs t ht
    · exact b4 14 (by decide) r hr s hs t ht
    · exact b4 15 (by decide) r hr s hs t ht
    · exact b5 16 (by decide) r hr s hs t ht
    · exact b5 17 (by decide) r hr s hs t ht
    · exact b6 18 (by decide) r hr s hs t ht
    · exact b6 19 (by decide) r hr s hs t ht
    · exact b7 20 (by decide) r hr s hs t ht
    · exact b7 21 (by decide) r hr s hs t ht
    · exact b8 22 (by decide) r hr s hs t ht
    · exact b8 23 (by decide) r hr s hs t ht
    · exact b9 24 (by decide) r hr s hs t ht
    · exact b9 25 (by decide) r hr s hs t ht
    · exact b10 26 (by decide) r hr s hs t ht
    · exact b10 27 (by decide) r hr s hs t ht
  · have hb := gap_6_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
    interval_cases q
    · exact b0 7 (by decide) r hr s hs t ht
    · exact b0 8 (by decide) r hr s hs t ht
    · exact b1 9 (by decide) r hr s hs t ht
    · exact b1 10 (by decide) r hr s hs t ht
    · exact b2 11 (by decide) r hr s hs t ht
    · exact b2 12 (by decide) r hr s hs t ht
    · exact b3 13 (by decide) r hr s hs t ht
    · exact b3 14 (by decide) r hr s hs t ht
    · exact b4 15 (by decide) r hr s hs t ht
    · exact b4 16 (by decide) r hr s hs t ht
    · exact b5 17 (by decide) r hr s hs t ht
    · exact b5 18 (by decide) r hr s hs t ht
    · exact b6 19 (by decide) r hr s hs t ht
    · exact b6 20 (by decide) r hr s hs t ht
    · exact b7 21 (by decide) r hr s hs t ht
    · exact b7 22 (by decide) r hr s hs t ht
    · exact b8 23 (by decide) r hr s hs t ht
    · exact b8 24 (by decide) r hr s hs t ht
    · exact b9 25 (by decide) r hr s hs t ht
    · exact b9 26 (by decide) r hr s hs t ht
    · exact b10 27 (by decide) r hr s hs t ht
  · have hb := gap_7_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    interval_cases q
    · exact b0 8 (by decide) r hr s hs t ht
    · exact b0 9 (by decide) r hr s hs t ht
    · exact b1 10 (by decide) r hr s hs t ht
    · exact b1 11 (by decide) r hr s hs t ht
    · exact b2 12 (by decide) r hr s hs t ht
    · exact b2 13 (by decide) r hr s hs t ht
    · exact b3 14 (by decide) r hr s hs t ht
    · exact b3 15 (by decide) r hr s hs t ht
    · exact b4 16 (by decide) r hr s hs t ht
    · exact b4 17 (by decide) r hr s hs t ht
    · exact b5 18 (by decide) r hr s hs t ht
    · exact b5 19 (by decide) r hr s hs t ht
    · exact b6 20 (by decide) r hr s hs t ht
    · exact b6 21 (by decide) r hr s hs t ht
    · exact b7 22 (by decide) r hr s hs t ht
    · exact b7 23 (by decide) r hr s hs t ht
    · exact b8 24 (by decide) r hr s hs t ht
    · exact b8 25 (by decide) r hr s hs t ht
    · exact b9 26 (by decide) r hr s hs t ht
    · exact b9 27 (by decide) r hr s hs t ht
  · have hb := gap_8_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    interval_cases q
    · exact b0 9 (by decide) r hr s hs t ht
    · exact b0 10 (by decide) r hr s hs t ht
    · exact b1 11 (by decide) r hr s hs t ht
    · exact b1 12 (by decide) r hr s hs t ht
    · exact b2 13 (by decide) r hr s hs t ht
    · exact b2 14 (by decide) r hr s hs t ht
    · exact b3 15 (by decide) r hr s hs t ht
    · exact b3 16 (by decide) r hr s hs t ht
    · exact b4 17 (by decide) r hr s hs t ht
    · exact b4 18 (by decide) r hr s hs t ht
    · exact b5 19 (by decide) r hr s hs t ht
    · exact b5 20 (by decide) r hr s hs t ht
    · exact b6 21 (by decide) r hr s hs t ht
    · exact b6 22 (by decide) r hr s hs t ht
    · exact b7 23 (by decide) r hr s hs t ht
    · exact b7 24 (by decide) r hr s hs t ht
    · exact b8 25 (by decide) r hr s hs t ht
    · exact b8 26 (by decide) r hr s hs t ht
    · exact b9 27 (by decide) r hr s hs t ht
  · have hb := gap_9_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    interval_cases q
    · exact b0 10 (by decide) r hr s hs t ht
    · exact b0 11 (by decide) r hr s hs t ht
    · exact b1 12 (by decide) r hr s hs t ht
    · exact b1 13 (by decide) r hr s hs t ht
    · exact b2 14 (by decide) r hr s hs t ht
    · exact b2 15 (by decide) r hr s hs t ht
    · exact b3 16 (by decide) r hr s hs t ht
    · exact b3 17 (by decide) r hr s hs t ht
    · exact b4 18 (by decide) r hr s hs t ht
    · exact b4 19 (by decide) r hr s hs t ht
    · exact b5 20 (by decide) r hr s hs t ht
    · exact b5 21 (by decide) r hr s hs t ht
    · exact b6 22 (by decide) r hr s hs t ht
    · exact b6 23 (by decide) r hr s hs t ht
    · exact b7 24 (by decide) r hr s hs t ht
    · exact b7 25 (by decide) r hr s hs t ht
    · exact b8 26 (by decide) r hr s hs t ht
    · exact b8 27 (by decide) r hr s hs t ht
  · have hb := gap_10_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    interval_cases q
    · exact b0 11 (by decide) r hr s hs t ht
    · exact b0 12 (by decide) r hr s hs t ht
    · exact b1 13 (by decide) r hr s hs t ht
    · exact b1 14 (by decide) r hr s hs t ht
    · exact b2 15 (by decide) r hr s hs t ht
    · exact b2 16 (by decide) r hr s hs t ht
    · exact b3 17 (by decide) r hr s hs t ht
    · exact b3 18 (by decide) r hr s hs t ht
    · exact b4 19 (by decide) r hr s hs t ht
    · exact b4 20 (by decide) r hr s hs t ht
    · exact b5 21 (by decide) r hr s hs t ht
    · exact b5 22 (by decide) r hr s hs t ht
    · exact b6 23 (by decide) r hr s hs t ht
    · exact b6 24 (by decide) r hr s hs t ht
    · exact b7 25 (by decide) r hr s hs t ht
    · exact b7 26 (by decide) r hr s hs t ht
    · exact b8 27 (by decide) r hr s hs t ht
  · have hb := gap_11_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    interval_cases q
    · exact b0 12 (by decide) r hr s hs t ht
    · exact b0 13 (by decide) r hr s hs t ht
    · exact b1 14 (by decide) r hr s hs t ht
    · exact b1 15 (by decide) r hr s hs t ht
    · exact b2 16 (by decide) r hr s hs t ht
    · exact b2 17 (by decide) r hr s hs t ht
    · exact b3 18 (by decide) r hr s hs t ht
    · exact b3 19 (by decide) r hr s hs t ht
    · exact b4 20 (by decide) r hr s hs t ht
    · exact b4 21 (by decide) r hr s hs t ht
    · exact b5 22 (by decide) r hr s hs t ht
    · exact b5 23 (by decide) r hr s hs t ht
    · exact b6 24 (by decide) r hr s hs t ht
    · exact b6 25 (by decide) r hr s hs t ht
    · exact b7 26 (by decide) r hr s hs t ht
    · exact b7 27 (by decide) r hr s hs t ht
  · have hb := gap_12_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    interval_cases q
    · exact b0 13 (by decide) r hr s hs t ht
    · exact b0 14 (by decide) r hr s hs t ht
    · exact b1 15 (by decide) r hr s hs t ht
    · exact b1 16 (by decide) r hr s hs t ht
    · exact b2 17 (by decide) r hr s hs t ht
    · exact b2 18 (by decide) r hr s hs t ht
    · exact b3 19 (by decide) r hr s hs t ht
    · exact b3 20 (by decide) r hr s hs t ht
    · exact b4 21 (by decide) r hr s hs t ht
    · exact b4 22 (by decide) r hr s hs t ht
    · exact b5 23 (by decide) r hr s hs t ht
    · exact b5 24 (by decide) r hr s hs t ht
    · exact b6 25 (by decide) r hr s hs t ht
    · exact b6 26 (by decide) r hr s hs t ht
    · exact b7 27 (by decide) r hr s hs t ht
  · have hb := gap_13_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6⟩
    interval_cases q
    · exact b0 14 (by decide) r hr s hs t ht
    · exact b0 15 (by decide) r hr s hs t ht
    · exact b1 16 (by decide) r hr s hs t ht
    · exact b1 17 (by decide) r hr s hs t ht
    · exact b2 18 (by decide) r hr s hs t ht
    · exact b2 19 (by decide) r hr s hs t ht
    · exact b3 20 (by decide) r hr s hs t ht
    · exact b3 21 (by decide) r hr s hs t ht
    · exact b4 22 (by decide) r hr s hs t ht
    · exact b4 23 (by decide) r hr s hs t ht
    · exact b5 24 (by decide) r hr s hs t ht
    · exact b5 25 (by decide) r hr s hs t ht
    · exact b6 26 (by decide) r hr s hs t ht
    · exact b6 27 (by decide) r hr s hs t ht
  · have hb := gap_14_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6⟩
    interval_cases q
    · exact b0 15 (by decide) r hr s hs t ht
    · exact b0 16 (by decide) r hr s hs t ht
    · exact b1 17 (by decide) r hr s hs t ht
    · exact b1 18 (by decide) r hr s hs t ht
    · exact b2 19 (by decide) r hr s hs t ht
    · exact b2 20 (by decide) r hr s hs t ht
    · exact b3 21 (by decide) r hr s hs t ht
    · exact b3 22 (by decide) r hr s hs t ht
    · exact b4 23 (by decide) r hr s hs t ht
    · exact b4 24 (by decide) r hr s hs t ht
    · exact b5 25 (by decide) r hr s hs t ht
    · exact b5 26 (by decide) r hr s hs t ht
    · exact b6 27 (by decide) r hr s hs t ht
  · have hb := gap_15_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5⟩
    interval_cases q
    · exact b0 16 (by decide) r hr s hs t ht
    · exact b0 17 (by decide) r hr s hs t ht
    · exact b1 18 (by decide) r hr s hs t ht
    · exact b1 19 (by decide) r hr s hs t ht
    · exact b2 20 (by decide) r hr s hs t ht
    · exact b2 21 (by decide) r hr s hs t ht
    · exact b3 22 (by decide) r hr s hs t ht
    · exact b3 23 (by decide) r hr s hs t ht
    · exact b4 24 (by decide) r hr s hs t ht
    · exact b4 25 (by decide) r hr s hs t ht
    · exact b5 26 (by decide) r hr s hs t ht
    · exact b5 27 (by decide) r hr s hs t ht
  · have hb := gap_16_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4, b5⟩
    interval_cases q
    · exact b0 17 (by decide) r hr s hs t ht
    · exact b0 18 (by decide) r hr s hs t ht
    · exact b1 19 (by decide) r hr s hs t ht
    · exact b1 20 (by decide) r hr s hs t ht
    · exact b2 21 (by decide) r hr s hs t ht
    · exact b2 22 (by decide) r hr s hs t ht
    · exact b3 23 (by decide) r hr s hs t ht
    · exact b3 24 (by decide) r hr s hs t ht
    · exact b4 25 (by decide) r hr s hs t ht
    · exact b4 26 (by decide) r hr s hs t ht
    · exact b5 27 (by decide) r hr s hs t ht
  · have hb := gap_17_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4⟩
    interval_cases q
    · exact b0 18 (by decide) r hr s hs t ht
    · exact b0 19 (by decide) r hr s hs t ht
    · exact b1 20 (by decide) r hr s hs t ht
    · exact b1 21 (by decide) r hr s hs t ht
    · exact b2 22 (by decide) r hr s hs t ht
    · exact b2 23 (by decide) r hr s hs t ht
    · exact b3 24 (by decide) r hr s hs t ht
    · exact b3 25 (by decide) r hr s hs t ht
    · exact b4 26 (by decide) r hr s hs t ht
    · exact b4 27 (by decide) r hr s hs t ht
  · have hb := gap_18_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3, b4⟩
    interval_cases q
    · exact b0 19 (by decide) r hr s hs t ht
    · exact b0 20 (by decide) r hr s hs t ht
    · exact b1 21 (by decide) r hr s hs t ht
    · exact b1 22 (by decide) r hr s hs t ht
    · exact b2 23 (by decide) r hr s hs t ht
    · exact b2 24 (by decide) r hr s hs t ht
    · exact b3 25 (by decide) r hr s hs t ht
    · exact b3 26 (by decide) r hr s hs t ht
    · exact b4 27 (by decide) r hr s hs t ht
  · have hb := gap_19_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3⟩
    interval_cases q
    · exact b0 20 (by decide) r hr s hs t ht
    · exact b0 21 (by decide) r hr s hs t ht
    · exact b1 22 (by decide) r hr s hs t ht
    · exact b1 23 (by decide) r hr s hs t ht
    · exact b2 24 (by decide) r hr s hs t ht
    · exact b2 25 (by decide) r hr s hs t ht
    · exact b3 26 (by decide) r hr s hs t ht
    · exact b3 27 (by decide) r hr s hs t ht
  · have hb := gap_20_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2, b3⟩
    interval_cases q
    · exact b0 21 (by decide) r hr s hs t ht
    · exact b0 22 (by decide) r hr s hs t ht
    · exact b1 23 (by decide) r hr s hs t ht
    · exact b1 24 (by decide) r hr s hs t ht
    · exact b2 25 (by decide) r hr s hs t ht
    · exact b2 26 (by decide) r hr s hs t ht
    · exact b3 27 (by decide) r hr s hs t ht
  · have hb := gap_21_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2⟩
    interval_cases q
    · exact b0 22 (by decide) r hr s hs t ht
    · exact b0 23 (by decide) r hr s hs t ht
    · exact b1 24 (by decide) r hr s hs t ht
    · exact b1 25 (by decide) r hr s hs t ht
    · exact b2 26 (by decide) r hr s hs t ht
    · exact b2 27 (by decide) r hr s hs t ht
  · have hb := gap_22_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1, b2⟩
    interval_cases q
    · exact b0 23 (by decide) r hr s hs t ht
    · exact b0 24 (by decide) r hr s hs t ht
    · exact b1 25 (by decide) r hr s hs t ht
    · exact b1 26 (by decide) r hr s hs t ht
    · exact b2 27 (by decide) r hr s hs t ht
  · have hb := gap_23_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1⟩
    interval_cases q
    · exact b0 24 (by decide) r hr s hs t ht
    · exact b0 25 (by decide) r hr s hs t ht
    · exact b1 26 (by decide) r hr s hs t ht
    · exact b1 27 (by decide) r hr s hs t ht
  · have hb := gap_24_blocks
    dsimp only at hb
    rcases hb with ⟨b0, b1⟩
    interval_cases q
    · exact b0 25 (by decide) r hr s hs t ht
    · exact b0 26 (by decide) r hr s hs t ht
    · exact b1 27 (by decide) r hr s hs t ht
  · have hb := gap_25_blocks
    dsimp only at hb
    have b0 := hb
    interval_cases q
    · exact b0 26 (by decide) r hr s hs t ht
    · exact b0 27 (by decide) r hr s hs t ht
  · have hb := gap_26_blocks
    dsimp only at hb
    have b0 := hb
    interval_cases q
    · exact b0 27 (by decide) r hr s hs t ht

/-- Exclude a six-element set of diameter at most 30 when its first two
positive gap from its minimum is at least 3. -/
theorem six_set_first_gap_at_least_three (S : Finset ℕ) (hcard : S.card = 6)
    (hdiam : (S.orderEmbOfFin hcard) 5 ≤ (S.orderEmbOfFin hcard) 0 + 30)
    (hgap1 : (S.orderEmbOfFin hcard) 0 + 3 ≤ (S.orderEmbOfFin hcard) 1)
    :
    ¬ hasDistinctMeans S := by
  intro hmeans
  let e := S.orderEmbOfFin hcard
  let v : Fin 6 → ℕ := e
  have hmem (i : Fin 6) : v i ∈ S := S.orderEmbOfFin_mem hcard i
  have h01 : v 0 < v 1 := e.strictMono (by decide)
  have h12 : v 1 < v 2 := e.strictMono (by decide)
  have h23 : v 2 < v 3 := e.strictMono (by decide)
  have h34 : v 3 < v 4 := e.strictMono (by decide)
  have h45 : v 4 < v 5 := e.strictMono (by decide)
  have hhi : v 5 ≤ v 0 + 30 := hdiam
  let p := v 1 - v 0
  let q := v 2 - v 0
  let r := v 3 - v 0
  let s := v 4 - v 0
  let t := v 5 - v 0
  have hg1 : v 0 + 3 ≤ v 1 := hgap1
  have bounds : p ∈ Finset.Icc 3 26 ∧ q ∈ Finset.Icc (p + 1) 27 ∧ r ∈ Finset.Icc (q + 1) 28 ∧ s ∈ Finset.Icc (r + 1) 29 ∧
      t ∈ Finset.Icc (s + 1) 30 := by
    simp only [Finset.mem_Icc, p, q, r, s, t]
    omega
  obtain ⟨u, w, hu, hw, hne, heq⟩ :=
    bool_sound p q r s t (six_bool_rest p bounds.1 q bounds.2.1 r bounds.2.2.1 s bounds.2.2.2.1 t bounds.2.2.2.2)
  let z : Fin 6 → ℕ := fun i =>
    if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
  change (∑ i ∈ u, z i) * w.card = (∑ i ∈ w, z i) * u.card at heq
  have hz (i : Fin 6) : v i = v 0 + z i := by
    fin_cases i <;> simp [z, p, q, r, s, t] <;> omega
  have hset (a : Finset (Fin 6)) : a.map e.toEmbedding ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hmem i
  have hsum (a : Finset (Fin 6)) :
      (∑ x ∈ a.map e.toEmbedding, x) = a.card * v 0 + ∑ i ∈ a, z i := by
    rw [Finset.sum_map]
    change (∑ i ∈ a, v i) = _
    calc
      _ = ∑ i ∈ a, (v 0 + z i) := Finset.sum_congr rfl (fun i _ => hz i)
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  apply hne
  apply Finset.map_injective e.toEmbedding
  apply hmeans (u.map e.toEmbedding) (w.map e.toEmbedding) (hset u) (hset w)
    (Finset.map_nonempty.mpr hu) (Finset.map_nonempty.mpr hw)
  rw [hsum, hsum, Finset.card_map, Finset.card_map, Nat.add_mul, Nat.add_mul, heq]
  have hbase : u.card * v 0 * w.card = w.card * v 0 * u.card := by ac_rfl
  rw [hbase]



theorem no_six_small (S : Finset ℕ) (hcard : S.card = 6)
    (hbound : S ⊆ Finset.Icc 1 31) : ¬ hasDistinctMeans S := by
  have h0 : (S.orderEmbOfFin hcard) 0 ∈ S := S.orderEmbOfFin_mem hcard 0
  have h5 : (S.orderEmbOfFin hcard) 5 ∈ S := S.orderEmbOfFin_mem hcard 5
  have hlo := (Finset.mem_Icc.mp (hbound h0)).1
  have hhi := (Finset.mem_Icc.mp (hbound h5)).2
  have hdiam : (S.orderEmbOfFin hcard) 5 ≤ (S.orderEmbOfFin hcard) 0 + 30 := by omega
  by_cases hgap : (S.orderEmbOfFin hcard) 1 = (S.orderEmbOfFin hcard) 0 + 1
  · exact six_set_first_gap_one S hcard hdiam hgap
  · by_cases hgap2 : (S.orderEmbOfFin hcard) 1 = (S.orderEmbOfFin hcard) 0 + 2
    · exact six_set_first_gap_two S hcard hdiam hgap2
    · have hstrict : (S.orderEmbOfFin hcard) 0 < (S.orderEmbOfFin hcard) 1 :=
        (S.orderEmbOfFin hcard).strictMono (by decide)
      exact six_set_first_gap_at_least_three S hcard hdiam (by omega)

theorem a_six : a 6 = 32 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨{1,2,4,8,16,32}, by decide, ?_, witness_six⟩
    decide
  · refine le_csInf ⟨32, ?_⟩ ?_
    · refine ⟨{1,2,4,8,16,32}, by decide, ?_, witness_six⟩
      decide
    · intro m ⟨S, hcard, hbound, hgood⟩
      by_contra hm
      have hsub : S ⊆ Finset.Icc 1 31 := by
        intro x hx
        have hb := hbound x hx
        simp only [Finset.mem_Icc]
        omega
      exact no_six_small S hcard hsub hgood


end SixGapCertificate

open SixGapCertificate OMA.S_oeis_a259544

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1

/-- The bound for seven and eight elements. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 8 → 2 ^ (n - 1) ≤ a n

/-- The bound for nine and ten elements. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → n ≤ 10 → 2 ^ (n - 1) ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn hn10
  by_cases h6 : n = 6
  · subst n
    rw [a_six]
    norm_num
  · by_cases h8 : n ≤ 8
    · exact h1 n (by omega) h8
    · exact h2 n (by omega) hn10

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1
