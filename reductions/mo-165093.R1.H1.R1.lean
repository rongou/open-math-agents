import OMAReductions.R_mo_165093_R1
import Mathlib

/-!
# Packing the transcripts of the even child

Use the greedy Gilbert argument with one binary word per candidate. A candidate
from class i can still lie e-i times. To place its word, exclude the balls around
earlier words whose radii are the sums of the two remaining allowances. Process
classes in increasing order of spent lies. H1 is a sufficient condition for a
winning nonadaptive strategy, expressed only in the class counts and the horizon.
H2 restricts the two-class problem to a specific occupied row at which the
numerical packing test fails. Failure of the test does not rule out other codes.
-/

namespace OMA.R_mo_165093_R1_H1_R1
open OMA.S_mo_165093

/-- Row-wise Gilbert bound for an arbitrary game state with heterogeneous lie allowances. -/
def H1 : Prop :=
  ∀ (e k : ℕ) (s : Fin (e+1) → ℕ),
    (∀ i : Fin (e+1), 0 < s i →
      (∑ j ∈ Finset.univ.filter (fun j : Fin (e+1) => j < i),
        s j * (∑ t ∈ Finset.range ((e-j.val) + (e-i.val) + 1), Nat.choose k t)) +
      (s i - 1) * (∑ t ∈ Finset.range ((e-i.val) + (e-i.val) + 1), Nat.choose k t) < 2^k) → Win k s

/-- The remaining two-class mixed queries, with an explicit obstruction to the row test. -/
def H2 : Prop :=
  ∀ (e k : ℕ) (x q : Fin (e+1) → ℕ),
    let s := Function.update (x + prev x) (Fin.last e) 0
    x (Fin.last e) = 0 → 5 ≤ ∑ i, s i →
    (Finset.univ.filter (fun i => 0 < x i)).card = 2 →
    k + 1 < ∑ i, (e + 1 - i.val) * s i →
    q ≤ (fun i => 2 * x i) → (∃ i, q i < x i) → (∃ j, x j < q j) →
    Win k (yesState (fun i => 2 * x i) q) → Win k (noState (fun i => 2 * x i) q) →
    (∃ i : Fin (e+1), 0 < s i ∧ 2^k ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin (e+1) => j < i),
        s j * (∑ t ∈ Finset.range ((e-j.val) + (e-i.val) + 1), Nat.choose k t)) +
      (s i - 1) * (∑ t ∈ Finset.range ((e-i.val) + (e-i.val) + 1), Nat.choose k t)) → Win k s

theorem main : H1 → H2 → OMA.R_mo_165093_R1.H1 := by
  intro packed dense e k x q hlast hpop htwo hlives hq hlow hhigh hy hn
  let s := Function.update (x + prev x) (Fin.last e) 0
  let excluded (i : Fin (e+1)) := (∑ j ∈ Finset.univ.filter (fun j : Fin (e+1) => j < i),
        s j * (∑ t ∈ Finset.range ((e-j.val) + (e-i.val) + 1), Nat.choose k t)) +
      (s i - 1) * (∑ t ∈ Finset.range ((e-i.val) + (e-i.val) + 1), Nat.choose k t)
  by_cases h : ∀ i, 0 < s i → excluded i < 2^k
  · exact packed e k s h
  · push Not at h
    exact dense e k x q hlast hpop htwo hlives hq hlow hhigh hy hn h

end OMA.R_mo_165093_R1_H1_R1
