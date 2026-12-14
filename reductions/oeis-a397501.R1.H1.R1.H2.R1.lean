import OMAReductions.R_oeis_a397501_R1_H1_R1

/-!
# Disjoint signed representations in odd Pascal rows

Author: Ethan

Three disjoint signed representations of a nonzero common weight would give
a triple with a smallest union of supports. Take the three cyclic differences.
Each is an indecomposable balanced signed relation. Some pair has different
least indices and different greatest indices. The signs on their overlap
are always opposite. Conversely overlapCounterexample constructs a triple
from just such a pair.

Thus it suffices to compare individual indecomposable relations with nested
or crossing spans. Every span [p,q] has q above the superincreasing third
of the row, and the two endpoint divisibilities follow by clearing the
denominators of adjacent binomial ratios, in both directions.

For every odd row through 141 we give a pivot whose deletion leaves no
nontrivial signed relation at all. Each certificate lists the pivot first,
then an elimination order. The scanner prunes a target if it is too large
or is not a multiple of the gcd of the remaining weights. The kernel checks
each order, all search branches, and the recurrence proving this test sound.
-/

namespace OMA.R_oeis_a397501_R1_H1_R1_H2_R1
open Finset

/-- A signed digit is zero or has absolute value one. -/
lemma digitCases (x : ℤ) (hx : |x| ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  rw [abs_le] at hx
  omega

/-- A possible change of target after exposing a signed digit. -/
lemma moveTarget (x z : ℤ) (a : ℕ) (hx : |x| ≤ 1) :
    let t := (x*(a:ℤ)+z).natAbs
    z.natAbs = t ∨ z.natAbs = t+a ∨ z.natAbs = t-a+(a-t) := by
  dsimp only
  rcases digitCases x hx with h|h|h
  · rw [h, neg_one_mul]
    omega
  · rw [h, zero_mul, zero_add]
    exact Or.inl rfl
  · rw [h, one_mul]
    omega

/-- A list scanner carries a size bound, a common divisor, an exclusion test,
and a test that only the zero vector gives zero. All use only natural arithmetic. -/
lemma scanner (w : ℕ → ℕ) (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (l : List ℕ) :
    let step := (fun (x : ℕ) (r : ℕ × ℕ × (ℕ → Bool) × Bool) =>
      (x+r.1, Nat.gcd x r.2.1, (fun t =>
        decide (x+r.1 < t) || (t % Nat.gcd x r.2.1 != 0) ||
          (r.2.2.1 t && r.2.2.1 (t+x) && r.2.2.1 (t-x+(x-t)))),
        r.2.2.2 && r.2.2.1 x))
    let start : ℕ × ℕ × (ℕ → Bool) × Bool := (0, 0, (fun t => t != 0), true)
    let r := (l.map w).foldr step start
    let z := (l.map (fun i => f i * (w i : ℤ))).sum
    z.natAbs ≤ r.1 ∧ (r.2.1 : ℤ) ∣ z ∧ r.2.2.1 z.natAbs = false ∧
      (z = 0 → r.2.2.2 = true → ∀ i ∈ l, f i = 0) := by
  intro step start
  induction l with
  | nil => simp [start]
  | cons i l ih =>
    let a := w i
    let r := (l.map w).foldr step start
    let z := (l.map (fun j => f j * (w j : ℤ))).sum
    let y := f i*(a:ℤ)+z
    change z.natAbs ≤ r.1 ∧ (r.2.1 : ℤ) ∣ z ∧ r.2.2.1 z.natAbs = false ∧
      (z = 0 → r.2.2.2 = true → ∀ j ∈ l, f j = 0) at ih
    obtain ⟨hl,hd,hno,hsafe⟩ := ih
    have hy : y.natAbs ≤ a+r.1 := by
      have h := hf i
      unfold y
      rcases digitCases (f i) h with hh|hh|hh <;>
        rw [hh] <;> simp only [neg_one_mul, zero_mul, one_mul, zero_add] <;> omega
    have hg : (Nat.gcd a r.2.1:ℤ) ∣ y := by
      have ha := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a r.2.1)
      have hb := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a r.2.1)
      exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_trans hb hd)
    change y.natAbs ≤ (step a r).1 ∧ ((step a r).2.1:ℤ) ∣ y ∧
      (step a r).2.2.1 y.natAbs = false ∧
      (y = 0 → (step a r).2.2.2 = true → ∀ j ∈ i::l, f j = 0)
    refine ⟨hy,hg,?_,?_⟩
    · have hg' := Int.natAbs_dvd_natAbs.mpr hg
      rw [Int.natAbs_natCast] at hg'
      have hmod := Nat.mod_eq_zero_of_dvd hg'
      have hm : z.natAbs = y.natAbs ∨ z.natAbs = y.natAbs+a ∨
          z.natAbs = y.natAbs-a+(a-y.natAbs) := moveTarget (f i) z a (hf i)
      change (decide (a+r.1 < y.natAbs) || (y.natAbs % Nat.gcd a r.2.1 != 0) ||
        (r.2.2.1 y.natAbs && r.2.2.1 (y.natAbs+a) && r.2.2.1 (y.natAbs-a+(a-y.natAbs)))) = false
      rcases hm with h|h|h <;> rw [h] at hno <;> simp [hmod, not_lt.mpr hy, hno]
    · intro hzero hpass
      have ht : r.2.2.2 = true ∧ r.2.2.1 a = true := Bool.and_eq_true_iff.mp hpass
      have hi : f i = 0 := by
        by_contra hn
        have hza : z.natAbs = a := by
          unfold y at hzero
          rcases digitCases (f i) (hf i) with h|h|h <;>
            rw [h] at hzero <;> simp only [neg_one_mul, one_mul, zero_mul] at hzero <;> omega
        rw [hza, ht.2] at hno
        contradiction
      have hz : z = 0 := by simpa [y,hi] using hzero
      intro j hj
      rcases List.mem_cons.mp hj with h|h
      · exact h ▸ hi
      exact hsafe hz ht.1 j h

/-- Certifying the row after deleting one pivot is enough. At most one
of three disjoint vectors can use that pivot. -/
lemma pivotCert (m p : ℕ) (l : List ℕ)
    (hcover : (p::l).Nodup ∧ (p::l).length = m+1 ∧ ∀ i ∈ p::l, i ≤ m)
    (hpass :
      let w := fun i => (2*m+1).descFactorial i / i.factorial
      let step := (fun (x : ℕ) (r : ℕ × ℕ × (ℕ → Bool) × Bool) =>
      (x+r.1, Nat.gcd x r.2.1, (fun t =>
        decide (x+r.1 < t) || (t % Nat.gcd x r.2.1 != 0) ||
          (r.2.2.1 t && r.2.2.1 (t+x) && r.2.2.1 (t-x+(x-t)))),
        r.2.2.2 && r.2.2.1 x))
      let start : ℕ × ℕ × (ℕ → Bool) × Bool := (0, 0, (fun t => t != 0), true)
      ((l.map w).foldr step start).2.2.2 = true) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  obtain ⟨hnd,hlen,hbound⟩ := hcover
  have hp : p < m+1 := Nat.lt_succ_of_le (hbound p (by simp))
  have he : (p::l).toFinset = range (m+1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (hbound i (List.mem_toFinset.mp hi)))
    rw [List.toFinset_card_of_nodup hnd, card_range, hlen]
  refine ⟨⟨p,hp⟩,?_⟩
  intro f hf ht hsum
  let F (i : ℕ) : ℤ := if h : i < m+1 then f ⟨i,h⟩ else 0
  let w (i : ℕ) := (2*m+1).descFactorial i / i.factorial
  have hw (i : ℕ) : w i = (2*m+1).choose i :=
    (Nat.choose_eq_descFactorial_div_factorial _ _).symm
  have hF : ∀ i, |F i| ≤ 1 := by
    intro i
    unfold F
    split
    · exact hf _
    · decide
  have hFp : F p = 0 := by simpa only [F,dif_pos hp] using ht
  have hz : (l.map fun i => F i * (w i:ℤ)).sum = 0 := by
    have hs : ∑ i ∈ range (m+1), F i * (w i:ℤ) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [F, hw, dif_pos (Fin.isLt _), Fin.eta] using hsum
    rw [← he, List.sum_toFinset _ hnd, List.map_cons, List.sum_cons,
        hFp, zero_mul, zero_add] at hs
    exact hs
  have hzero := (scanner w F hF l).2.2.2 hz hpass
  funext i
  have hi : i.val ∈ p::l := List.mem_toFinset.mp (by rw [he]; exact mem_range.mpr i.isLt)
  have hz' : F i.val = 0 := by
    rcases List.mem_cons.mp hi with h|h
    · rw [h,hFp]
    exact hzero _ h
  simpa only [F,dif_pos i.isLt,Fin.eta,Pi.zero_apply] using hz'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified0 (m : ℕ) (hlo : 0 ≤ m) (hhi : m ≤ 3) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 0 0 [] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 1 0 [1] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 2 0 [2,1] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 3 0 [3,2,1] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified4 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 7) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 4 0 [1,2,4,3] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 5 1 [0,5,2,4,3] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 6 4 [0,6,5,3,2,1] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 7 6 [7,5,0,1,2,4,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified8 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 11) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 8 4 [0,1,8,7,6,5,3,2] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 9 1 [0,2,9,3,8,7,6,5,4] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 10 7 [0,1,2,3,4,10,9,8,6,5] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 11 9 [0,11,1,10,8,7,2,6,5,4,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified12 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 15) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 12 10 [0,1,2,12,11,3,9,8,7,4,6,5] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 13 11 [0,13,1,2,3,4,12,5,10,9,8,7,6] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 14 12 [0,1,2,14,13,3,4,5,6,11,7,8,10,9] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 15 3 [0,1,2,4,5,6,7,8,15,14,13,12,11,10,9] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified16 (m : ℕ) (hlo : 16 ≤ m) (hhi : m ≤ 17) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 16 12 [0,1,2,3,4,16,15,14,13,11,10,9,8,7,6,5] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 17 0 [17,1,2,3,4,5,6,16,15,14,7,8,13,9,10,12,11] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified18 (m : ℕ) (hlo : 18 ≤ m) (hhi : m ≤ 21) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 18 3 [0,18,17,1,2,4,5,6,7,8,16,15,14,9,10,13,12,11] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 19 16 [19,0,1,2,18,17,15,14,13,12,11,10,9,8,7,6,3,5,4] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 20 17 [0,1,2,3,4,20,19,18,16,15,14,13,12,11,10,9,8,5,7,6] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 21 3 [0,1,2,4,5,6,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified22 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 25) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 22 7 [0,1,2,3,4,5,6,8,22,21,20,19,18,9,17,10,11,12,13,14,16,15] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 23 18 [0,23,1,2,3,4,5,6,7,8,9,10,22,21,20,19,11,17,12,13,14,16,15] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 24 9 [0,1,2,24,23,3,4,5,6,7,8,10,11,12,22,21,20,19,18,13,14,17,16,15] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 25 17 [0,25,1,2,3,4,24,23,5,6,7,8,9,10,22,21,20,19,18,16,15,14,11,13,12] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified26 (m : ℕ) (hlo : 26 ≤ m) (hhi : m ≤ 29) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 26 1 [0,2,3,4,5,6,26,25,24,23,7,8,9,10,11,12,13,14,15,16,22,21,20,19,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 27 0 [1,2,27,3,4,5,6,7,8,26,25,24,23,9,22,10,11,12,13,14,15,16,21,20,19,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 28 19 [0,1,2,3,4,5,6,7,8,9,10,28,27,26,25,24,23,11,22,12,13,14,21,15,16,20,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 29 7 [0,29,1,2,3,4,5,6,8,9,10,11,12,28,27,26,25,24,23,13,22,14,15,16,21,17,18,20,19] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified30 (m : ℕ) (hlo : 30 ≤ m) (hhi : m ≤ 33) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 30 26 [0,1,2,30,29,3,28,27,25,24,23,22,21,20,19,4,18,17,16,15,14,13,12,11,10,9,8,7,6,5] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 31 14 [31,0,1,2,3,4,30,29,5,6,7,8,9,10,28,27,26,25,24,23,22,21,20,19,18,17,16,15,13,12,11] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 32 0 [1,2,3,4,32,31,5,6,30,29,7,8,9,10,11,12,28,27,26,13,25,14,15,16,17,18,24,23,19,20,22,21] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 33 10 [0,1,2,3,4,5,6,7,8,33,32,31,30,29,9,11,12,13,14,28,27,26,15,25,24,23,22,21,20,19,18,17,16] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified34 (m : ℕ) (hlo : 34 ≤ m) (hhi : m ≤ 37) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 34 5 [0,1,2,3,4,6,7,8,9,10,34,33,32,31,30,29,11,28,27,26,25,24,23,22,21,20,19,12,18,17,16,15,14,13] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 35 1 [0,2,3,4,5,6,7,8,9,10,11,12,35,34,33,32,31,30,29,13,28,27,26,25,24,23,22,21,20,19,14,15,16,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 36 30 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,36,35,34,33,32,31,29,15,28,27,26,25,24,23,22,21,20,19,16,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 37 25 [0,37,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,36,35,34,33,32,31,30,29,17,28,27,26,24,23,22,21,20,19,18] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified38 (m : ℕ) (hlo : 38 ≤ m) (hhi : m ≤ 41) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 38 12 [0,1,2,3,4,38,37,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,36,35,34,33,32,31,30,29,28,21,22,27,23,24,26,25] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 39 10 [0,1,2,3,4,5,6,7,8,39,38,37,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,36,35,34,33,32,31] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 40 11 [0,1,2,3,4,5,6,7,8,9,10,12,13,14,40,39,38,37,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,30,31,32,35,34,33] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 41 37 [0,41,1,2,3,4,5,6,7,8,9,10,11,12,40,39,38,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,32,33,35,34] (by decide +kernel) (by decide +kernel)

/-- Among triples with nonzero common weight, choose one with smallest union
of supports. The pointwise statement of minimality will be useful for cutting it. -/
lemma minimalTriple {ι : Type} [Fintype ι] (W : (ι → ℤ) →+ ℤ)
    (a b c : ι → ℤ) (hs : ∀ i, (a i).natAbs+(b i).natAbs+(c i).natAbs ≤ 1)
    (hab : W a = W b) (hac : W a = W c) (ha : W a ≠ 0) :
    ∃ f g h : ι → ℤ,
      (∀ i, (f i).natAbs+(g i).natAbs+(h i).natAbs ≤ 1) ∧
      W f = W g ∧ W f = W h ∧ W f ≠ 0 ∧
      ∀ x y z : ι → ℤ, W x = W y → W x = W z → W x ≠ 0 →
        (∀ i, (x i).natAbs+(y i).natAbs+(z i).natAbs ≤
          (f i).natAbs+(g i).natAbs+(h i).natAbs) →
        ∀ i, (f i).natAbs+(g i).natAbs+(h i).natAbs ≤
          (x i).natAbs+(y i).natAbs+(z i).natAbs := by
  classical
  let P (n : ℕ) := ∃ x y z : ι → ℤ, (∀ i, (x i).natAbs+(y i).natAbs+(z i).natAbs ≤ 1) ∧
    W x = W y ∧ W x = W z ∧ W x ≠ 0 ∧
    (∑ i, ((x i).natAbs+(y i).natAbs+(z i).natAbs)) = n
  have hex : ∃ n, P n := ⟨_,a,b,c,hs,hab,hac,ha,rfl⟩
  obtain ⟨f,g,h,hb,hfg,hfh,hf,hsize⟩ := Nat.find_spec hex
  refine ⟨f,g,h,hb,hfg,hfh,hf,?_⟩
  intro x y z hxy hxz hx hsub i
  by_contra! hi
  have hl : (∑ i, ((x i).natAbs+(y i).natAbs+(z i).natAbs)) < Nat.find hex := by
    rw [← hsize]
    exact Finset.sum_lt_sum (fun j _ => hsub j) ⟨i, mem_univ i, hi⟩
  exact Nat.find_min hex hl ⟨x,y,z,fun i => le_trans (hsub i) (hb i),hxy,hxz,hx,rfl⟩

/-- Each pairwise difference in a smallest triple is indecomposable.
If a proper restriction cancels, it can be discarded at weight zero.
Otherwise keep the two restrictions, and subtract one unused complement
from the third vector. This gives the same smaller nonzero weight in all three. -/
lemma indecomposable {ι : Type} (W : (ι → ℤ) →+ ℤ)
    (f g h : ι → ℤ) (hs : ∀ i, (f i).natAbs+(g i).natAbs+(h i).natAbs ≤ 1)
    (hfg : W f = W g) (hfh : W f = W h) (hf : W f ≠ 0)
    (hmin : ∀ x y z : ι → ℤ, W x = W y → W x = W z → W x ≠ 0 →
      (∀ i, (x i).natAbs+(y i).natAbs+(z i).natAbs ≤
        (f i).natAbs+(g i).natAbs+(h i).natAbs) →
      ∀ i, (f i).natAbs+(g i).natAbs+(h i).natAbs ≤
        (x i).natAbs+(y i).natAbs+(z i).natAbs) :
    ∀ s : Set ι, W (s.indicator (f-g)) = 0 →
      (∀ i ∈ s, (f-g) i = 0) ∨ (∀ i ∉ s, (f-g) i = 0) := by
  classical
  intro s hzero
  let a := s.indicator f
  let b := s.indicator g
  have he : s.indicator (f-g) = a-b := by
    funext i
    by_cases hi : i ∈ s <;> simp [a,b,hi]
  rw [he, map_sub, sub_eq_zero] at hzero
  by_cases ha : W a = 0
  · have hm := hmin (f-a) (g-b) h
      (by rw [map_sub,map_sub,← hzero,ha,hfg]) (by rw [map_sub,ha,sub_zero,hfh])
      (by rw [map_sub,ha,sub_zero]; exact hf) (by
        intro i
        by_cases hi : i ∈ s <;> simp [a,b,hi])
    left
    intro i hi
    have hx := hm i
    simp [a,b,hi] at hx
    simp only [Pi.sub_apply]
    omega
  · have h₁ := hmin a b (h-(f-a)) hzero
      (by rw [map_sub,map_sub,← hfh]; abel) ha (by
        intro i
        have := hs i
        by_cases hi : i ∈ s <;> simp [a,b,hi]
        omega)
    have h₂ := hmin a b (h-(g-b)) hzero
      (by rw [map_sub,map_sub,← hfh,← hfg,← hzero]; abel) ha (by
        intro i
        have := hs i
        by_cases hi : i ∈ s <;> simp [a,b,hi]
        omega)
    right
    intro i hi
    have ha' := h₁ i
    have hb' := h₂ i
    simp [a,b,hi] at ha' hb'
    simp only [Pi.sub_apply]
    omega

/-- Telescoping successive binomial ratios clears all denominators between
columns p and q. Every later term then has the factor (n-p) times column p. -/
lemma intervalFactor (n p q k : ℕ) (hp : p < k) (hk : k ≤ q) :
    (n-p)*n.choose p ∣ n.choose k * q.descFactorial (q-p) := by
  have he : n.choose k * k.descFactorial (k-p) = n.choose p * (n-p).descFactorial (k-p) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm hp.le]
    linear_combination (k-p).factorial * Nat.choose_mul (n:=n) hp.le
  have hpiece : k.descFactorial (k-p) * q.descFactorial (q-k) = q.descFactorial (q-p) := by
    have h := Nat.descFactorial_mul_descFactorial (n:=q) (k:=q-k) (m:=q-p) (by omega)
    rw [show q-(q-k) = k by omega, show q-p-(q-k) = k-p by omega] at h
    exact h
  rw [← hpiece, ← mul_assoc, he]
  have hd : n-p ∣ (n-p).descFactorial (k-p) := by
    have h := Nat.descFactorial_mul_descFactorial (n:=n-p) (k:=1) (m:=k-p) (by omega)
    rw [Nat.descFactorial_one] at h
    exact ⟨_, by rw [mul_comm]; exact h.symm⟩
  exact dvd_mul_of_dvd_left (by rw [mul_comm (n-p)]; exact Nat.mul_dvd_mul_left _ hd) _

lemma endpoint {ι : Type} [Fintype ι] (n p q : ℕ) (k : ι → ℕ) (x : ι → ℤ) (i : ι)
    (hpn : p ≤ n) (hi : k i = p) (hx : (x i).natAbs = 1)
    (hrest : ∀ j, j ≠ i → x j ≠ 0 → p < k j ∧ k j ≤ q)
    (hsum : (∑ j, x j * (n.choose (k j) : ℤ)) = 0) :
    n-p ∣ q.descFactorial (q-p) := by
  classical
  let d := (n-p)*n.choose p
  let P := q.descFactorial (q-p)
  have hs : (∑ j, x j * (n.choose (k j) : ℤ) * (P:ℤ)) = 0 := by
    rw [← Finset.sum_mul, hsum, zero_mul]
  rw [← Finset.add_sum_erase _ _ (mem_univ i)] at hs
  have hd : (d:ℤ) ∣ ∑ j ∈ univ.erase i, x j * (n.choose (k j):ℤ) * (P:ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    by_cases hz : x j = 0
    · simp [hz]
    obtain ⟨hlo,hhi⟩ := hrest j (mem_erase.mp hj).1 hz
    have hf : d ∣ n.choose (k j)*P := intervalFactor n p q (k j) hlo hhi
    rw [mul_assoc, ← Nat.cast_mul]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hf) _
  have ht : (d:ℤ) ∣ x i * (n.choose (k i):ℤ) * (P:ℤ) := by
    rw [eq_neg_of_add_eq_zero_left hs]
    exact dvd_neg.mpr hd
  have hu := Int.natAbs_dvd_natAbs.mpr ht
  rw [Int.natAbs_mul, Int.natAbs_mul, hx, one_mul, hi, Int.natAbs_natCast,
    Int.natAbs_natCast, Int.natAbs_natCast, mul_comm (n.choose p)] at hu
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.choose_pos hpn) hu

lemma prefixBound (n q : ℕ) (hq : 3*q ≤ n+1) :
    (∑ i ∈ range q, n.choose i) < n.choose q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := ih (by omega)
    have hg : 2*n.choose q ≤ n.choose (q+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
      rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Finset.sum_range_succ]
    omega

/-- No signed relation can fit in the initial, superincreasing third of the row. -/
lemma topLarge (m : ℕ) (x : Fin (m+1) → ℤ) (q : Fin (m+1))
    (hx : ∀ i, (x i).natAbs ≤ 1) (hq : x q ≠ 0)
    (ht : ∀ i, x i ≠ 0 → i ≤ q)
    (hsum : (∑ i, x i * ((2*m+1).choose i : ℤ)) = 0) :
    2*m+2 < 3*q.val := by
  by_contra! h
  let n := 2*m+1
  let F (i : ℕ) : ℤ := if h : i < m+1 then x ⟨i,h⟩ * (n.choose i:ℤ) else 0
  have hv : (∑ i ∈ range (m+1), F i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [F, n, dif_pos (Fin.isLt _), Fin.eta] using hsum
  have hz : (∑ i ∈ range (q.val+1), F i) = 0 := by
    rw [Finset.sum_subset (range_mono (show q.val+1 ≤ m+1 by omega)) (by
      intro i hi hi'
      have hm := mem_range.mp hi
      have hl : q.val < i := by have := mt mem_range.mpr hi'; omega
      have h0 : x ⟨i,hm⟩ = 0 := by
        by_contra hne
        have he : i ≤ q.val := ht _ hne
        omega
      simp [F,h0]), hv]
  rw [sum_range_succ] at hz
  have hmag : |∑ i ∈ range q.val, F i| ≤ ∑ i ∈ range q.val, (n.choose i:ℤ) := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i hi
    have hm : i < m+1 := by have := mem_range.mp hi; omega
    rw [show F i = _ from dif_pos hm, abs_mul, Nat.abs_cast]
    have hh := hx ⟨i,hm⟩
    exact mul_le_of_le_one_left (by positivity) (by rw [abs_le]; omega)
  have hq' : |x q| = 1 := by
    have := hx q
    rcases (show x q = -1 ∨ x q = 1 by omega) with he|he <;> simp [he]
  have hqF : F q.val = x q * (n.choose q.val:ℤ) := dif_pos q.isLt
  rw [eq_neg_of_add_eq_zero_left hz, abs_neg, hqF, abs_mul, hq', one_mul, Nat.abs_cast] at hmag
  have hg := prefixBound n q.val (by unfold n; omega)
  have hg' : (∑ i ∈ range q.val, (n.choose i:ℤ)) < (n.choose q.val:ℤ) := by exact_mod_cast hg
  exact (not_le_of_gt hg') hmag

lemma endpointRules (m : ℕ) (x : Fin (m+1) → ℤ) (p q : Fin (m+1))
    (hx : ∀ i, (x i).natAbs ≤ 1) (hp : x p ≠ 0) (hq : x q ≠ 0)
    (ht : ∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q)
    (hsum : (∑ i, x i * ((2*m+1).choose i : ℤ)) = 0) :
    let n := 2*m+1
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
      (q.val ∣ (n-p.val).descFactorial (q.val-p.val)) := by
  let n := 2*m+1
  have hp' : (x p).natAbs = 1 := by have := hx p; omega
  have hq' : (x q).natAbs = 1 := by have := hx q; omega
  refine ⟨topLarge m x q hx hq (fun i hi => (ht i hi).2) hsum,?_,?_⟩
  · refine endpoint n p.val q.val Fin.val x p (by unfold n; omega) rfl hp' ?_ hsum
    intro j hj hn
    have := ht j hn
    omega
  · have he : (∑ i, x i * (n.choose (n-i.val):ℤ)) = 0 := by
      apply Eq.trans _ hsum
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.choose_symm (by unfold n; omega : i.val ≤ n)]
    have hd := endpoint n (n-q.val) (n-p.val) (fun i => n-i.val) x q
      (by omega) rfl hq' (by
        intro j hj hn
        have := ht j hn
        unfold n
        omega) he
    rw [show n-(n-q.val) = q.val by unfold n; omega,
        show n-p.val-(n-q.val) = q.val-p.val by unfold n; omega] at hd
    exact hd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified42 (m : ℕ) (hlo : 42 ≤ m) (hhi : m ≤ 45) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 42 0 [2,1,34,17,42,41,3,4,6,5,12,11,10,9,8,7,14,13,18,16,15,40,39,38,37,35,30,25,36,33,32,31,29,28,27,26,20,19,21,22,24,23] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 43 40 [29,0,43,1,4,3,2,42,41,5,6,8,7,14,13,12,11,10,9,16,15,39,38,37,20,19,18,17,36,35,34,33,32,31,30,27,28,26,25,24,23,22,21] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 44 1 [0,44,43,2,3,4,5,6,42,41,7,8,9,10,11,12,13,14,15,16,17,18,40,39,38,37,19,20,21,22,36,35,34,33,23,32,31,30,29,28,27,26,25,24] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 45 0 [2,1,45,44,43,5,4,3,8,7,6,42,41,9,10,12,11,39,26,13,18,17,16,15,14,20,19,40,38,37,24,23,22,21,35,28,36,34,33,25,27,32,31,30,29] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified46 (m : ℕ) (hlo : 46 ≤ m) (hhi : m ≤ 49) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 46 23 [31,0,46,24,1,4,3,2,45,44,43,7,6,5,10,9,8,42,41,11,12,14,13,20,19,18,17,16,15,22,21,26,25,40,39,38,37,36,35,34,33,27,28,32,30,29] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 47 31 [47,1,0,38,19,33,32,2,6,5,4,3,12,11,10,9,8,7,14,13,16,15,46,45,44,43,42,41,40,39,37,36,35,34,30,29,28,27,26,17,25,20,18,21,22,24,23] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 48 43 [0,48,47,3,2,1,8,7,6,5,4,46,45,44,11,10,9,14,13,12,42,41,15,16,18,17,33,32,35,34,31,40,39,38,37,36,30,29,28,27,26,19,25,24,23,22,21,20] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 49 0 [2,1,49,48,47,5,4,3,10,9,8,7,6,18,44,33,22,11,46,45,43,13,12,16,15,14,42,41,17,20,19,40,39,38,23,21,37,25,24,26,36,27,28,30,29,35,34,32,31] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified50 (m : ℕ) (hlo : 50 ≤ m) (hhi : m ≤ 51) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 50 8 [0,1,2,3,4,50,49,48,47,5,6,7,9,10,11,12,46,45,44,43,13,14,15,16,17,18,42,41,19,20,21,22,40,39,38,23,24,25,26,37,27,28,29,30,36,35,31,32,34,33] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 51 40 [0,2,1,6,5,4,3,51,50,49,48,47,9,8,7,14,13,12,11,10,35,34,18,17,20,19,16,15,46,45,44,43,42,41,21,22,24,23,39,38,37,36,33,32,31,30,29,28,27,26,25] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified52 (m : ℕ) (hlo : 52 ≤ m) (hhi : m ≤ 52) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 52 0 [2,1,4,3,49,7,8,6,5,52,51,50,48,47,11,10,9,16,15,14,13,12,46,45,44,43,19,18,17,22,21,20,42,41,23,24,26,25,30,40,39,27,35,28,29,38,37,31,32,36,34,33] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified53 (m : ℕ) (hlo : 53 ≤ m) (hhi : m ≤ 56) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 53 49 [0,53,1,4,3,2,6,5,10,9,8,7,51,50,52,48,47,13,12,11,18,17,16,15,14,46,45,44,43,21,20,19,24,23,22,42,41,25,26,28,27,40,39,29,38,31,30,32,37,33,34,36,35] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 54 50 [0,2,1,54,53,3,6,5,4,8,7,12,11,10,9,52,51,49,48,47,15,14,13,20,19,18,17,16,28,27,46,45,44,43,23,22,21,26,25,24,42,41,30,29,40,39,31,38,37,36,35,34,33,32] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 55 50 [37,0,2,1,4,3,8,7,6,5,10,9,55,54,53,14,13,12,11,52,51,49,48,47,17,16,15,22,21,20,19,18,46,45,44,43,25,24,23,28,27,26,30,29,42,41,32,31,40,39,33,34,38,36,35] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 56 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,56,55,54,53,13,14,15,16,52,51,50,49,48,47,18,19,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,20,30,29,28,27,26,25,24,23,22,21] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified57 (m : ℕ) (hlo : 57 ≤ m) (hhi : m ≤ 60) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 57 20 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,57,56,55,54,53,52,51,50,49,48,47,19,21,46,22,23,24,25,26,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,27,30,29,28] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 58 57 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,58,56,55,54,53,52,51,50,49,48,47,21,22,23,46,24,25,26,27,28,29,30,45,44,43,31,42,41,40,39,38,37,36,35,32,34,33] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 59 0 [59,1,6,5,4,3,2,10,9,8,7,12,11,16,15,14,13,18,17,51,34,22,21,20,19,56,49,58,57,55,54,53,52,50,48,47,25,24,23,46,27,26,30,29,28,32,31,42,35,36,33,45,44,43,41,37,38,40,39] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 60 5 [0,60,59,3,2,1,8,7,6,4,12,11,10,9,14,13,18,17,16,15,20,19,24,23,22,21,55,44,33,58,57,56,54,53,51,50,49,52,48,47,27,26,25,46,29,28,32,31,30,34,45,43,35,36,42,37,38,41,40,39] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified61 (m : ℕ) (hlo : 61 ≤ m) (hhi : m ≤ 64) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 61 3 [41,0,61,1,2,60,59,5,4,10,9,8,7,6,14,13,12,11,16,15,20,19,18,17,22,21,26,25,24,23,58,57,56,55,54,53,52,51,50,49,48,47,29,28,27,46,31,30,34,33,32,36,35,45,44,43,37,38,42,40,39] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 62 31 [0,62,32,1,61,3,2,4,43,42,41,60,59,7,6,5,12,11,10,9,8,16,15,14,13,18,17,22,21,20,19,24,23,50,25,28,27,26,58,57,56,55,54,53,52,51,49,48,47,30,29,46,33,45,44,40,35,39,38,37,36,34] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 63 4 [0,2,1,6,5,3,63,62,61,60,59,9,8,7,14,13,12,11,10,18,17,16,15,20,19,24,23,22,21,26,25,30,29,28,27,58,57,56,55,54,53,50,49,52,51,48,47,33,32,31,34,46,35,45,37,36,38,44,39,40,43,42,41] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 64 61 [43,0,1,2,4,3,8,7,6,5,64,63,62,60,59,11,10,9,16,15,14,13,12,20,19,18,17,22,21,26,25,24,23,28,27,32,31,30,29,33,36,35,34,40,39,38,37,58,42,41,46,45,44,47,48,49,50,57,54,56,55,53,52,51] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified65 (m : ℕ) (hlo : 65 ≤ m) (hhi : m ≤ 68) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 65 45 [0,3,2,1,4,44,43,6,5,10,9,8,7,65,64,63,62,61,60,59,13,12,11,18,17,16,15,14,22,21,20,19,24,23,28,27,26,25,30,29,34,33,32,31,35,38,37,36,42,41,40,39,58,53,52,48,47,46,49,50,51,56,55,57,54] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 66 5 [2,1,0,4,6,3,12,11,57,38,19,8,7,65,64,66,63,62,61,10,9,60,59,15,14,13,20,18,17,16,24,23,22,21,26,25,30,29,28,27,32,31,58,56,55,54,53,49,35,36,34,33,52,51,50,42,37,48,47,39,40,41,46,45,44,43] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 67 0 [67,1,4,3,2,10,5,7,6,8,14,13,12,11,66,65,64,63,62,61,9,60,59,17,16,15,22,21,20,19,18,26,25,24,23,28,27,54,32,31,30,29,34,33,58,57,56,55,53,50,35,38,37,36,39,40,45,52,51,49,48,42,41,47,46,44,43] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 68 66 [0,68,67,3,2,1,6,5,4,9,8,10,7,12,11,16,15,14,13,65,64,63,62,61,60,59,19,18,17,24,23,22,21,20,28,27,26,25,30,29,34,33,32,31,36,35,52,51,56,55,54,58,57,53,50,37,49,39,38,40,41,42,48,47,43,44,46,45] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified69 (m : ℕ) (hlo : 69 ≤ m) (hhi : m ≤ 70) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 69 3 [0,2,1,69,68,67,5,4,8,7,6,11,10,9,12,14,13,18,17,16,15,66,65,64,63,62,61,60,59,21,20,19,47,46,24,23,26,25,22,30,29,28,27,32,31,36,35,34,33,38,37,58,57,55,54,56,53,52,51,50,39,49,48,45,40,44,43,42,41] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 70 64 [47,0,2,1,4,3,10,9,8,7,6,5,13,12,14,11,70,69,68,67,16,15,20,19,18,17,65,66,63,62,61,60,59,23,22,21,28,27,26,25,24,32,31,30,29,34,33,57,54,58,56,55,53,35,38,37,36,40,39,52,51,50,41,49,48,46,45,42,44,43] (by decide +kernel) (by decide +kernel)

/-- The span of one indecomposable relation is strictly inside the other. -/
def H1 : Prop := ∀ m : ℕ, 71 ≤ m →
  let n := 2*m+1
  let W (x : Fin (m+1) → ℤ) := ∑ i, x i * (n.choose i : ℤ)
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  ∀ u v p q a b, R u p q → R v a b → p < a → b < q →
    (∃ i, u i ≠ 0 ∧ v i ≠ 0) → ∃ i, u i = v i ∧ u i ≠ 0

/-- The spans cross. The analogous condition for the opposite sign follows by
replacing the second vector by its negative. -/
def H2 : Prop := ∀ m : ℕ, 71 ≤ m →
  let n := 2*m+1
  let W (x : Fin (m+1) → ℤ) := ∑ i, x i * (n.choose i : ℤ)
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  ∀ u v p q a b, R u p q → R v a b → p < a → q < b →
    (∃ i, u i ≠ 0 ∧ v i ≠ 0) → ∃ i, u i = v i ∧ u i ≠ 0

/-- The overlap obstruction really does produce a counterexample. This
converse needs just one indecomposable relation, with a point outside the other. -/
lemma overlapCounterexample {ι : Type} (W : (ι → ℤ) →+ ℤ) (u v : ι → ℤ)
    (hu : ∀ i, (u i).natAbs ≤ 1) (hv : ∀ i, (v i).natAbs ≤ 1)
    (hu0 : W u = 0) (hv0 : W v = 0)
    (hind : ∀ s : Set ι, W (s.indicator u) = 0 →
      (∀ i ∈ s, u i = 0) ∨ (∀ i ∉ s, u i = 0))
    (hout : ∃ i, u i ≠ 0 ∧ v i = 0) (hover : ∃ j, u j ≠ 0 ∧ v j ≠ 0)
    (hopp : ∀ i, u i = v i → u i = 0) :
    ∃ f g h : ι → ℤ, (∀ i, (f i).natAbs+(g i).natAbs+(h i).natAbs ≤ 1) ∧
      W f = W g ∧ W f = W h ∧ W f ≠ 0 := by
  classical
  let S : Set ι := {i | v i ≠ 0}
  let t := S.indicator u
  have ht : W t ≠ 0 := by
    intro h
    rcases hind S h with h₁|h₂
    · obtain ⟨i,hi,hj⟩ := hover
      exact hi (h₁ i hj)
    · obtain ⟨i,hi,hj⟩ := hout
      exact hi (h₂ i (by simp [S,hj]))
  refine ⟨u-t,-t,-(v+t),?_,?_,?_,?_⟩
  · intro i
    have ha := hu i
    have hb := hv i
    have he := hopp i
    by_cases hi : v i = 0
    · simp [t,S,hi,ha]
    · simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply,
        show t i = u i from Set.indicator_of_mem hi u]
      omega
  · simp [hu0]
  · simp [hu0,hv0]
  · simpa [hu0] using ht

set_option maxHeartbeats 1200000 in
lemma largeRows (left : H1) (right : H2) (m : ℕ) (hm : 71 ≤ m)
    (A B C : Fin (m+1) → ℤ)
    (hs : ∀ i, (A i).natAbs+(B i).natAbs+(C i).natAbs ≤ 1)
    (hab : (∑ i, A i * ((2*m+1).choose i : ℤ)) = ∑ i, B i * ((2*m+1).choose i : ℤ))
    (hac : (∑ i, A i * ((2*m+1).choose i : ℤ)) = ∑ i, C i * ((2*m+1).choose i : ℤ)) :
    (∑ i, A i * ((2*m+1).choose i : ℤ)) = 0 := by
  classical
  let n := 2*m+1
  let W : (Fin (m+1) → ℤ) →+ ℤ := {
    toFun := fun x => ∑ i, x i * (n.choose i : ℤ)
    map_zero' := by simp
    map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib] }
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  change W A = 0
  by_contra hn
  obtain ⟨f,g,h,hsize,hfg,hfh,hf,hmin⟩ := minimalTriple W A B C hs hab hac hn
  have construct (x y z : Fin (m+1) → ℤ) (hxy : W x = W y) (hxz : W x = W z)
      (hx : W x ≠ 0) (hperm : ∀ i, (x i).natAbs+(y i).natAbs+(z i).natAbs =
        (f i).natAbs+(g i).natAbs+(h i).natAbs) :
      ∃ p q, R (x-y) p q := by
    have hb (i) : (x i).natAbs+(y i).natAbs+(z i).natAbs ≤ 1 := (hperm i).trans_le (hsize i)
    have hind := indecomposable W x y z hb hxy hxz hx (by
      intro a b c e₁ e₂ e₃ hd i
      rw [hperm]
      exact hmin a b c e₁ e₂ e₃ (fun j => (hd j).trans_eq (hperm j)) i)
    let D := univ.filter (fun i => (x-y) i ≠ 0)
    have hne : D.Nonempty := by
      by_contra h0
      have he : x = 0 := by
        funext i
        have hne' : (x-y) i = 0 := by
          by_contra h'
          exact h0 ⟨i,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
        have := hb i
        simp only [Pi.sub_apply] at hne'
        change x i = 0
        omega
      exact hx (by rw [he,map_zero])
    let p := D.min' hne
    let q := D.max' hne
    have hp : (x-y) p ≠ 0 := (mem_filter.mp (D.min'_mem hne)).2
    have hq : (x-y) q ≠ 0 := (mem_filter.mp (D.max'_mem hne)).2
    have ht (i) (hi : (x-y) i ≠ 0) : p ≤ i ∧ i ≤ q := by
      have hd : i ∈ D := mem_filter.mpr ⟨mem_univ _,hi⟩
      exact ⟨D.min'_le _ hd, D.le_max' _ hd⟩
    have hx' (i) : ((x-y) i).natAbs ≤ 1 := by
      have := hb i
      rw [Pi.sub_apply]
      omega
    have hw : W (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    exact ⟨p,q,hx',hw,hp,hq,ht,hind,endpointRules m (x-y) p q hx' hp hq ht hw⟩
  obtain ⟨p,q,h₁⟩ := construct f g h hfg hfh hf (fun _ => rfl)
  obtain ⟨a,b,h₂⟩ := construct g h f (hfg.symm.trans hfh) hfg.symm
    (by rwa [← hfg]) (by intro i; omega)
  obtain ⟨r,s,h₃⟩ := construct h f g hfh.symm (hfh.symm.trans hfg)
    (by rwa [← hfh]) (by intro i; omega)
  have common (u v : Fin (m+1) → ℤ) (p q a b : Fin (m+1))
      (hu : R u p q) (hv : R v a b) (overlap : ∃ i, u i ≠ 0 ∧ v i ≠ 0)
      (conflict : ∀ i, u i = v i → u i = 0) : p=a ∨ q=b := by
    have swap : ∃ i, v i ≠ 0 ∧ u i ≠ 0 := by
      obtain ⟨i,hi,hj⟩ := overlap
      exact ⟨i,hj,hi⟩
    have no : ¬ ∃ i, u i = v i ∧ u i ≠ 0 := by
      rintro ⟨i,he,hne⟩
      exact hne (conflict i he)
    have no' : ¬ ∃ i, v i = u i ∧ v i ≠ 0 := by
      rintro ⟨i,he,hne⟩
      exact hne (he.trans (conflict i he.symm))
    by_contra! bad
    rcases lt_or_gt_of_ne bad.1 with hlt|hlt <;> rcases lt_or_gt_of_ne bad.2 with hgt|hgt
    · exact no (right m hm u v p q a b hu hv hlt hgt overlap)
    · exact no (left m hm u v p q a b hu hv hlt hgt overlap)
    · exact no' (left m hm v u a b p q hv hu hlt hgt swap)
    · exact no' (right m hm v u a b p q hv hu hlt hgt swap)
  have nz (x : Fin (m+1) → ℤ) (he : W f = W x) : ∃ i, x i ≠ 0 := by
    by_contra! hn'
    exact hf (he.trans (by rw [show x = 0 from funext hn',map_zero]))
  obtain ⟨i,hi⟩ := nz f rfl
  obtain ⟨j,hj⟩ := nz g hfg
  obtain ⟨k,hk⟩ := nz h hfh
  have h₁₂ := common _ _ _ _ _ _ h₁ h₂
    ⟨j,by have := hsize j; simp only [Pi.sub_apply]; omega,
       by have := hsize j; simp only [Pi.sub_apply]; omega⟩
    (by intro l; have := hsize l; simp only [Pi.sub_apply]; omega)
  have h₂₃ := common _ _ _ _ _ _ h₂ h₃
    ⟨k,by have := hsize k; simp only [Pi.sub_apply]; omega,
       by have := hsize k; simp only [Pi.sub_apply]; omega⟩
    (by intro l; have := hsize l; simp only [Pi.sub_apply]; omega)
  have h₃₁ := common _ _ _ _ _ _ h₃ h₁
    ⟨i,by have := hsize i; simp only [Pi.sub_apply]; omega,
       by have := hsize i; simp only [Pi.sub_apply]; omega⟩
    (by intro l; have := hsize l; simp only [Pi.sub_apply]; omega)
  have impossible (l) (x : (f-g) l ≠ 0) (y : (g-h) l ≠ 0) (z : (h-f) l ≠ 0) : False := by
    have := hsize l
    simp only [Pi.sub_apply] at x y z
    omega
  rcases (show (p=a ∧ a=r) ∨ (q=b ∧ b=s) by omega) with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
  · subst p a
    exact impossible r h₁.2.2.1 h₂.2.2.1 h₃.2.2.1
  · subst q b
    exact impossible s h₁.2.2.2.1 h₂.2.2.2.1 h₃.2.2.2.1

lemma smallPivot (m : ℕ) (hm : m < 71) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  by_cases h0 : m ≤ 3
  · exact certified0 m (by omega) h0
  by_cases h4 : m ≤ 7
  · exact certified4 m (by omega) h4
  by_cases h8 : m ≤ 11
  · exact certified8 m (by omega) h8
  by_cases h12 : m ≤ 15
  · exact certified12 m (by omega) h12
  by_cases h16 : m ≤ 17
  · exact certified16 m (by omega) h16
  by_cases h18 : m ≤ 21
  · exact certified18 m (by omega) h18
  by_cases h22 : m ≤ 25
  · exact certified22 m (by omega) h22
  by_cases h26 : m ≤ 29
  · exact certified26 m (by omega) h26
  by_cases h30 : m ≤ 33
  · exact certified30 m (by omega) h30
  by_cases h34 : m ≤ 37
  · exact certified34 m (by omega) h34
  by_cases h38 : m ≤ 41
  · exact certified38 m (by omega) h38
  by_cases h42 : m ≤ 45
  · exact certified42 m (by omega) h42
  by_cases h46 : m ≤ 49
  · exact certified46 m (by omega) h46
  by_cases h50 : m ≤ 51
  · exact certified50 m (by omega) h50
  by_cases h52 : m ≤ 52
  · exact certified52 m (by omega) h52
  by_cases h53 : m ≤ 56
  · exact certified53 m (by omega) h53
  by_cases h57 : m ≤ 60
  · exact certified57 m (by omega) h57
  by_cases h61 : m ≤ 64
  · exact certified61 m (by omega) h61
  by_cases h65 : m ≤ 68
  · exact certified65 m (by omega) h65
  exact certified69 m (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a397501_R1_H1_R1.H2 := by
  intro left right m W f g h hf hg hh hfg hfh hgh he he'
  have hs (i) : (f i).natAbs+(g i).natAbs+(h i).natAbs ≤ 1 := by
    have h₁ := abs_le.mp (hf i)
    have h₂ := abs_le.mp (hg i)
    have h₃ := abs_le.mp (hh i)
    have hf' := hfg i
    have hh' := hfh i
    have hg' := hgh i
    omega
  by_cases hm : 71 ≤ m
  · exact largeRows left right m hm f g h hs he he'
  obtain ⟨t,ht⟩ := smallPivot m (by omega)
  have zero (a b : Fin (m+1) → ℤ) (hab : ∀ i, (a i).natAbs+(b i).natAbs ≤ 1)
      (h₁ : a t = 0) (h₂ : b t = 0) (hW : W a = W b) : W a = 0 := by
    have hv : a-b = 0 := by
      apply ht
      · intro i
        have := hab i
        rw [Pi.sub_apply,abs_le]
        omega
      · rw [Pi.sub_apply,h₁,h₂,sub_zero]
      · simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hW
    have hzero : a = 0 := by
      funext i
      have := hab i
      have heq := congrFun (sub_eq_zero.mp hv) i
      change a i = 0
      omega
    simp [W,hzero]
  rcases hfg t with a|b
  · rcases hgh t with b|c
    · exact zero f g (by intro i; have := hs i; omega) a b he
    · exact zero f h (by intro i; have := hs i; omega) a c he'
  · rcases hfh t with a|c
    · exact zero f g (by intro i; have := hs i; omega) a b he
    · exact he.trans (zero g h (by intro i; have := hs i; omega) b c (he.symm.trans he'))

end OMA.R_oeis_a397501_R1_H1_R1_H2_R1
