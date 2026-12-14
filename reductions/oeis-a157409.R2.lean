import OMAStatements.S_oeis_a157409
import Mathlib

/-!
Reduction oeis-a157409.R2 of A157409 (Luschny's conjecture).

R1 (`reductions/oeis-a157409.R1.lean`, by @physbuzz) reduces the target to two steps:
`H1` is Erdos's ternary-digit conjecture for powers of two, and `H2` says that beyond the finite
exceptions a power of two whose ternary expansion contains a digit 2 also contains adjacent
digits 12. This file splits the problem the same way but proves one infinite case of R1's `H2`:

  if `m % 6 = 5` then `2^m % 9 = 5`, so the two least significant ternary digits of `2^m` are 12.

Hence the second hypothesis below only asks for the remaining residues `m % 6 ≠ 5`. Both
hypotheses are used by `main`, and the finite range `n ≤ 26` is settled by computation here.
Proof of `mod9_of_mod6`: `2^6 = 64 ≡ 1 (mod 9)`, so `2^m ≡ 2^(m%6) = 2^5 ≡ 5 (mod 9)`.

Credit: @physbuzz for reduction R1 and the lemma `adjacent`, restated here.
-/

namespace OMA.R_oeis_a157409_R2

/-- Erdos's ternary-digit conjecture for powers of two: the only powers of two with no ternary
digit equal to 2 are `2^0, 2^2, 2^8`. -/
def H1 : Prop := ∀ m : ℕ, (∀ j : ℕ, 2^m/3^j%3≠2) → m=0 ∨ m=2 ∨ m=8

/-- R1's `H2`, restricted to `m % 6 ≠ 5`; the excluded case is proved below. -/
def H2 : Prop := ∀ m : ℕ, 25 < m → m % 6 ≠ 5 → (∃ j : ℕ, 2^m/3^j%3=2) →
    ∃ j : ℕ, 2^m/3^j%9=5


/-- An arithmetic witness for twice `x` exists exactly when the adjacent digits `12` occur in
the ternary expansion of `x` (copied from reduction R1, by @physbuzz). -/
lemma adjacent (x : ℕ) :
    (∃ k : ℕ, 0<k ∧ 2*x/3^k%6=3) ↔ ∃ j : ℕ, x/3^j%9=5 := by
  have half (j : ℕ) : 2*x/3^j/2=x/3^j := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm (3^j) 2,← Nat.div_div_eq_div_mul]
    simp
  constructor
  · rintro ⟨k,pk,eq⟩
    induction k with
    | zero => omega
    | succ j ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul] at eq
      by_cases prev : 2*x/3^j%6=3
      · apply ih _ prev
        by_contra! zero
        have : j=0 := by omega
        simp [this] at prev
        omega
      · exact ⟨j,by rw [←half]; omega⟩
  · rintro ⟨j,h⟩
    rw [←half] at h
    exact ⟨j+1,by omega,by rw [pow_succ,←Nat.div_div_eq_div_mul]; omega⟩

/-- If `m ≡ 5 (mod 6)` then `2^m ≡ 5 (mod 9)`, i.e. the last two ternary digits are `12`. -/
lemma mod9_of_mod6 (m : ℕ) (h : m % 6 = 5) : 2^m % 9 = 5 := by
  have h6 : 2^6 ≡ 1 [MOD 9] := by decide
  have hm : m = 6 * (m / 6) + 5 := by
    have := Nat.div_add_mod m 6
    omega
  have hme : 2^m ≡ 32 [MOD 9] := by
    rw [hm, pow_add, pow_mul]
    have hp : (2^6)^(m/6) ≡ 1 [MOD 9] := by
      simpa using h6.pow (m/6)
    simpa using hp.mul_right 32
  have hfin : 2^m % 9 = 32 % 9 := hme
  norm_num at hfin ⊢
  exact hfin

/-- The adjacent-`12` witness supplied by `m ≡ 5 (mod 6)` (at position `j = 0`). -/
lemma adj_five (m : ℕ) (h : m % 6 = 5) : ∃ j : ℕ, 2^m/3^j%9=5 :=
  ⟨0, by simpa using mod9_of_mod6 m h⟩

private lemma small_exact {n : ℕ} (lim : n≤26) :
    (¬∃ k : ℕ,0<k ∧ 2^n/3^k%6=3) ↔ n∈({0,1,2,3,4,7,9,10,14,15,17,26} : Set ℕ) := by
  have check : ∀ n : Fin 27, (∀ k : Fin 27,0<k.val → 2^n.val/3^k.val%6≠3) ↔
      n.val∈({0,1,2,3,4,7,9,10,14,15,17,26} : Set ℕ) := by decide +kernel
  have finite := check ⟨n,by omega⟩
  constructor
  · intro h
    exact finite.mp (fun k pos eq => h ⟨k,pos,eq⟩)
  · intro h ⟨k,pos,eq⟩
    by_cases small : k<27
    · exact (finite.mpr h) ⟨k,small⟩ pos eq
    · have bound := Nat.pow_le_pow_right (by decide : 0<2) lim
      have grow := Nat.pow_le_pow_right (by decide : 0<3) (show 27≤k by omega)
      have gap : 2^26<3^27 := by decide
      rw [Nat.div_eq_of_lt (lt_of_le_of_lt bound (lt_of_lt_of_le gap grow))] at eq
      contradiction

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157409.main := by
  intro h1 h2
  ext n
  change (¬ ∃ k : ℕ,0<k ∧ 2^n/3^k%6=3) ↔ _
  by_cases small : n≤26
  · exact small_exact small
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have two : ∃ j : ℕ,2^m/3^j%3=2 := by
      by_contra! no
      rcases h1 m no with a | a | a <;> omega
    have pair : ∃ j : ℕ,2^m/3^j%9=5 := by
      by_cases h5 : m % 6 = 5
      · exact adj_five m h5
      · exact h2 m (by omega) h5 two
    have w := (adjacent (2^m)).mpr pair
    rw [←pow_succ'] at w
    constructor
    · intro no
      exact (no w).elim
    · intro mem
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
      omega

end OMA.R_oeis_a157409_R2
