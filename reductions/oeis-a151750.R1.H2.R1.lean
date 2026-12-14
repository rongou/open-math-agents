import OMAReductions.R_oeis_a151750_R1

/-!
# A151750: adjacent pairs and isolated survivors

The ternary condition forbids runs of three consecutive integers. A pair necessarily starts
at 3k. Its higher digits in the three other bases are shared; the lower digits are strictly
below their allowed maxima. These starts have just 30 possible residues modulo 1155.

An isolated positive survivor is pinned at both ends: p divides n and q divides 2n+1 for
distinct p,q in {3,5,7,11}. One of p,q can be chosen to be 3. Writing u=n/p and v=n/q
therefore yields one of six affine cofactor equations, 2pu+1=q(2v+1). The p-digits of u and
the q-digits of v must be small, and only the two remaining bases must be tested on pu itself.
There are 84 possible residues for these isolated integers. Conversely these cofactor tests
give a genuine survivor, with a non-admissible neighbor in each direction.

The two open assertions ask that (0,1) be the only pair and that the isolated system have
only the product 3160. Neither is inferred from a finite search.
-/

namespace OMA.R_oeis_a151750_R1_H2_R1

def H1 : Prop :=
  let small := fun base number : ℕ => ∀ digit ∈ Nat.digits base number, 2 * digit < base
  ∀ index : ℕ, small 3 index →
    (∀ base ∈ ([5, 7, 11] : List ℕ),
      small base (3 * index / base) ∧ 2 * (3 * index % base + 1) < base) → index = 0

def H2 : Prop :=
  let small := fun base number : ℕ => ∀ digit ∈ Nat.digits base number, 2 * digit < base
  ∀ first last lower higher : ℕ,
    ((first = 3 ∧ last ∈ ([5, 7, 11] : List ℕ)) ∨ (last = 3 ∧ first ∈ ([5, 7, 11] : List ℕ))) →
    small first lower → small last higher →
    (∀ base ∈ ([3, 5, 7, 11] : List ℕ), base ≠ first → base ≠ last → small base (first * lower)) →
    2 * (first * lower) + 1 = last * (2 * higher + 1) → first * lower = 3160

lemma split_digits (base number : ℕ) (hb : 2 ≤ base) :
    (∀ digit ∈ Nat.digits base number, 2 * digit < base) ↔
      2 * (number % base) < base ∧ ∀ digit ∈ Nat.digits base (number / base), 2 * digit < base := by
  by_cases zero : number = 0
  · subst number; simp; omega
  · rw [Nat.digits_eq_cons_digits_div (by omega) zero]
    simp

lemma no_wrap (base start : ℕ) (hb : 2 ≤ base) (room : start % base + 1 < base) :
    (start + 1) % base = start % base + 1 ∧ (start + 1) / base = start / base := by
  have remainder : (start + 1) % base = start % base + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < base), Nat.mod_eq_of_lt room]
  refine ⟨remainder, Nat.succ_div_of_not_dvd ?_⟩
  intro divides
  have := Nat.mod_eq_zero_of_dvd divides
  omega

lemma adjacent_iff (base start : ℕ) (hb : 2 ≤ base) :
    let small := fun number : ℕ => ∀ digit ∈ Nat.digits base number, 2 * digit < base
    small start ∧ small (start + 1) ↔ small (start / base) ∧ 2 * (start % base + 1) < base := by
  intro small
  constructor
  · rintro ⟨first, last⟩
    obtain ⟨allowed, higher⟩ := (split_digits base start hb).mp first
    obtain ⟨same, _⟩ := no_wrap base start hb (by omega)
    exact ⟨higher, same ▸ ((split_digits base (start + 1) hb).mp last).1⟩
  · rintro ⟨higher, room⟩
    obtain ⟨same, shared⟩ := no_wrap base start hb (by omega)
    exact ⟨(split_digits base start hb).mpr ⟨by omega, higher⟩,
      (split_digits base (start + 1) hb).mpr ⟨same ▸ room, shared ▸ higher⟩⟩

lemma previous_iff (base start : ℕ) (hb : 2 ≤ base)
    (current : ∀ digit ∈ Nat.digits base (start + 1), 2 * digit < base) :
    (∀ digit ∈ Nat.digits base start, 2 * digit < base) ↔ (start + 1) % base ≠ 0 := by
  constructor
  · intro previous
    obtain ⟨_, h⟩ := (adjacent_iff base start hb).mp ⟨previous, current⟩
    rw [(no_wrap base start hb (by omega)).1]; omega
  · intro nonzero
    have room : start % base + 1 < base := by
      have under := Nat.mod_lt start (by omega : 0 < base)
      by_contra failed
      have border : start % base + 1 = base := by omega
      apply nonzero
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < base), border, Nat.mod_self]
    obtain ⟨same, shared⟩ := no_wrap base start hb room
    obtain ⟨allowed, higher⟩ := (split_digits base (start + 1) hb).mp current
    rw [same] at allowed
    rw [shared] at higher
    exact (split_digits base start hb).mpr ⟨by omega, higher⟩

lemma cofactor_parts (first last lower higher : ℕ) (hf : 2 ≤ first) (hl : 2 ≤ last) (odd : Odd last)
    (equation : 2 * (first * lower) + 1 = last * (2 * higher + 1)) :
    first * lower % first = 0 ∧ first * lower / first = lower ∧
      2 * (first * lower % last) + 1 = last ∧ first * lower / last = higher := by
  obtain ⟨half, value⟩ := odd
  have doubled : 2 * (first * lower) + 1 = 2 * (last * higher) + last := equation.trans (by ring)
  have split : first * lower = last * higher + half := by omega
  have bound : half < last := by omega
  refine ⟨Nat.mul_mod_right .., Nat.mul_div_cancel_left _ (by omega), ?_, ?_⟩
  · rw [split, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt bound]; omega
  · rw [split, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bound, Nat.add_zero]

lemma cofactor_survives (first last lower higher : ℕ) (hf : 2 ≤ first) (hl : 2 ≤ last) (odd : Odd last)
    (equation : 2 * (first * lower) + 1 = last * (2 * higher + 1))
    (low : ∀ digit ∈ Nat.digits first lower, 2 * digit < first)
    (high : ∀ digit ∈ Nat.digits last higher, 2 * digit < last) :
    (∀ digit ∈ Nat.digits first (first * lower), 2 * digit < first) ∧
    (∀ digit ∈ Nat.digits last (first * lower), 2 * digit < last) := by
  obtain ⟨zero, quotient, maximum, rest⟩ := cofactor_parts first last lower higher hf hl odd equation
  exact ⟨(split_digits first (first * lower) hf).mpr ⟨by omega, by rw [quotient]; exact low⟩,
    (split_digits last (first * lower) hl).mpr ⟨by omega, by rw [rest]; exact high⟩⟩

lemma small_base {base : ℕ} (inside : base ∈ ([3, 5, 7, 11] : List ℕ)) : 2 ≤ base := by
  simp at inside; omega

lemma isolated_value (isolated : H2) (number first last : ℕ)
    (orientation : (first = 3 ∧ last ∈ ([5, 7, 11] : List ℕ)) ∨ (last = 3 ∧ first ∈ ([5, 7, 11] : List ℕ)))
    (good : ∀ base ∈ ([3, 5, 7, 11] : List ℕ), ∀ digit ∈ Nat.digits base number, 2 * digit < base)
    (zero : number % first = 0) (maximum : 2 * (number % last) + 1 = last) : number = 3160 := by
  have infirst : first ∈ ([3, 5, 7, 11] : List ℕ) := by rcases orientation with ⟨rfl, _⟩ | ⟨_, inside⟩ <;> simp_all
  have inlast : last ∈ ([3, 5, 7, 11] : List ℕ) := by rcases orientation with ⟨_, inside⟩ | ⟨rfl, _⟩ <;> simp_all
  have origin : first * (number / first) = number := by simpa only [zero, add_zero] using Nat.div_add_mod number first
  have equation : 2 * (first * (number / first)) + 1 = last * (2 * (number / last) + 1) := by
    calc
      _ = 2 * (last * (number / last) + number % last) + 1 := by rw [origin, Nat.div_add_mod]
      _ = last * (2 * (number / last)) + (2 * (number % last) + 1) := by ring
      _ = _ := by rw [maximum]; ring
  apply origin.symm.trans
  exact isolated first last (number / first) (number / last) orientation
    ((split_digits first number (small_base infirst)).mp (good first infirst)).2
    ((split_digits last number (small_base inlast)).mp (good last inlast)).2
    (fun base inside _ _ => by rw [origin]; exact good base inside) equation

lemma pair_description (number : ℕ) :
    let small := fun base value : ℕ => ∀ digit ∈ Nat.digits base value, 2 * digit < base
    (∀ base ∈ ([3, 5, 7, 11] : List ℕ), small base number ∧ small base (number + 1)) ↔
      ∃ index : ℕ, number = 3 * index ∧ small 3 index ∧
        ∀ base ∈ ([5, 7, 11] : List ℕ), small base (number / base) ∧ 2 * (number % base + 1) < base := by
  intro small
  constructor
  · intro pairs
    obtain ⟨higher, room⟩ := (adjacent_iff 3 number (by decide)).mp (pairs 3 (by simp))
    have := Nat.div_add_mod number 3
    exact ⟨number / 3, by omega, higher, fun base inside =>
      (adjacent_iff base number (small_base (List.mem_cons_of_mem _ inside))).mp
        (pairs base (List.mem_cons_of_mem _ inside))⟩
  · rintro ⟨index, anchor, ternary, others⟩ base member
    apply (adjacent_iff base number (small_base member)).mpr
    rcases List.mem_cons.mp member with rfl | inside
    · subst number
      simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 3), Nat.mul_mod_right] using
        (show small 3 index ∧ 2 * (0 + 1) < 3 from ⟨ternary, by decide⟩)
    · exact others base inside

lemma pinned_neighbors (first last lower higher : ℕ) (hf : 2 ≤ first) (hl : 2 ≤ last) (odd : Odd last)
    (equation : 2 * (first * lower) + 1 = last * (2 * higher + 1))
    (low : ∀ digit ∈ Nat.digits first lower, 2 * digit < first)
    (high : ∀ digit ∈ Nat.digits last higher, 2 * digit < last) :
    (¬ ∀ digit ∈ Nat.digits first (first * lower - 1), 2 * digit < first) ∧
    (¬ ∀ digit ∈ Nat.digits last (first * lower + 1), 2 * digit < last) := by
  obtain ⟨zero, _, maximum, _⟩ := cofactor_parts first last lower higher hf hl odd equation
  obtain ⟨currentF, currentL⟩ := cofactor_survives first last lower higher hf hl odd equation low high
  have positive : 0 < first * lower := by
    have one := Nat.le_mul_of_pos_right last (show 0 < 2 * higher + 1 by omega)
    omega
  have next : first * lower - 1 + 1 = first * lower := by omega
  constructor
  · intro previous
    have current : ∀ digit ∈ Nat.digits first (first * lower - 1 + 1), 2 * digit < first := by rw [next]; exact currentF
    have nz := (previous_iff first (first * lower - 1) hf current).mp previous
    rw [next, zero] at nz
    exact nz rfl
  · intro following
    have room := ((adjacent_iff last (first * lower) hl).mp ⟨currentL, following⟩).2
    omega

lemma residue_counts :
    ((List.range 1155).filter fun number => ([3, 5, 7, 11] : List ℕ).all fun base =>
      decide (2 * (number % base + 1) < base)).length = 30 ∧
    ((List.range 1155).filter fun number =>
      (([3, 5, 7, 11] : List ℕ).all fun base => decide (2 * (number % base) < base)) &&
      (([3, 5, 7, 11] : List ℕ).any fun base => decide (number % base = 0)) &&
      (([3, 5, 7, 11] : List ℕ).any fun base => decide (2 * (number % base) + 1 = base))).length = 84 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a151750_R1.H2 := by
  intro pairs isolated number ternary five seven eleven
  let small := fun base value : ℕ => ∀ digit ∈ Nat.digits base value, 2 * digit < base
  have good (base : ℕ) (inside : base ∈ ([3, 5, 7, 11] : List ℕ)) : small base number := by
    simp at inside
    rcases inside with rfl | rfl | rfl | rfl <;> assumption
  have other {base : ℕ} (inside : base ∈ ([5, 7, 11] : List ℕ)) : base ∈ ([3, 5, 7, 11] : List ℕ) :=
    List.mem_cons_of_mem _ inside
  obtain ⟨unitDigit, quotient⟩ := (split_digits 3 number (by decide)).mp ternary
  have division := Nat.div_add_mod number 3
  by_cases zero : number % 3 = 0
  · have anchor : 3 * (number / 3) = number := by omega
    by_cases maximal : ∃ base ∈ ([5, 7, 11] : List ℕ), 2 * (number % base) + 1 = base
    · obtain ⟨base, inside, maximum⟩ := maximal
      exact Or.inr (Or.inr (isolated_value isolated number 3 base (Or.inl ⟨rfl, inside⟩) good zero maximum))
    · have idx := pairs (number / 3) quotient (by
        intro base inside
        rw [anchor]
        obtain ⟨allowed, higher⟩ := (split_digits base number (small_base (other inside))).mp (good base (other inside))
        have strict : 2 * (number % base) + 1 ≠ base := fun eqn => maximal ⟨base, inside, eqn⟩
        have oddBase : Odd base := by simp at inside; rcases inside with rfl | rfl | rfl <;> decide
        obtain ⟨half, value⟩ := oddBase
        exact ⟨higher, by omega⟩)
      exact Or.inl (by omega)
  · have anchor : 3 * (number / 3) + 1 = number := by omega
    by_cases multiple : ∃ base ∈ ([5, 7, 11] : List ℕ), number % base = 0
    · obtain ⟨base, inside, divisible⟩ := multiple
      exact Or.inr (Or.inr (isolated_value isolated number base 3 (Or.inr ⟨rfl, inside⟩) good divisible (by omega)))
    · have idx := pairs (number / 3) quotient (by
        intro base inside
        have hb := small_base (other inside)
        have current : small base (3 * (number / 3) + 1) := by rw [anchor]; exact good base (other inside)
        have nz : (3 * (number / 3) + 1) % base ≠ 0 := by
          rw [anchor]; exact fun eqn => multiple ⟨base, inside, eqn⟩
        exact (adjacent_iff base _ hb).mp ⟨(previous_iff base _ hb current).mpr nz, current⟩)
      exact Or.inr (Or.inl (by omega))

end OMA.R_oeis_a151750_R1_H2_R1
