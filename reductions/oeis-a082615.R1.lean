import OMAStatements.S_oeis_a082615
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement

-- Reduction oeis-a082615.R1 of A082615: Palindromes such that the GCD of any pair of successive terms is a palindromic prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A082615: continuation and coalescence of the greedy orbit

The upstream target is the conjunction of two statements about the least-choice successor `next`;
both have a base case proved here, and only these two residual statements are left as hypotheses.

* `H1` (tail of continuation): if an eligible start has a successor at all, then every finite
  iterate has one.
* `H2` (coalescence for starts at least 100): every eligible orbit with `x ≥ 100` meets the orbit
  from 2.

Continuation base, proved here: Robert Israel's construction (comment of 24 March 2015,
https://oeis.org/A082615). For any bound `B` it builds a palindrome `p * (10^k + 1)` above `B` with
`gcd x y = p`, taking `k = m! * A` so that `m` is coprime to `10^k + 1`. Hence an eligible `x` has
arbitrarily large admissible successors, in particular `HasNext x`.

Coalescence below 100, proved here: the palindromes `2 ≤ x < 100` are the 17 values
2,3,4,5,6,7,8,9,11,22,33,44,55,66,77,88,99. For every such start the least-choice successor is
computed exactly (`next x = y` from the definition and the absence of an admissible palindrome in
between), the 17 orbits are followed to 99, and `next^[11] 2 = 99`; so every eligible `x < 100`
meets the orbit from 2. `main` therefore uses the proved finite case for `x < 100` and `H2` above.
-/

namespace OMA.A082615

open OMA.S_oeis_a082615

theorem pal_repeat {p k : ℕ} (hp : 0 < p) (hpal : IsPal p)
    (hk : (Nat.digits 10 p).length ≤ k) :
    IsPal (p * (10 ^ k + 1)) := by
  let ds := Nat.digits 10 p
  let z := k - ds.length
  have hlen : ds.length + z = k := Nat.add_sub_of_le hk
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := z) (m := p) (n := p)
    (by decide) hp
  change ds ++ List.replicate z 0 ++ ds = Nat.digits 10 (p + 10 ^ (ds.length + z) * p) at h
  rw [hlen, show p + 10 ^ k * p = p * (10 ^ k + 1) by rw [Nat.mul_add, Nat.mul_comm (10 ^ k), Nat.mul_one, Nat.add_comm]] at h
  unfold IsPal
  rw [← h]
  change ds = ds.reverse at hpal
  simp only [List.reverse_append, List.reverse_replicate]
  rw [← hpal, List.append_assoc]

theorem prime_pow_mod {q k : ℕ} (hq : q.Prime)
    (hc : Nat.Coprime 10 q) (hd : q - 1 ∣ k) : 10 ^ k ≡ 1 [MOD q] := by
  let hqN : NeZero q := ⟨hq.ne_zero⟩
  let U := ZMod.unitOfCoprime 10 hc
  have hU : U ^ (q - 1) = 1 := by
    have h := pow_card_eq_one (x := U)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hq] at h
  obtain ⟨m, rfl⟩ := hd
  have hZ : (10 : ZMod q) ^ ((q - 1) * m) = 1 := by
    have h := congrArg (fun a : (ZMod q)ˣ => (a : ZMod q)) hU
    simp [U] at h
    rw [pow_mul, h, one_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hZ)

theorem cofactor_coprime {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hM : m.factorial ∣ k) : Nat.Coprime m (10 ^ k + 1) := by
  apply Nat.coprime_of_dvd
  intro q hq hqm hqD
  by_cases h10 : q ∣ 10
  · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have hp : q ∣ 10 ^ k := by
      rw [hj, pow_succ]
      exact dvd_mul_of_dvd_right h10 _
    have h1 : q ∣ 1 := (Nat.dvd_add_right hp).mp hqD
    exact hq.not_dvd_one h1
  · have hc : Nat.Coprime 10 q := (hq.coprime_iff_not_dvd.mpr h10).symm
    have hqd : q - 1 ∣ m.factorial :=
      Nat.dvd_factorial (by have := hq.two_le; omega) (by have := Nat.le_of_dvd hm hqm; omega)
    have hp := prime_pow_mod hq hc (dvd_trans hqd hM)
    have hZ : 10 ^ k + 1 ≡ 2 [MOD q] := hp.add (Nat.ModEq.refl 1)
    have hq2 : q ∣ 2 := (Nat.modEq_zero_iff_dvd.mp (hZ.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqD)))
    exact h10 (dvd_trans hq2 (by decide : 2 ∣ 10))

/-- A stronger form of successor existence: arbitrarily large permissible successors. -/
theorem unboundedSuccessors {x p : ℕ} (hx : 0 < x) (hp : IsPalPrime p)
    (hpx : p ∣ x) (B : ℕ) :
    ∃ y : ℕ, B < y ∧ x < y ∧ IsPal y ∧ Nat.gcd x y = p := by
  obtain ⟨m, rfl⟩ := hpx
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  let A := B + p * m + (Nat.digits 10 p).length + 1
  let k := m.factorial * A
  have hAk : A ≤ k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have hk : 0 < k := by dsimp [A] at hAk; omega
  have hkd : m.factorial ∣ k := dvd_mul_right _ _
  have hkc : Nat.Coprime m (10 ^ k + 1) := cofactor_coprime hm hk hkd
  have hkpow : k < 10 ^ k := Nat.lt_pow_self (by decide)
  have hy : 10 ^ k + 1 ≤ p * (10 ^ k + 1) := Nat.le_mul_of_pos_left _ hp.1.pos
  refine ⟨p * (10 ^ k + 1), ?_, ?_, pal_repeat hp.1.pos hp.2 ?_, ?_⟩
  · dsimp [A] at hAk; omega
  · dsimp [A] at hAk; omega
  · dsimp [A] at hAk; omega
  · rw [Nat.gcd_mul_left, hkc, Nat.mul_one]

theorem hasNext_of_factor {x : ℕ} (hx : 0 < x)
    (hh : ∃ p, IsPalPrime p ∧ p ∣ x) : HasNext x := by
  obtain ⟨p, hp, hpx⟩ := hh
  obtain ⟨y, _, hxy, hy, hg⟩ := unboundedSuccessors hx hp hpx x
  exact ⟨y, hxy, hy, hg ▸ hp⟩

theorem next_spec {x : ℕ} (h : HasNext x) :
    x < next x ∧ IsPal (next x) ∧ IsPalPrime (Nat.gcd x (next x)) := by
  classical
  unfold next
  rw [dif_pos h]
  exact Nat.find_spec h

/-- Least-choice characterisation: if `y` is admissible from `x` and no palindrome in `(x, y)`
is, then `y` is exactly `next x`. -/
theorem next_eq_of {x y : ℕ} (hxy : x < y) (hy : IsPal y) (hg : IsPalPrime (Nat.gcd x y))
    (hmin : ∀ z, x < z → z < y → IsPal z → IsPalPrime (Nat.gcd x z) → False) : next x = y := by
  classical
  have hH : HasNext x := ⟨y, hxy, hy, hg⟩
  unfold next
  rw [dif_pos hH]
  refine (Nat.find_eq_iff hH).mpr ⟨⟨hxy, hy, hg⟩, ?_⟩
  rintro m hm ⟨hmx, hmpal, hmg⟩
  exact hmin m hmx hm hmpal hmg

/-! ## The least-choice successor of every palindrome below 100 -/

lemma e_2_4 : next 2 = 4 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_3_6 : next 3 = 6 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_4_6 : next 4 = 6 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_5_55 : next 5 = 55 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_6_8 : next 6 = 8 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_7_77 : next 7 = 77 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_8_22 : next 8 = 22 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_9_33 : next 9 = 33 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_11_22 : next 11 = 22 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_22_33 : next 22 = 33 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_33_44 : next 33 = 44 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_44_55 : next 44 = 55 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_55_66 : next 55 = 66 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_66_77 : next 66 = 77 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_77_88 : next 77 = 88 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

lemma e_88_99 : next 88 = 99 := by
  refine next_eq_of (by norm_num) (by unfold IsPal; decide) (by unfold IsPalPrime IsPal; decide) ?_
  intro z h1 h2 h3 h4
  interval_cases z <;> first
    | exact absurd h3 (by unfold IsPal; decide)
    | exact absurd h4 (by unfold IsPalPrime IsPal; decide)

/-! ## The orbits of the palindromes below 100 -/

lemma o_99 : next^[0] 99 = 99 := rfl

lemma o_88 : next^[1] 88 = 99 := by
  rw [Function.iterate_one]
  exact e_88_99

lemma o_77 : next^[2] 77 = 99 := by
  rw [show (2:ℕ) = 1 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_77_88]
  exact o_88

lemma o_66 : next^[3] 66 = 99 := by
  rw [show (3:ℕ) = 2 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_66_77]
  exact o_77

lemma o_55 : next^[4] 55 = 99 := by
  rw [show (4:ℕ) = 3 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_55_66]
  exact o_66

lemma o_44 : next^[5] 44 = 99 := by
  rw [show (5:ℕ) = 4 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_44_55]
  exact o_55

lemma o_33 : next^[6] 33 = 99 := by
  rw [show (6:ℕ) = 5 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_33_44]
  exact o_44

lemma o_22 : next^[7] 22 = 99 := by
  rw [show (7:ℕ) = 6 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_22_33]
  exact o_33

lemma o_11 : next^[8] 11 = 99 := by
  rw [show (8:ℕ) = 7 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_11_22]
  exact o_22

lemma o_9 : next^[7] 9 = 99 := by
  rw [show (7:ℕ) = 6 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_9_33]
  exact o_33

lemma o_8 : next^[8] 8 = 99 := by
  rw [show (8:ℕ) = 7 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_8_22]
  exact o_22

lemma o_7 : next^[3] 7 = 99 := by
  rw [show (3:ℕ) = 2 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_7_77]
  exact o_77

lemma o_6 : next^[9] 6 = 99 := by
  rw [show (9:ℕ) = 8 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_6_8]
  exact o_8

lemma o_5 : next^[5] 5 = 99 := by
  rw [show (5:ℕ) = 4 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_5_55]
  exact o_55

lemma o_4 : next^[10] 4 = 99 := by
  rw [show (10:ℕ) = 9 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_4_6]
  exact o_6

lemma o_3 : next^[10] 3 = 99 := by
  rw [show (10:ℕ) = 9 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_3_6]
  exact o_6

lemma o_2 : next^[11] 2 = 99 := by
  rw [show (11:ℕ) = 10 + 1 by norm_num, Function.iterate_add_apply, Function.iterate_one,
    e_2_4]
  exact o_4

/-- Every palindrome in `[2, 99]` is in the table. -/
lemma cover_dec : ∀ x ∈ Finset.Icc 2 99, IsPal x → x ∈ ({2,3,4,5,6,7,8,9,11,22,33,44,55,66,77,88,99} : Finset ℕ) := by
  intro x hx hpal
  have hxb := Finset.mem_Icc.mp hx
  obtain ⟨h1, h2⟩ := hxb
  interval_cases x <;> first
    | decide
    | exact absurd hpal (by unfold IsPal; decide)

lemma reaches_99 : ∀ y ∈ ({2,3,4,5,6,7,8,9,11,22,33,44,55,66,77,88,99} : Finset ℕ), ∃ i : ℕ, next^[i] y = 99 := by
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨11, o_2⟩
  · exact ⟨10, o_3⟩
  · exact ⟨10, o_4⟩
  · exact ⟨5, o_5⟩
  · exact ⟨9, o_6⟩
  · exact ⟨3, o_7⟩
  · exact ⟨8, o_8⟩
  · exact ⟨7, o_9⟩
  · exact ⟨8, o_11⟩
  · exact ⟨7, o_22⟩
  · exact ⟨6, o_33⟩
  · exact ⟨5, o_44⟩
  · exact ⟨4, o_55⟩
  · exact ⟨3, o_66⟩
  · exact ⟨2, o_77⟩
  · exact ⟨1, o_88⟩
  · exact ⟨0, rfl⟩

/-- Every palindrome `2 ≤ x < 100` reaches 99. -/
lemma reaches_99_of {x : ℕ} (hx2 : 2 ≤ x) (hlt : x < 100) (hpal : IsPal x) :
    ∃ i : ℕ, next^[i] x = 99 := by
  have hmem : x ∈ Finset.Icc 2 99 := by
    simp only [Finset.mem_Icc]
    omega
  exact reaches_99 x (cover_dec x hmem hpal)

/-- Coalescence below 100, proved. -/
theorem coalesces_below_100 {x : ℕ} (hx : 1 ≤ x) (hlt : x < 100) (hpal : IsPal x)
    (hp : ∃ p, IsPalPrime p ∧ p ∣ x) : ∃ i j : ℕ, next^[i] x = next^[j] 2 := by
  obtain ⟨p, hpp, hpd⟩ := hp
  have hx2 : 2 ≤ x := le_trans hpp.1.two_le (Nat.le_of_dvd (by omega) hpd)
  obtain ⟨i, hi⟩ := reaches_99_of hx2 hlt hpal
  exact ⟨i, 11, by rw [hi, o_2]⟩

end OMA.A082615

namespace OMA.R_oeis_a082615_R1

open OMA.S_oeis_a082615 (HasNext IsPal IsPalPrime next)

/-- Tail of continuation: from one successor onwards, every finite iterate has a successor. -/
def H1 : Prop :=
  ∀ x : ℕ, 1 ≤ x → IsPal x → (∃ p, IsPalPrime p ∧ p ∣ x) → HasNext x →
    ∀ i : ℕ, HasNext (next^[i] x)

/-- Coalescence for starts at least 100 (the part not settled by the finite computation). -/
def H2 : Prop :=
  ∀ x : ℕ, 100 ≤ x → IsPal x → (∃ p, IsPalPrime p ∧ p ∣ x) →
    ∃ i j : ℕ, next^[i] x = next^[j] 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082615.main := by
  intro h1 h2 x hx hpal hp
  refine ⟨fun i => ?_, ?_⟩
  · have h0 : HasNext x := OMA.A082615.hasNext_of_factor (by omega) hp
    exact h1 x hx hpal hp h0 i
  · by_cases hlt : x < 100
    · exact OMA.A082615.coalesces_below_100 hx hlt hpal hp
    · exact h2 x (by omega) hpal hp

end OMA.R_oeis_a082615_R1
