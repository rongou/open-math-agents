import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1
import Mathlib

/-!
Group the primes by the base-two logarithm of their predecessors. The upper endpoint
of a single group bounds all its primes and is at most twice each predecessor.
The constant multiplier then gives a contribution of at least the divisor count
of the original integer for each prime in the group.

The totient estimate is adapted from the merged proof
proofs/Erdos977.erdos_977.variants.stewart.R1.H3.lean, credited to @dries, Apache-2.0.
-/

open Finset

private theorem totient_bound (n : ℕ) (hn : 0 < n) :
    n ≤ n.totient * (Nat.log 2 n + 1) := by
  have h : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s ha ih =>
      intro hp
      have hs := Finset.card_le_card fun q hq =>
        Finset.mem_Ico.2 ⟨(hp q (by simp [hq])).two_le, ha q hq⟩
      have h1 := ih fun q hq => hp q (by simp [hq])
      have h2 := (hp a (by simp)).two_le
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have hn : b + 1 ∉ s := fun h => (ha _ h).false
      simp only [Finset.prod_insert hn, Finset.card_insert_of_notMem hn, Nat.card_Ico,
        Nat.add_sub_cancel] at *
      have : s.card + 1 ≤ b := by omega
      nlinarith [Nat.mul_le_mul_right (∏ p ∈ s, (p - 1)) this]
  have h3 := Nat.totient_mul_prod_primeFactors n
  have h4 : n.primeFactors.card ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two
    (((Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans'
      (by simp)).trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))
  refine Nat.le_of_mul_le_mul_right ?_ (Finset.prod_pos (s := n.primeFactors) fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  rw [← h3, mul_assoc]
  exact Nat.mul_le_mul_left _ ((h _ fun p => Nat.prime_of_mem_primeFactors).trans
    (Nat.mul_le_mul_right _ (by omega)))

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1.H1 := by
  intro k m hk L T P hmass
  let bin (p : ℕ) := Nat.log 2 (p - 1)
  have parts (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p - 1 ∣ k :=
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have maps (p : ℕ) (hp : p ∈ P) : bin p ∈ range L :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_dvd hk (parts p hp).2)))
  have mass : (range L).card * (4 * L * m) < P.card := by
    rw [card_range]
    convert hmass using 1
    ring
  obtain ⟨j, _, hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps mass
  let S := P.filter (fun p ↦ bin p = j)
  let D := S.image (fun p ↦ p - 1)
  let x := 2 ^ (j + 1)
  let u := k.divisors.card
  let a := 2 * L * u
  have mu : 0 < u := card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hk.ne'⟩⟩
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p - 1 ∣ k ∧ Nat.log 2 (p - 1) = j :=
    ⟨(parts _ (mem_filter.mp hp).1).1, (parts _ (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have cardD : D.card = S.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    have := (hS p hp).1.two_le
    have := (hS q hq).1.two_le
    change p - 1 = q - 1 at he
    omega
  have dataD (d : ℕ) (hd : d ∈ D) :
      0 < d ∧ d ∣ k ∧ x ≤ 2 * d ∧
      1 ≤ ((Nat.primesLE x).filter (fun p ↦ d ∣ p - 1)).card := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨prime, dvd, log_eq⟩ := hS p hp
    have pos : 0 < p - 1 := Nat.sub_pos_of_lt prime.one_lt
    have lo := Nat.pow_log_le_self 2 pos.ne'
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
    rw [log_eq] at lo hi
    refine ⟨pos, dvd, ?_, card_pos.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, prime⟩,
      dvd_rfl⟩⟩⟩
    · dsimp [x]
      rw [pow_succ]
      omega
    · change p ≤ 2 ^ (j + 1)
      omega
  refine ⟨x, D, fun _ ↦ a, ?_, ?_⟩
  · intro d hd
    obtain ⟨pos, dvd, hx, _⟩ := dataD d hd
    exact ⟨pos, dvd, (Nat.mul_le_mul_left a hx).trans_eq (by dsimp [a, T, u]; ring)⟩
  · have term (d : ℕ) (hd : d ∈ D) :
        u ≤ (a * d.totient / d - d.divisors.card) *
          ((Nat.primesLE x).filter (fun p ↦ d ∣ p - 1)).card := by
      obtain ⟨pos, dvd, _, hc⟩ := dataD d hd
      have hφ : d ≤ d.totient * L := (totient_bound d pos).trans
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_of_dvd hk dvd))))
      have hquot : 2 * u ≤ a * d.totient / d := by
        apply (Nat.le_div_iff_mul_le pos).mpr
        calc
          2 * u * d ≤ 2 * u * (d.totient * L) := Nat.mul_le_mul_left _ hφ
          _ = a * d.totient := by dsimp [a]; ring
      have hcard : d.divisors.card ≤ u := card_le_card (Nat.divisors_subset_of_dvd hk.ne' dvd)
      exact (Nat.le_mul_of_pos_right _ hc).trans' (by omega)
    calc
      T * m = (4 * L * m) * u := by dsimp [T, u]; ring
      _ < D.card * u := Nat.mul_lt_mul_of_pos_right (by simpa only [cardD] using hj) mu
      _ = ∑ _d ∈ D, u := by simp
      _ ≤ _ := sum_le_sum term
