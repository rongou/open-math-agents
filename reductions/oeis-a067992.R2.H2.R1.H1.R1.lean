import OMAReductions.R_oeis_a067992_R2_H2_R1
import Mathlib

/-!
All four multipliers have totient four. Full periods therefore give
the required growth by supermultiplicativity. Even within the first
period, five complete blocks of length u suffice. For the larger
multipliers the surplus after one period absorbs any initial segment
of length at most u.
-/
-- Source: reductions/oeis-a067992.R2.H2.R1.lean
namespace OMA.R_oeis_a067992_R2_H2_R1_H1_R1

open Finset

private def cnt (a n : ℕ) := ((range n).filter (Nat.Coprime a)).card

private theorem mono (a : ℕ) {v w : ℕ} (h : v ≤ w) : cnt a v ≤ cnt a w := by
  apply card_le_card
  intro i hi
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) h), hc⟩

private theorem period (a n : ℕ) : cnt a (n + a) = cnt a n + a.totient := by
  unfold cnt
  rw [range_eq_Ico, range_eq_Ico,
    ← Ico_union_Ico_eq_Ico (Nat.zero_le n) (Nat.le_add_right n a), filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
    Nat.filter_coprime_Ico_eq_totient]

private theorem blocks (a n k : ℕ) :
    cnt a (n + k * a) = cnt a n + k * a.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, period, ih, Nat.succ_mul, add_assoc]

private theorem complete (a k : ℕ) : cnt a (k * a) = k * a.totient := by
  have h0 : cnt a 0 = 0 := by simp [cnt]
  simpa only [h0, zero_add] using blocks a 0 k

private theorem middle {d u v : ℕ} (hu : 0 < u) (hv : 5 * u ≤ v) (hvd : v ≤ d * u)
    (h4 : 4 * u.totient ≤ (d * u).totient) :
    2 * cnt u v + 2 * cnt (d * u) v ≤ cnt (d * u) (d * v) := by
  let k := v / u
  have hk : 5 ≤ k := (Nat.le_div_iff_mul_le hu).mpr hv
  have hl : k * u ≤ v := Nat.div_mul_le_self v u
  have hh : v ≤ (k + 1) * u := by
    have he := Nat.mod_add_div v u
    rw [Nat.mul_comm u (v / u)] at he
    have := Nat.mod_lt v hu
    rw [add_mul, one_mul]
    unfold k
    omega
  have hA := mono u hh
  rw [complete] at hA
  have hB : cnt (d * u) v ≤ (d * u).totient := mono (d * u) hvd
  have hC := mono (d * u) (show k * (d * u) ≤ d * v by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left d hl)
  rw [complete] at hC
  refine le_trans ?_ hC
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hA) (Nat.mul_le_mul_left 2 hB)) ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr]
  nlinarith only [h4, Nat.mul_le_mul_left r h4, Nat.zero_le (r * u.totient)]

/-- The short initial window for multiplier five. -/
def H1 : Prop :=
  ∀ u v : ℕ, 2 ≤ u → u < v → v ≤ 6 * u → Nat.Coprime u v →
    2 * cnt u v + 2 * cnt (5 * u) v ≤ cnt (5 * u) (5 * v)

/-- The first four blocks above u for the larger multipliers. -/
def H2 : Prop :=
  ∀ d u v : ℕ, d ∈ ({8, 10, 12} : Finset ℕ) → 2 ≤ u → u < v → v < 5 * u →
    Nat.Coprime u v →
    2 * cnt u v + 2 * cnt (d * u) v ≤ cnt (d * u) (d * v)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a067992_R2_H2_R1.H1 := by
  intro h1 h2 d u v hd hu
  have ht : d.totient = 4 := by
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  have h4 := Nat.totient_super_multiplicative d u
  rw [ht] at h4
  have hd' : d = 5 ∨ 8 ≤ d := by
    simp only [mem_insert, mem_singleton] at hd
    omega
  have hp : 0 < d * u := Nat.mul_pos (by omega) (by omega)
  change u < v → Nat.Coprime u v →
    2 * cnt u v + 2 * cnt (d * u) v ≤ cnt (d * u) (d * v)
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro huv hcop
    by_cases hv : v ≤ d * u
    · by_cases hsmall : v < 5 * u
      · rcases hd' with rfl | hlarge
        · exact h1 u v hu huv (by omega) hcop
        · refine h2 d u v ?_ hu huv hsmall hcop
          simp only [mem_insert, mem_singleton] at hd ⊢
          omega
      · exact middle (by omega) (by omega) hv h4
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + d * u := ⟨v - d * u, by omega⟩
      have hc := (Nat.coprime_add_mul_right_right u w d).mp hcop
      by_cases hw : u < w
      · have hi := ih w (by omega) hw hc
        rw [mul_add d w, blocks u w d, period (d * u) w, blocks (d * u) (d * w) d]
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      · rcases hd' with rfl | hlarge
        · exact h1 u _ hu huv (by omega) hcop
        have hA : cnt u w ≤ u.totient := mono u (by omega)
        have hB : cnt (d * u) w ≤ cnt u w := by
          apply card_le_card
          intro j hj
          obtain ⟨hj, hjc⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨hj, hjc.coprime_dvd_left (dvd_mul_left u d)⟩
        rw [mul_add d w, blocks u w d, period (d * u) w, blocks (d * u) (d * w) d]
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega

end OMA.R_oeis_a067992_R2_H2_R1_H1_R1
