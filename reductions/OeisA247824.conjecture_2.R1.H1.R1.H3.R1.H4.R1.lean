import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Pruned Prime-Band Reduction for `OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H4`

For blocks `b ∈ [21504, 28740)`, every prime `p > 57991` satisfies `p ≥ 58013`
and hence `81744924555066 / p / 65536 ≤ 21500 < 21504`. Thus only the `1,348` primes
`43399 < p ≤ 57991` contribute to the `7,236`-block sum in `H4`.

Exchanging the order of summation collapses the block sum to
`∑ p ∈ (Nat.primesLE 57991).filter (43399 < ·), (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144)`,
which we split into four balanced `337`-prime bands `H1..H4`.
-/

open Finset
namespace OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1

private lemma tele (W lo n : ℕ) :
    ∑ b ∈ Ico lo (lo + n), (Nat.primeCounting' ((b + 1) * W) - Nat.primeCounting' (b * W)) =
      Nat.primeCounting' ((lo + n) * W) - Nat.primeCounting' (lo * W) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    have h1 := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W (show lo ≤ lo + n by omega))
    have h2 := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W (show lo + n ≤ lo + n + 1 by omega))
    omega

private lemma single (W lo hi q T : ℕ) (hlo : lo ≤ q) (hhi : q < hi)
    (hT : Nat.primeCounting' (q * W) ≤ T) :
    ∑ b ∈ Ico lo hi,
      ((Nat.primeCounting' ((b + 1) * W) - Nat.primeCounting' (b * W)) * (if b < q then 1 else 0)
        + (if q = b then T - Nat.primeCounting' (b * W) else 0))
      = T - Nat.primeCounting' (lo * W) := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)]
  have cut : (Ico lo hi).filter (fun b => b < q) = Ico lo (lo + (q - lo)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have e1 : ∑ b ∈ Ico lo hi,
      (Nat.primeCounting' ((b + 1) * W) - Nat.primeCounting' (b * W)) * (if b < q then 1 else 0)
      = Nat.primeCounting' (q * W) - Nat.primeCounting' (lo * W) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, cut, tele, show lo + (q - lo) = q by omega]
  rw [e1]
  have mono := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W hlo)
  omega

private lemma swap_sum (S I : Finset ℕ) (c q : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ b ∈ I, (c b * (S.filter (fun p => b < q p)).card + ∑ p ∈ S.filter (fun p => q p = b), g p b)
      = ∑ p ∈ S, ∑ b ∈ I, (c b * (if b < q p then 1 else 0) + (if q p = b then g p b else 0)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter, Finset.sum_filter]

private lemma total_sum (S : Finset ℕ) (x lo hi base : ℕ)
    (hb : lo * 65536 = base)
    (hq : ∀ p ∈ S, lo ≤ x / p / 65536 ∧ x / p / 65536 < hi) :
    ∑ b ∈ Ico lo hi,
      ((Nat.primeCounting' ((b + 1) * 65536) - Nat.primeCounting' (b * 65536)) *
          (S.filter (fun p => b < x / p / 65536)).card
        + ∑ p ∈ S.filter (fun p => x / p / 65536 = b),
            (Nat.primeCounting (x / p) - Nat.primeCounting' (b * 65536)))
      = ∑ p ∈ S, (Nat.primeCounting (x / p) - Nat.primeCounting' base) := by
  subst hb
  refine (swap_sum S (Ico lo hi) _ (fun p => x / p / 65536)
    (fun p b => Nat.primeCounting (x / p) - Nat.primeCounting' (b * 65536))).trans ?_
  apply Finset.sum_congr rfl
  intro p hp
  refine single 65536 lo hi (x / p / 65536) (Nat.primeCounting (x / p)) (hq p hp).1 (hq p hp).2 ?_
  have le : x / p / 65536 * 65536 ≤ x / p + 1 := (Nat.div_mul_le_self _ _).trans (Nat.le_succ _)
  exact Nat.monotone_primeCounting' le

private lemma prime_le_57991_of_block_ge {p : ℕ} (hp : p.Prime)
    (hb : 21504 ≤ 81744924555066 / p / 65536) : p ≤ 57991 := by
  by_contra hgt
  have h58013 : 58013 ≤ p := by
    by_contra hlt
    have hlo : 57992 ≤ p := by omega
    have hhi : p ≤ 58012 := by omega
    interval_cases p <;> norm_num at hp
  have hdiv : 81744924555066 / p ≤ 81744924555066 / 58013 :=
    Nat.div_le_div_left h58013 (by norm_num)
  have hblk : 81744924555066 / p / 65536 ≤ 81744924555066 / 58013 / 65536 :=
    Nat.div_le_div_right hdiv
  have hval : 81744924555066 / 58013 / 65536 = 21500 := by norm_num
  omega

private lemma split_primesLE {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ p ∈ (Nat.primesLE c).filter (a < ·), f p =
      (∑ p ∈ (Nat.primesLE b).filter (a < ·), f p) +
        (∑ p ∈ (Nat.primesLE c).filter (b < ·), f p) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Nat.primesLE c).filter (a < ·)) (fun p => p ≤ b)]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨⟨_, hp⟩, ha⟩, hb⟩ => ⟨⟨hb, hp⟩, ha⟩,
      fun ⟨⟨hb, hp⟩, ha⟩ => ⟨⟨⟨hb.trans hbc, hp⟩, ha⟩, hb⟩⟩
  · congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, not_le]
    exact ⟨fun ⟨⟨⟨hc, hp⟩, _⟩, hb⟩ => ⟨⟨hc, hp⟩, hb⟩,
      fun ⟨⟨hc, hp⟩, hb⟩ => ⟨⟨⟨hc, hp⟩, lt_of_le_of_lt hab hb⟩, hb⟩⟩

/-- First 337-prime band `43399 < p ≤ 47129` (quotients in `[1,734,493,084, 1,883,393,418]`). -/
def H1 : Prop :=
  ∑ p ∈ (Nat.primesLE 47129).filter (43399 < ·),
    (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144) = 6333073885

/-- Second 337-prime band `47129 < p ≤ 50741` (quotients in `[1,611,023,128, 1,734,206,261]`). -/
def H2 : Prop :=
  ∑ p ∈ (Nat.primesLE 50741).filter (47129 < ·),
    (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144) = 4179884917

/-- Third 337-prime band `50741 < p ≤ 54413` (quotients in `[1,502,305,047, 1,610,642,211]`). -/
def H3 : Prop :=
  ∑ p ∈ (Nat.primesLE 54413).filter (50741 < ·),
    (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144) = 2336893454

/-- Fourth 337-prime band `54413 < p ≤ 57991` (quotients in `[1,409,613,984, 1,502,139,410]`). -/
def H4 : Prop :=
  ∑ p ∈ (Nat.primesLE 57991).filter (54413 < ·),
    (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144) = 723551146

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1.H4
  have hprune :
      ∑ b ∈ Finset.Ico 21504 28740,
        ((Nat.primeCounting' ((b + 1) * 65536) - Nat.primeCounting' (b * 65536)) *
            (((Nat.primesLE 9041289).filter (43399 < ·)).filter
              (fun p => b < 81744924555066 / p / 65536)).card
          + ∑ p ∈ ((Nat.primesLE 9041289).filter (43399 < ·)).filter
              (fun p => 81744924555066 / p / 65536 = b),
              (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' (b * 65536))) =
      ∑ b ∈ Finset.Ico 21504 28740,
        ((Nat.primeCounting' ((b + 1) * 65536) - Nat.primeCounting' (b * 65536)) *
            (((Nat.primesLE 57991).filter (43399 < ·)).filter
              (fun p => b < 81744924555066 / p / 65536)).card
          + ∑ p ∈ ((Nat.primesLE 57991).filter (43399 < ·)).filter
              (fun p => 81744924555066 / p / 65536 = b),
              (Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' (b * 65536))) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hb_ge : 21504 ≤ b := (Finset.mem_Ico.mp hb).1
    have hlt :
        (((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => b < 81744924555066 / p / 65536)) =
        (((Nat.primesLE 57991).filter (43399 < ·)).filter
          (fun p => b < 81744924555066 / p / 65536)) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨⟨_, hp⟩, hgt⟩, hq⟩
        exact ⟨⟨⟨prime_le_57991_of_block_ge hp (by omega), hp⟩, hgt⟩, hq⟩
      · rintro ⟨⟨⟨hle, hp⟩, hgt⟩, hq⟩
        exact ⟨⟨⟨by omega, hp⟩, hgt⟩, hq⟩
    have heq :
        (((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => 81744924555066 / p / 65536 = b)) =
        (((Nat.primesLE 57991).filter (43399 < ·)).filter
          (fun p => 81744924555066 / p / 65536 = b)) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨⟨_, hp⟩, hgt⟩, hq⟩
        exact ⟨⟨⟨prime_le_57991_of_block_ge hp (by omega), hp⟩, hgt⟩, hq⟩
      · rintro ⟨⟨⟨hle, hp⟩, hgt⟩, hq⟩
        exact ⟨⟨⟨by omega, hp⟩, hgt⟩, hq⟩
    rw [hlt, heq]
  have hrange : ∀ p ∈ (Nat.primesLE 57991).filter (43399 < ·),
      21504 ≤ 81744924555066 / p / 65536 ∧ 81744924555066 / p / 65536 < 28740 := by
    intro p hp
    obtain ⟨mem, big⟩ := Finset.mem_filter.mp hp
    obtain ⟨hle, prime⟩ := Nat.mem_primesLE.mp mem
    have h43403 : 43403 ≤ p := by
      have n0 : p ≠ 43400 := by rintro rfl; norm_num at prime
      have n1 : p ≠ 43401 := by rintro rfl; norm_num at prime
      have n2 : p ≠ 43402 := by rintro rfl; norm_num at prime
      omega
    have hpos : 0 < p := by omega
    have hlo : 1409286144 ≤ 81744924555066 / p :=
      (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hhi : 81744924555066 / p < 1883504640 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    constructor <;> omega
  rw [hprune, total_sum _ 81744924555066 21504 28740 1409286144 (by norm_num) hrange]
  let f : ℕ → ℕ := fun p => Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144
  change ∑ p ∈ (Nat.primesLE 57991).filter (43399 < ·), f p = 13573403402
  rw [split_primesLE (a := 43399) (b := 47129) (c := 57991) (by omega) (by omega) f]
  rw [split_primesLE (a := 47129) (b := 50741) (c := 57991) (by omega) (by omega) f]
  rw [split_primesLE (a := 50741) (b := 54413) (c := 57991) (by omega) (by omega) f]
  change (∑ p ∈ (Nat.primesLE 47129).filter (43399 < ·), f p) +
      ((∑ p ∈ (Nat.primesLE 50741).filter (47129 < ·), f p) +
        ((∑ p ∈ (Nat.primesLE 54413).filter (50741 < ·), f p) +
          ∑ p ∈ (Nat.primesLE 57991).filter (54413 < ·), f p)) = 13573403402
  rw [h1, h2, h3, h4]

end OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1
