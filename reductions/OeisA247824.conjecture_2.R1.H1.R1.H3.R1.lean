import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! Split the semiprime correction P2 for x = 81744924555066 by blocks of 65,536 integers.
Write S for the primes p with 43399 < p ≤ 9041289 and t(p) = x/p. Every t(p) lies in
blocks 137 to 28738, so pi(t(p)) is the prime count below 128*65536 = 2^23, plus the
complete blocks from 128 up to the block of t(p), plus a prefix inside that block.
Summing over S and exchanging the order of summation, block b is counted once for each
p whose quotient lies in a later block. Each block range is self-contained: it needs
no absolute prime count at its end points, only a sieve of its own integers together
with the list of queried primes up to 9041289.
Credit: @7fff-zip -/

open Finset
namespace OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1

private lemma tele (W lo n : ℕ) :
    ∑ b ∈ Ico lo (lo+n), (Nat.primeCounting' ((b+1)*W) - Nat.primeCounting' (b*W)) =
      Nat.primeCounting' ((lo+n)*W) - Nat.primeCounting' (lo*W) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    have h1 := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W (show lo ≤ lo+n by omega))
    have h2 := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W (show lo+n ≤ lo+n+1 by omega))
    omega

-- One quotient: complete blocks before its block, plus the prefix inside its block.
private lemma single (W lo hi q T : ℕ) (hlo : lo ≤ q) (hhi : q < hi)
    (hT : Nat.primeCounting' (q*W) ≤ T) :
    ∑ b ∈ Ico lo hi,
      ((Nat.primeCounting' ((b+1)*W) - Nat.primeCounting' (b*W)) * (if b < q then 1 else 0)
        + (if q = b then T - Nat.primeCounting' (b*W) else 0))
      = T - Nat.primeCounting' (lo*W) := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)]
  have cut : (Ico lo hi).filter (fun b => b < q) = Ico lo (lo+(q-lo)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have e1 : ∑ b ∈ Ico lo hi,
      (Nat.primeCounting' ((b+1)*W) - Nat.primeCounting' (b*W)) * (if b < q then 1 else 0)
      = Nat.primeCounting' (q*W) - Nat.primeCounting' (lo*W) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, cut, tele, show lo+(q-lo) = q by omega]
  rw [e1]
  have mono := Nat.monotone_primeCounting' (Nat.mul_le_mul_right W hlo)
  omega

-- Exchange the sum over blocks with the sum over the queried primes.
private lemma swap_sum (S I : Finset ℕ) (c q : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ b ∈ I, (c b * (S.filter (fun p => b < q p)).card + ∑ p ∈ S.filter (fun p => q p = b), g p b)
      = ∑ p ∈ S, ∑ b ∈ I, (c b * (if b < q p then 1 else 0) + (if q p = b then g p b else 0)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter, Finset.sum_filter]

private lemma total (S : Finset ℕ) (x lo hi base : ℕ)
    (hb : Nat.primeCounting' (lo*65536) = base)
    (hq : ∀ p ∈ S, lo ≤ x/p/65536 ∧ x/p/65536 < hi) :
    ∑ b ∈ Ico lo hi,
      ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
          (S.filter (fun p => b < x/p/65536)).card
        + ∑ p ∈ S.filter (fun p => x/p/65536 = b),
            (Nat.primeCounting (x/p) - Nat.primeCounting' (b*65536)))
      = ∑ p ∈ S, (Nat.primeCounting (x/p) - base) := by
  subst hb
  refine (swap_sum S (Ico lo hi) _ (fun p => x/p/65536)
    (fun p b => Nat.primeCounting (x/p) - Nat.primeCounting' (b*65536))).trans ?_
  apply Finset.sum_congr rfl
  intro p hp
  refine single 65536 lo hi (x/p/65536) (Nat.primeCounting (x/p)) (hq p hp).1 (hq p hp).2 ?_
  have le : x/p/65536*65536 ≤ x/p+1 := (Nat.div_mul_le_self _ _).trans (Nat.le_succ _)
  exact Nat.monotone_primeCounting' le

-- Three consecutive ranges of blocks.
private lemma three (F : ℕ → ℕ) (a b c d A B C : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : ∑ i ∈ Ico a b, F i = A) (h2 : ∑ i ∈ Ico b c, F i = B) (h3 : ∑ i ∈ Ico c d, F i = C) :
    ∑ i ∈ Ico a d, F i = A + B + C := by
  rw [← Finset.sum_Ico_consecutive F (hab.trans hbc) hcd, ← Finset.sum_Ico_consecutive F hab hbc,
    h1, h2, h3]

-- Truncated subtraction inside a sum, for a constant and for a second summand.
private lemma shift_const (S : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ p ∈ S, c ≤ f p) :
    ∑ p ∈ S, (f p - c) + S.card * c = ∑ p ∈ S, f p := by
  rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p hp => Nat.sub_add_cancel (h p hp))

private lemma sub_split (S : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ p ∈ S, g p ≤ f p) :
    ∑ p ∈ S, (f p - g p) + ∑ p ∈ S, g p = ∑ p ∈ S, f p := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p hp => Nat.sub_add_cancel (h p hp))

-- The whole exchange for an abstract set of queried numbers; no closed term is evaluated.
private lemma core (S : Finset ℕ) (x A B C K base R T : ℕ)
    (hsq : ∀ p ∈ S, p ≤ x/p)
    (range : ∀ p ∈ S, 128 ≤ x/p/65536 ∧ x/p/65536 < 28740)
    (hcard : S.card = K) (hbase : Nat.primeCounting' 8388608 = base)
    (hrank : ∑ p ∈ S, Nat.primeCounting (p-1) = R)
    (h2 : ∑ b ∈ Ico 128 12992,
      ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
          (S.filter (fun p => b < x/p/65536)).card
        + ∑ p ∈ S.filter (fun p => x/p/65536 = b),
            (Nat.primeCounting (x/p) - Nat.primeCounting' (b*65536))) = A)
    (h3 : ∑ b ∈ Ico 12992 21504,
      ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
          (S.filter (fun p => b < x/p/65536)).card
        + ∑ p ∈ S.filter (fun p => x/p/65536 = b),
            (Nat.primeCounting (x/p) - Nat.primeCounting' (b*65536))) = B)
    (h4 : ∑ b ∈ Ico 21504 28740,
      ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
          (S.filter (fun p => b < x/p/65536)).card
        + ∑ p ∈ S.filter (fun p => x/p/65536 = b),
            (Nat.primeCounting (x/p) - Nat.primeCounting' (b*65536))) = C)
    (hfin : A + B + C + K*base = T + R) :
    ∑ p ∈ S, (Nat.primeCounting (x/p) - Nat.primeCounting (p-1)) = T := by
  have base' : Nat.primeCounting' (128*65536) = base := by
    rw [show (128*65536 : ℕ) = 8388608 by norm_num]
    exact hbase
  have all := total S x 128 28740 base base' range
  have pieces := three _ 128 12992 21504 28740 _ _ _ (by decide) (by decide) (by decide) h2 h3 h4
  have tot := pieces.symm.trans all
  have above : ∀ p ∈ S, base ≤ Nat.primeCounting (x/p) := by
    intro p hp
    have q := (range p hp).1
    have le : 128*65536 ≤ x/p+1 := by omega
    have mono := Nat.monotone_primeCounting' le
    exact base'.symm.le.trans mono
  have below : ∀ p ∈ S, Nat.primeCounting (p-1) ≤ Nat.primeCounting (x/p) := by
    intro p hp
    exact Nat.monotone_primeCounting ((Nat.sub_le p 1).trans (hsq p hp))
  have shifted := shift_const S (fun p => Nat.primeCounting (x/p)) base above
  have parts := sub_split S (fun p => Nat.primeCounting (x/p)) (fun p => Nat.primeCounting (p-1)) below
  rw [hcard] at shifted
  rw [hrank] at parts
  omega

/-- A table of the primes up to 9041289 gives the number of queried primes, the prime
count below 2^23, and the sum of the ranks pi(p-1) of the queried primes. -/
def H1 : Prop :=
  ((Nat.primesLE 9041289).filter (43399 < ·)).card = 600485 ∧
  Nat.primeCounting' 8388608 = 564163 ∧
  ∑ p ∈ (Nat.primesLE 9041289).filter (43399 < ·), Nat.primeCounting (p-1) = 183008011995

/-- Blocks 128 to 12991: primes in the block times the number of later quotients, plus
the prime counts from the start of the block up to each quotient inside it. -/
def H2 : Prop :=
  ∑ b ∈ Finset.Ico 128 12992,
    ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
        (((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => b < 81744924555066/p/65536)).card
      + ∑ p ∈ ((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => 81744924555066/p/65536 = b),
          (Nat.primeCounting (81744924555066/p) - Nat.primeCounting' (b*65536)))
    = 1447487310225

/-- The same sum over blocks 12992 to 21503. -/
def H3 : Prop :=
  ∑ b ∈ Finset.Ico 12992 21504,
    ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
        (((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => b < 81744924555066/p/65536)).card
      + ∑ p ∈ ((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => 81744924555066/p/65536 = b),
          (Nat.primeCounting (81744924555066/p) - Nat.primeCounting' (b*65536)))
    = 74078838528

/-- The same sum over blocks 21504 to 28739, which reach past the largest quotient. -/
def H4 : Prop :=
  ∑ b ∈ Finset.Ico 21504 28740,
    ((Nat.primeCounting' ((b+1)*65536) - Nat.primeCounting' (b*65536)) *
        (((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => b < 81744924555066/p/65536)).card
      + ∑ p ∈ ((Nat.primesLE 9041289).filter (43399 < ·)).filter
          (fun p => 81744924555066/p/65536 = b),
          (Nat.primeCounting (81744924555066/p) - Nat.primeCounting' (b*65536)))
    = 13573403402

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨hcard, hbase, hrank⟩ := h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_OeisA247824_conjecture_2_R1_H1_R1.H3
  have facts : ∀ p ∈ (Nat.primesLE 9041289).filter (43399 < ·),
      p ≤ 9041289 ∧ 43403 ≤ p := by
    intro p hp
    obtain ⟨mem, big⟩ := Finset.mem_filter.mp hp
    obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp mem
    refine ⟨le, ?_⟩
    have n0 : p ≠ 43400 := by rintro rfl; norm_num at prime
    have n1 : p ≠ 43401 := by rintro rfl; norm_num at prime
    have n2 : p ≠ 43402 := by rintro rfl; norm_num at prime
    omega
  have range : ∀ p ∈ (Nat.primesLE 9041289).filter (43399 < ·),
      128 ≤ 81744924555066/p/65536 ∧ 81744924555066/p/65536 < 28740 := by
    intro p hp
    obtain ⟨le, ge⟩ := facts p hp
    have pos : 0 < p := by omega
    have lower : 8388608 ≤ 81744924555066/p := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have upper : 81744924555066/p < 1883504640 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    constructor <;> omega
  have hsq : ∀ p ∈ (Nat.primesLE 9041289).filter (43399 < ·), p ≤ 81744924555066/p := by
    intro p hp
    obtain ⟨le, ge⟩ := facts p hp
    have pos : 0 < p := by omega
    have sq : p*p ≤ 81744924555066 := (Nat.mul_le_mul le le).trans (by norm_num)
    exact (Nat.le_div_iff_mul_le pos).mpr sq
  exact core ((Nat.primesLE 9041289).filter (43399 < ·)) 81744924555066
    1447487310225 74078838528 13573403402 600485 564163 183008011995 1690902959215
    hsq range hcard hbase hrank h2 h3 h4 (by norm_num)

end OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1
