import FormalConjectures.ErdosProblems.«1074»
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Erdős 1074(i) via truncated squarefree divisor moments

Author: Ethan
Credit: @Ethant35

Write F = m! + 1 and t = p - m - 1. A prime factor of F outside the
class 1 modulo m forces one with p² ≤ F. For k positive, at most N/(4k)
integers m below N have a witness with k t² ≤ m. Indeed Wilson
reflection puts every such p at fixed positive t among the divisors
of t! - (-1)^t, and p > t² bounds their number strictly below t/2.

Retain the primes between these two cutoffs. Let R be the fraction of
their squarefree subset products equal to 1 modulo m. A single prime
outside that class forces R ≤ 1/2 by pairing subsets. Consequently the
average of 1 - R^k approximates the EHS proportion uniformly in N with
error at most 1/(4k) + 2^(-k).

The first two statements are proved here. It remains to establish
convergence of the averages in the third for unbounded fixed k.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R3

open Nat Finset Filter
open scoped BigOperators Nat Topology Classical

/-- The total cost of removing short positive Wilson tails. -/
def H1 : Prop :=
  ∀ k N : ℕ, 0 < k →
    4 * k * ((range N).filter (fun m => ∃ p : ℕ,
      p.Prime ∧ p ∣ m ! + 1 ∧ m + 1 < p ∧ k * (p - 1 - m)^2 ≤ m)).card ≤ N

/-- A uniform gap in the fraction of products in one residue class. -/
def H2 : Prop :=
  ∀ (m : ℕ) (P : Finset ℕ), (∃ p ∈ P, ¬ p ≡ 1 [MOD m]) →
    2 * (P.powerset.filter (fun A => (∏ p ∈ A, p) ≡ 1 [MOD m])).card ≤ P.powerset.card

/-- A fixed-order mean problem on a restricted range of prime factors.
The limiting constants need not be known or agree for different orders. -/
def H3 : Prop :=
  ∀ L : ℕ, ∃ k : ℕ, L < k ∧ ∃ c : ℝ, Tendsto (fun N : ℕ =>
    (∑ m ∈ range N,
      let P := (m ! + 1).primeFactors.filter (fun p =>
        p^2 ≤ m ! + 1 ∧ m < k * (p - 1 - m)^2)
      let R := ((P.powerset.filter (fun A => (∏ p ∈ A, p) ≡ 1 [MOD m])).card : ℝ) /
        P.powerset.card
      (1 - R^k)) / N) atTop (𝓝 c)

section ShortTails

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1074.erdos_1074.parts.i.R1.H2.R1.lean#L12-L35 (via LTS Wiki)
private theorem tail_factorial_mod {p m : ℕ} (hm : m < p) :
    ((p-1) ! : ZMod p) =
      (m ! : ZMod p) * ((-1 : ZMod p)^(p-1-m)) * ((p-1-m) ! : ZMod p) := by
  let d := p-1-m
  have hsplit : m+d = p-1 := by dsimp [d]; omega
  let F := fun i : ℕ => -(↑(i+1) : ZMod p)
  have htail : ((m+1).ascFactorial d : ZMod p) = ∏ i ∈ range d, F i := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod, ← Finset.prod_range_reflect F]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp [F]
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add]
    have he : (m + 1 + i) + (d - 1 - i + 1) = p := by omega
    rw [he, ZMod.natCast_self]
  have hprod : (∏ i ∈ range d, F i) = (-1 : ZMod p)^d * (d ! : ZMod p) := by
    have hconst : (∏ _i ∈ range d, (-1 : ZMod p)) = (-1 : ZMod p)^d := by simp
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, ← hconst, ← Finset.prod_mul_distrib]
    simp [F]
  calc
    ((p-1) ! : ZMod p) = (m ! : ZMod p) * ((m+1).ascFactorial d : ZMod p) := by
      rw [← Nat.cast_mul, Nat.factorial_mul_ascFactorial, hsplit]
    _ = _ := by rw [htail, hprod, mul_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1074.erdos_1074.parts.i.R1.H2.R1.lean#L37-L59 (via LTS Wiki)
private theorem factorial_divisor_wilson_tail {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    p ∣ m ! + 1 ↔ ((p-1-m) ! : ZMod p) = (-1 : ZMod p)^(p-1-m) := by
  let : Fact p.Prime := ⟨hp⟩
  let d := p-1-m
  have h := tail_factorial_mod hm
  change ((p-1) ! : ZMod p) = (m ! : ZMod p) * (-1)^d * (d ! : ZMod p) at h
  rw [ZMod.wilsons_lemma] at h
  have hun : ((-1 : ZMod p)^d) * (-1)^d = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro hz
    have hh : (m ! : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hh, mul_assoc, neg_one_mul] at h
    have he : (-1 : ZMod p)^d * (d ! : ZMod p) = 1 := by linear_combination h
    calc
      (d ! : ZMod p) = (-1 : ZMod p)^d * ((-1 : ZMod p)^d * (d ! : ZMod p)) := by
        rw [← mul_assoc, hun, one_mul]
      _ = (-1 : ZMod p)^d := by rw [he, mul_one]
  · intro he
    rw [he, mul_assoc, hun, mul_one] at h
    rw [← h, neg_add_cancel]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1074.erdos_1074.parts.i.R1.H2.R1.lean#L63-L68 (via LTS Wiki)
private theorem prime_gt_of_factorial_add_one {p m : ℕ} (hp : p.Prime) (hd : p ∣ m !+1) :
    m < p := by
  by_contra! h
  have hf : p ∣ m ! := Nat.dvd_factorial hp.pos h
  have hone : p ∣ 1 := by simpa using Nat.dvd_sub hd hf
  exact hp.ne_one (Nat.dvd_one.mp hone)

private lemma factorial_strict {t : ℕ} (ht : 1 < t) : t ! < t ^ t := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  rw [factorial_succ, pow_succ']
  exact Nat.mul_lt_mul_of_pos_left ((Nat.factorial_le_pow u).trans_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self u) (by omega : u ≠ 0))) (Nat.succ_pos u)

/-- At a fixed positive tail t the possible primes divide a single
small nonzero integer. -/
lemma tail_divisor {t : ℕ} (ht : 1 < t) :
    ∃ a : ℕ, 0 < a ∧ a ≤ t ^ t ∧ ∀ m : ℕ, (m + t + 1).Prime →
      m + t + 1 ∣ m ! + 1 → m + t + 1 ∣ a := by
  have hu := factorial_strict ht
  have hl : 1 < t ! := lt_of_lt_of_le ht (Nat.self_le_factorial t)
  have h (m : ℕ) (hp : (m + t + 1).Prime) (hd : m + t + 1 ∣ m ! + 1) :
      (t ! : ZMod (m + t + 1)) = (-1) ^ t := by
    have hw := (factorial_divisor_wilson_tail hp (by omega : m < m + t + 1)).mp hd
    rwa [show m + t + 1 - 1 - m = t by omega] at hw
  rcases Nat.even_or_odd t with he | ho
  · refine ⟨(t !) - 1, by omega, by omega, ?_⟩
    intro m hp hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hl.le, Nat.cast_one, h m hp hd,
      he.neg_one_pow, sub_self]
  · refine ⟨t ! + 1, by omega, hu, ?_⟩
    intro m hp hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, h m hp hd,
      ho.neg_one_pow, neg_add_cancel]

lemma tail_card {t : ℕ} (ht : 0 < t) (A : Finset ℕ)
    (h : ∀ m ∈ A, (m + t + 1).Prime ∧ m + t + 1 ∣ m ! + 1 ∧ t^2 ≤ m) :
    2 * A.card ≤ t - 1 := by
  by_cases hne : A.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have ht1 : 1 < t := by
    by_contra! hb
    obtain rfl : t = 1 := by omega
    obtain ⟨m, hm⟩ := hne
    obtain ⟨hp, hd, hsq⟩ := h m hm
    have hw := (factorial_divisor_wilson_tail hp (by omega : m < m + 1 + 1)).mp hd
    rw [show m + 1 + 1 - 1 - m = 1 by omega, factorial_one, Nat.cast_one, pow_one] at hw
    have htwo : m + 1 + 1 ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat, ← one_add_one_eq_two]
      exact eq_neg_iff_add_eq_zero.mp hw
    have := Nat.le_of_dvd (by decide : 0 < 2) htwo
    norm_num at hsq
    omega
  obtain ⟨a, ha, hau, hd⟩ := tail_divisor ht1
  let P := A.image (fun m => m + t + 1)
  have hcard : P.card = A.card := Finset.card_image_iff.mpr
    (by intro u _ v _ he; dsimp at he; omega)
  have hsub : P ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpr, hdv, _⟩ := h m hm
    exact hpr.mem_primeFactors (hd m hpr hdv) ha.ne'
  have hprod : ∏ p ∈ P, p ∣ a := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    (Nat.prod_primeFactors_dvd _)
  have hlt : t ^ (2 * A.card) < t ^ t := by
    calc
      t ^ (2 * A.card) = ∏ _p ∈ P, t ^ 2 := by rw [prod_const, hcard, pow_mul]
      _ < ∏ p ∈ P, p := by
        apply Finset.prod_lt_prod_of_nonempty (fun p _ => by positivity) _ (hne.image _)
        intro p hp
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
        have := (h m hm).2.2
        omega
      _ ≤ a := Nat.le_of_dvd ha hprod
      _ ≤ t ^ t := hau
  have := (Nat.pow_lt_pow_iff_right ht1).mp hlt
  omega

theorem short_tail_bound : H1 := by
  intro k N hk
  let T := (N / k).sqrt
  let A := fun j : ℕ => (range N).filter (fun m =>
    (m + (j+1) + 1).Prime ∧ m + (j+1) + 1 ∣ m ! + 1 ∧ (j+1)^2 ≤ m)
  have ha (j : ℕ) : 2 * (A j).card ≤ j := by
    exact tail_card (Nat.succ_pos j) (A j) (fun _ hm => (mem_filter.mp hm).2)
  have hcard : 4 * ((range T).biUnion A).card ≤ T ^ 2 := by
    have hsum : 2 * ((range T).biUnion A).card ≤ ∑ j ∈ range T, j := by
      refine le_trans (Nat.mul_le_mul_left _ Finset.card_biUnion_le) ?_
      rw [Finset.mul_sum]
      exact sum_le_sum (fun j _ => ha j)
    rw [sum_range_id] at hsum
    have hle := Nat.mul_le_mul_left T (Nat.sub_le T 1)
    rw [sq]
    omega
  have hT : T ^ 2 * k ≤ N := by
    rw [sq]; exact (Nat.le_div_iff_mul_le hk).mp (Nat.sqrt_le _)
  rw [mul_comm 4 k, mul_assoc, mul_comm k]
  refine le_trans (Nat.mul_le_mul_right k (le_trans (Nat.mul_le_mul_left 4
    (Finset.card_le_card ?_)) hcard)) hT
  intro m hm
  obtain ⟨hmN, p, hp, hd, hgt, hgap⟩ := mem_filter.mp hm
  let t := p - 1 - m
  have ht : 0 < t := by dsimp [t]; omega
  have htm : t ^ 2 ≤ m := (Nat.le_mul_of_pos_left _ hk).trans hgap
  have htn : t ≤ T := by
    rw [show T = (N / k).sqrt from rfl, Nat.le_sqrt, Nat.le_div_iff_mul_le hk,
      mul_comm, ← sq]
    exact hgap.trans (mem_range.mp hmN).le
  refine mem_biUnion.mpr ⟨t-1, mem_range.mpr (by omega), mem_filter.mpr ⟨hmN, ?_⟩⟩
  dsimp [t] at *
  rw [show p - 1 - m - 1 + 1 = p - 1 - m by omega,
    show m + (p-1-m) + 1 = p by omega]
  exact ⟨hp, hd, htm⟩

end ShortTails

section Divisors

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H3.R1.H2.R1.lean#L228-L236 (via LTS Wiki)
theorem one_mod_of_prime_factors {d n : ℕ} (nz : n≠0)
    (pr : ∀ t : ℕ, t.Prime → t∣n → Nat.ModEq d t 1) : Nat.ModEq d n 1 := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => rfl
  | prime_mul p n pp ih =>
    have hn := ih (by intro h; simp [h] at nz)
      (fun t pt dv => pr t pt (dv.trans (dvd_mul_left n p)))
    simpa only [mul_one] using (pr p pp (dvd_mul_right p n)).mul hn

/-- A bad prime can always be found in the lower half on the log scale. -/
lemma small_witness {m : ℕ} (hm : m ∈ Erdos1074.EHSNumbers) :
    ∃ p ∈ (m ! + 1).primeFactors, ¬ p ≡ 1 [MOD m] ∧ p^2 ≤ m ! + 1 ∧ m + 1 < p := by
  obtain ⟨hm1, p, hp, hn, hd⟩ := hm
  have h0 : m ! + 1 ≠ 0 := by omega
  have he : m ! + 1 ≡ 1 [MOD m] := by
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_factorial hm1 le_rfl)).add_right 1
  have hgt {q : ℕ} (hq : q.Prime) (hqn : ¬ q ≡ 1 [MOD m]) (hqd : q ∣ m ! + 1) :
      m + 1 < q := by
    have hqm : m < q := by
      by_contra! h
      have hdiv := Nat.dvd_factorial hq.pos h
      exact hq.not_dvd_one (by simpa using Nat.dvd_sub hqd hdiv)
    have hneq : q ≠ m + 1 := by
      intro h
      apply hqn
      rw [h]
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)).add_right 1
    omega
  by_cases hsmall : p^2 ≤ m ! + 1
  · exact ⟨p, hp.mem_primeFactors hd h0, hn, hsmall, hgt hp hn hd⟩
  obtain ⟨b, hb⟩ := hd
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hb ▸ h0)
  have hbne : ¬ b ≡ 1 [MOD m] := by
    intro h
    rw [hb] at he
    apply hn
    exact (show p * b ≡ p [MOD m] by simpa using h.mul_left p).symm.trans he
  obtain ⟨q, hq, hqd, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ b ∧ ¬ q ≡ 1 [MOD m] := by
    by_contra! h
    exact hbne (one_mod_of_prime_factors hb0 h)
  have hqF : q ∣ m ! + 1 := hb ▸ dvd_mul_of_dvd_right hqd p
  have hqb := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hqd
  have hbp : b < p := by
    rw [hb, sq] at hsmall
    exact (Nat.lt_of_mul_lt_mul_left (lt_of_not_ge hsmall))
  refine ⟨q, hq.mem_primeFactors hqF h0, hqn, ?_, hgt hq hqn hqF⟩
  rw [hb, sq]
  exact Nat.mul_le_mul (by omega) hqb

/-- Pair each subset avoiding p with the subset obtained by adjoining p.
The two products cannot both be one modulo m. -/
theorem subset_gap : H2 := by
  rintro m P ⟨p, hp, hn⟩
  let S := P.erase p
  have hps : p ∉ S := notMem_erase _ _
  have hP : P = insert p S := (insert_erase hp).symm
  let F := fun A : Finset ℕ => if (∏ q ∈ A, q) ≡ 1 [MOD m] then (1 : ℕ) else 0
  have hpair (A : Finset ℕ) (hA : A ∈ S.powerset) : F A + F (insert p A) ≤ 1 := by
    have hpa : p ∉ A := fun h => hps (mem_powerset.mp hA h)
    dsimp only [F]
    rw [prod_insert hpa]
    split_ifs with h h' h' <;> try omega
    apply (hn _).elim
    have he := h.mul_left p
    rw [mul_one] at he
    exact he.symm.trans h'
  rw [hP, card_filter, sum_powerset_insert hps, ← Finset.sum_add_distrib]
  have hh : ∑ A ∈ S.powerset, (F A + F (insert p A)) ≤ S.powerset.card := by
    simpa using Finset.sum_le_sum hpair
  rw [card_powerset, card_insert_of_notMem hps, pow_succ, mul_comm _ 2, ← card_powerset]
  exact Nat.mul_le_mul_left _ hh

lemma all_one {m : ℕ} {P : Finset ℕ} (h : ∀ p ∈ P, p ≡ 1 [MOD m]) :
    (P.powerset.filter (fun A => (∏ p ∈ A, p) ≡ 1 [MOD m])) = P.powerset := by
  apply filter_true_of_mem
  intro A hA
  have hgood : ∀ p ∈ A, p ≡ 1 [MOD m] := fun p hp => h p (mem_powerset.mp hA hp)
  clear hA
  induction A using Finset.induction_on with
  | empty => rw [prod_empty]
  | @insert a A ha ih =>
    rw [prod_insert ha]
    have he := (hgood a (mem_insert_self ..)).mul
      (ih (fun p hp => hgood p (mem_insert_of_mem hp)))
    simpa only [mul_one] using he

end Divisors

section Moments

private lemma product_error (gap : H2) (k m : ℕ) :
    let P := (m ! + 1).primeFactors.filter (fun p =>
      p^2 ≤ m ! + 1 ∧ m < k * (p - 1 - m)^2)
    let R := ((P.powerset.filter (fun A => (∏ p ∈ A, p) ≡ 1 [MOD m])).card : ℝ) /
      P.powerset.card
    let e := (if m ∈ Erdos1074.EHSNumbers then (1 : ℝ) else 0) - (1 - R^k)
    0 ≤ e ∧ e ≤ (if ∃ p : ℕ, p.Prime ∧ p ∣ m ! + 1 ∧ m + 1 < p ∧
      k * (p - 1 - m)^2 ≤ m then (1 : ℝ) else 0) + (1/2 : ℝ)^k := by
  intro P R e
  have hc : (0 : ℝ) < P.powerset.card := by rw [card_powerset]; positivity
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hr1 : R ≤ 1 := by
    apply (div_le_iff₀ hc).mpr
    rw [one_mul]
    exact_mod_cast Finset.card_filter_le _ _
  dsimp only [e]
  by_cases hm : m ∈ Erdos1074.EHSNumbers
  · rw [if_pos hm, sub_sub_cancel]
    refine ⟨by positivity, ?_⟩
    split_ifs with hshort
    · exact (pow_le_one₀ hr hr1).trans (le_add_of_nonneg_right (by positivity))
    rw [zero_add]
    apply pow_le_pow_left₀ hr _ k
    obtain ⟨p, hp, hbad, hsmall, hgt⟩ := small_witness hm
    have hpP : p ∈ P := by
      apply mem_filter.mpr
      refine ⟨hp, hsmall, lt_of_not_ge (fun h => hshort ?_)⟩
      exact ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hgt, h⟩
    have he := gap m P ⟨p, hpP, hbad⟩
    apply (div_le_iff₀ hc).mpr
    exact (show ∀ a b : ℕ, 2*a ≤ b → (a : ℝ) ≤ 1 / 2 * b by
      intro a b h
      have h' : 2*(a : ℝ) ≤ b := by exact_mod_cast h
      linarith) _ _ he
  · have hall : ∀ p ∈ P, p ≡ 1 [MOD m] := by
      intro p hp
      obtain ⟨hp', hsq, _⟩ := mem_filter.mp hp
      obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp'
      have hm1 : 1 ≤ m := by
        by_contra! h
        obtain rfl : m = 0 := by omega
        norm_num at hsq
        nlinarith [hpp.two_le]
      exact Classical.byContradiction fun h => hm ⟨hm1, p, hpp, h, hd⟩
    have he : R = 1 := by
      dsimp only [R]
      rw [all_one hall, div_self hc.ne']
    rw [if_neg hm, he, one_pow, sub_self, sub_self]
    exact ⟨le_rfl, by split_ifs <;> positivity⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos1074.erdos_1074.parts.i.R1.H1.lean#L19-L26 (via LTS Wiki)
lemma ncard_S_eq (S : Set ℕ) {inst : DecidablePred (· ∈ S)} (x : ℕ) :
    ((S ∩ Set.univ) ∩ Set.Iio x).ncard = ((Finset.range x).filter (· ∈ S)).card := by
  have h : ((S ∩ Set.univ) ∩ Set.Iio x) =
      (((Finset.range x).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext y
    simp
    tauto
  rw [h, Set.ncard_coe_finset]

/-- The finite error estimate is uniform in the size of the sample. -/
theorem moment_bound (ht : H1) (hg : H2) {k N : ℕ} (hk : 0 < k) (hn : 0 < N) :
    let P := fun m : ℕ => (m ! + 1).primeFactors.filter (fun p =>
      p^2 ≤ m ! + 1 ∧ m < k * (p - 1 - m)^2)
    let R := fun m : ℕ =>
      (((P m).powerset.filter (fun A => (∏ p ∈ A, p) ≡ 1 [MOD m])).card : ℝ) /
        (P m).powerset.card
    |Erdos1074.EHSNumbers.partialDensity Set.univ N -
      (∑ m ∈ range N, (1 - (R m)^k)) / N| ≤ 1 / (4 * (k : ℝ)) + (1/2 : ℝ)^k := by
  intro P R
  let S := fun m : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ m ! + 1 ∧ m + 1 < p ∧
    k * (p - 1 - m)^2 ≤ m
  let e := fun m : ℕ =>
    (if m ∈ Erdos1074.EHSNumbers then (1 : ℝ) else 0) - (1 - (R m)^k)
  have he (m : ℕ) : 0 ≤ e m ∧ e m ≤
      (if S m then (1 : ℝ) else 0) + (1/2 : ℝ)^k := product_error hg k m
  have hcnt (A : ℕ → Prop) [DecidablePred A] :
      (((range N).filter A).card : ℝ) = ∑ m ∈ range N, if A m then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hn' : (0 : ℝ) < N := by positivity
  have hb : (((range N).filter S).card : ℝ) ≤ 1 / (4 * (k : ℝ)) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast ht k N hk
  rw [Set.partialDensity, ncard_S_eq, Set.univ_inter, Nat.ncard_Iio, hcnt, ← sub_div,
    ← Finset.sum_sub_distrib]
  change |(∑ m ∈ range N, e m) / N| ≤ _
  rw [abs_of_nonneg (div_nonneg (sum_nonneg (fun m _ => (he m).1)) hn'.le),
    div_le_iff₀ hn', add_mul]
  calc
    ∑ m ∈ range N, e m ≤
        ∑ m ∈ range N, ((if S m then (1 : ℝ) else 0) + (1/2 : ℝ)^k) :=
      sum_le_sum (fun m _ => (he m).2)
    _ ≤ _ := by
      rw [sum_add_distrib, ← hcnt, sum_const, card_range, nsmul_eq_mul, mul_comm (N : ℝ)]
      exact add_le_add_left hb _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-324203.lean#L2050-L2071 (via LTS Wiki)
theorem cauchy_of_convergent_approximants (a : ℕ → ℝ)
    (h : ∀ ε > 0, ∃ b : ℕ → ℝ, ∃ z, Tendsto b atTop (𝓝 z) ∧ ∀ᶠ n in atTop, |a n - b n| ≤ ε) :
    CauchySeq a := by
  rw [Metric.cauchySeq_iff]
  intro ε pos
  let e := ε / 4
  obtain ⟨b, z, lim, err⟩ := h e (by dsimp [e]; positivity)
  have near := Metric.tendsto_nhds.mp lim e (by dsimp [e]; positivity)
  have both : ∀ᶠ n in atTop, |a n - z| < 2 * e := by
    filter_upwards [err, near] with n he hn
    have hb : |b n - z| < e := by simpa [Real.dist_eq] using hn
    rw [show a n - z = (a n - b n) + (b n - z) by ring]
    linarith [abs_add_le (a n - b n) (b n - z)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp both
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq, show a m - a n = (a m - z) + -(a n - z) by ring]
  have htri := abs_add_le (a m - z) (-(a n - z))
  rw [abs_neg] at htri
  have hm' := hN m hm
  have hn' := hN n hn
  dsimp [e] at hm' hn'
  linarith

end Moments

theorem main : H1 → H2 → H3 → type_of% @Erdos1074.erdos_1074.parts.i := by
  intro ht hg havg
  apply cauchySeq_tendsto_of_complete
  apply cauchy_of_convergent_approximants
  intro ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / ε)
  obtain ⟨k, hk, c, hc⟩ := havg L
  have hk0 : 0 < k := by omega
  have hk' : (0 : ℝ) < k := by positivity
  refine ⟨_, c, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
  refine (moment_bound ht hg hk0 hn).trans ?_
  have hpow : (k : ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hk2 : 2 / ε < k := hL.trans (by exact_mod_cast hk)
  have hlim : 2 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk']
    rw [div_lt_iff₀ hε, mul_comm] at hk2
    exact hk2
  have h1 : 1 / (4 * (k : ℝ)) ≤ 1 / k := one_div_le_one_div_of_le hk' (by linarith)
  have h2 : (1/2 : ℝ)^k ≤ 1 / k := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le hk' hpow
  calc
    _ ≤ 1 / (k : ℝ) + 1 / k := add_le_add h1 h2
    _ = 2 / (k : ℝ) := by ring
    _ ≤ ε := hlim.le

end OMA.R_Erdos1074_erdos_1074_parts_i_R3
