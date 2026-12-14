import OMAStatements.S_oeis_a387864
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith

/-!
A cube-root sieve for pairs of smooth integers. Windows are counted with their
starting point and width, so different windows may have the same survivor.
A survivor m >= 2 has at most two prime factors with multiplicity, since three
would have product at least minFac(m)^3. We use only the prime case below.
-/
namespace OMA.R_oeis_a387864_R1
open Finset


theorem bracket (a b : ℕ) (ha : 2 ≤ a) (ab : a < b)
    (clear : ∀ p : ℕ, a ≤ p → p ≤ b → ¬p.Prime) :
    ∃ r : ℕ, 1 ≤ r ∧ Nat.nth Nat.Prime (r-1) < a ∧ b < Nat.nth Nat.Prime r := by
  have ex : ∃ i, b < Nat.nth Nat.Prime i := by
    refine ⟨b+1,lt_of_lt_of_le (by omega : b < b+1) (Nat.le_nth ?_)⟩
    intro hf
    exact (Nat.infinite_setOfPred_prime hf).elim
  let r := Nat.find ex
  have hr : b < Nat.nth Nat.Prime r := Nat.find_spec ex
  have pos : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega,Nat.nth_prime_zero_eq_two] at hr
    omega
  have le : Nat.nth Nat.Prime (r-1) ≤ b :=
    le_of_not_gt (Nat.find_min ex (show r-1 < r by omega))
  exact ⟨r,pos,lt_of_not_ge (fun h => clear _ h le (Nat.prime_nth_prime _)),hr⟩


theorem window (a k : ℕ) (ha : k+1 < a) (hk : 0 < k)
    (pair : 2 ≤ ((Icc a (a+k)).filter fun m =>
        ∀ q ∈ m.primeFactors, q ≤ k+1).card)
    (clear : ∀ p : ℕ, a ≤ p → p ≤ a+k → ¬ p.Prime) :
    ∃ r ∈ OMA.S_oeis_a387864.a387864Set, a < Nat.nth Nat.Prime r := by
  obtain ⟨r,pos,left,right⟩ := bracket a (a+k) (by omega) (by omega) clear
  refine ⟨r,⟨pos,pair.trans (card_le_card ?_)⟩,by omega⟩
  intro m hm
  obtain ⟨hm,smooth⟩ := mem_filter.mp hm
  obtain ⟨l,u⟩ := mem_Icc.mp hm
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,fun q hq => by
    have := smooth q hq
    omega⟩

theorem score (T : Finset ℕ) (small : T.card ≤ 1) :
    (∑ m ∈ T, (-1:ℤ)^m.primeFactorsList.length) ≤ 1 := by
  have h := sum_le_sum (s := T) (fun m _ =>
    show (-1:ℤ)^m.primeFactorsList.length ≤ 1 by
      rcases Nat.even_or_odd m.primeFactorsList.length with he|ho
      · rw [he.neg_one_pow]
      · rw [ho.neg_one_pow]; decide)
  simpa using h.trans (by simpa using (show (T.card : ℤ) ≤ 1 by omega) :
    (∑ _m ∈ T, (1:ℤ)) ≤ 1)

theorem prime_score (T : Finset ℕ) (small : T.card ≤ 1)
    (p : ℕ) (hp : p.Prime) (mem : p ∈ T) :
    (∑ m ∈ T, (-1:ℤ)^m.primeFactorsList.length) = -1 := by
  have eq : ({p} : Finset ℕ) = T :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr mem) (by simpa using small)
  rw [← eq,sum_singleton,Nat.primeFactorsList_prime hp]
  simp

/-- Unbounded supply of smooth-pair windows with at most one cube-root survivor. -/
def H1 : Prop := ∀ B : ℕ, ∃ X : ℕ,
  let R := fun w : ℕ × ℕ => (Icc w.1 (w.1+w.2)).filter fun m => m < m.minFac^3
  let S := ((range X) ×ˢ (range X)).filter fun w =>
    0 < w.2 ∧ w.2+1 < w.1 ∧
    2 ≤ ((Icc w.1 (w.1+w.2)).filter fun m =>
      ∀ q ∈ m.primeFactors, q ≤ w.2+1).card ∧ (R w).card ≤ 1
  B < S.card

/-- A one-sided Liouville estimate on the sifted windows, with bounded error. -/
def H2 : Prop := ∃ C : ℕ, ∀ X : ℕ,
  let R := fun w : ℕ × ℕ => (Icc w.1 (w.1+w.2)).filter fun m => m < m.minFac^3
  let S := ((range X) ×ˢ (range X)).filter fun w =>
    0 < w.2 ∧ w.2+1 < w.1 ∧
    2 ≤ ((Icc w.1 (w.1+w.2)).filter fun m =>
      ∀ q ∈ m.primeFactors, q ≤ w.2+1).card ∧ (R w).card ≤ 1
  (-(C:ℤ)) ≤ ∑ w ∈ S, (1 + 2 * ∑ m ∈ R w, (-1:ℤ)^m.primeFactorsList.length)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387864.main := by
  intro supply balance finite
  obtain ⟨M,bound⟩ := finite.bddAbove
  obtain ⟨C,lower⟩ := balance
  let B := Nat.nth Nat.Prime M
  let F := (range B) ×ˢ (range B)
  obtain ⟨X,large⟩ := supply (4*F.card+C)
  let R := fun w : ℕ × ℕ => (Icc w.1 (w.1+w.2)).filter fun m => m < m.minFac^3
  let S := ((range X) ×ˢ (range X)).filter fun w =>
    0 < w.2 ∧ w.2+1 < w.1 ∧
    2 ≤ ((Icc w.1 (w.1+w.2)).filter fun m =>
      ∀ q ∈ m.primeFactors, q ≤ w.2+1).card ∧ (R w).card ≤ 1
  let W (w : ℕ × ℕ) := (1 + 2 * ∑ m ∈ R w, (-1:ℤ)^m.primeFactorsList.length)
  change 4*F.card+C < S.card at large
  have low : -(C:ℤ) ≤ ∑ w ∈ S, W w := lower X
  have point (w) (hw : w ∈ S) : W w + 1 ≤ if w ∈ F then (4:ℤ) else 0 := by
    obtain ⟨_,hk,ha,pair,small⟩ := mem_filter.mp hw
    by_cases early : w ∈ F
    · rw [if_pos early]
      have := score (R w) small
      unfold W; omega
    rw [if_neg early]
    have existsPrime : ∃ p ∈ Icc w.1 (w.1+w.2), Nat.Prime p := by
      by_contra! h
      obtain ⟨r,hr,lt⟩ := window w.1 w.2 ha hk pair
        (fun p l u => h p (mem_Icc.mpr ⟨l,u⟩))
      have le : Nat.nth Nat.Prime r ≤ B :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (bound hr)
      exact early (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
    obtain ⟨p,hp,pr⟩ := existsPrime
    have surv : p ∈ R w := by
      refine mem_filter.mpr ⟨hp,?_⟩
      rw [pr.minFac_eq]
      simpa using (pow_lt_pow_right₀ pr.one_lt (by decide : 1 < 3))
    unfold W
    rw [prime_score (R w) small p pr surv]
    decide
  have total := sum_le_sum point
  rw [sum_add_distrib,sum_const,← sum_filter,sum_const,filter_mem_eq_inter] at total
  simp only [nsmul_eq_mul,mul_one] at total
  have sub : (S ∩ F).card ≤ F.card := card_le_card inter_subset_right
  omega

end OMA.R_oeis_a387864_R1
