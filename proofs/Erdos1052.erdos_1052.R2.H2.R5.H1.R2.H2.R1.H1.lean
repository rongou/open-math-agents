import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Radical.NatInt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H2.R5.H1.R2.H2.lean (author @Rexarrior)
-- Everything up to the final theorem is copied verbatim from that merged ancestor proof. Its lemma
-- divisor_count_from_balance bounds the divisor count of a by a constant depending on c; with the
-- prime factors of a at most B this bounds a, hence u, and S lies in [3, u]. (proverF2v for @YevhenDiachenko0)

/-! For every unitary-perfect n with odd a=v₂(n), the number of nontrivial
divisors of a is at most Ω(c/gcd(c,3U)). Here c is its full odd powerful core,
U is the odd part of its unitary divisor sum, and Ω counts prime divisors with
multiplicity. Apply this count to the positive divisors of a prime power in a.
The resulting bound holds uniformly for every prime at a fixed core.

@ubuwaits developed the descending prime allocation, the signed cyclotomic
estimates, and the higher-height divisor bound in Erdős1052-large-prime-branches.txt
sections 9–13. Their section 13 requires binary scale at least 16, treats the
3 and 5 powers separately, and allows one free index. At scale one the base
seed uses 3. The modulo-eight condition on squarefree index seeds and the
odd Mersenne cutoff at every remaining index force a cost at all divisors.
The path estimate is due to S. W. Graham (Fibonacci Quarterly 27, 1989,
317–322). The Lean normalization adapts @ubuwaits's OddExponent.lean at
commit 3956165ebdbbe5920bf147a1d571025cce305579. Allocation and path
lemmas use the merged R2.H2.R11 source. -/

-- Credit: @Rexarrior, @jakubkrcmar, @ubuwaits
-- Uses: @jakubkrcmar #69270, R2.H2.R12 (214f0fdbcd54), FixedCoreOddLayers.divisor_count_from_balance.
-- Its proof and original source attributions are included for the step's canonical import.
namespace OddExponentTransfer

namespace Core1594323Support

namespace NinthRouting

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : (∀ q ∈ R, q.Prime ∧ q ≠ 2))
    (hbal : A * B * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) : (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    A*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ B*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (∏ q ∈ R, q : ℕ) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) (hpa : p ∣ a) :
        (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    a*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ b*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ (R.erase p), q : ℕ) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ))
            = (p*w) * b * ((ordCompl[2] (1+p)) * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = (p*w) * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by rw [Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (1+q)) hp]
          _ = D * (∏ q ∈ R, q : ℕ) := hb
          _ = p * (D * (∏ q ∈ (R.erase p), q : ℕ)) := by
            rw [show (∏ q ∈ R, q : ℕ) = p * (∏ q ∈ (R.erase p), q : ℕ) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = d * (p * (∏ q ∈ T, q : ℕ))
        calc p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = p * (w * (ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = p * (d * (∏ q ∈ T, q : ℕ)) := by rw [ht]
          _ = d * (p * (∏ q ∈ T, q : ℕ)) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

theorem gain_one_le (q : ℕ) : 1 ≤ (1+1/(q:ℚ)) :=
  le_add_of_nonneg_right (by positivity)

private theorem cross {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) :
    (∏ q ∈ S, (1+1/(q:ℚ))) * ((∏ q ∈ S, q : ℕ) : ℚ) = ((∏ q ∈ S, (1+q) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring

theorem group_ratio {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) {A d : ℕ}
    (hb : A * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) = d * (∏ q ∈ S, q : ℕ)) :
    (A : ℚ) * (∏ q ∈ S, (1+1/(q:ℚ))) = (2:ℚ)^(∑ q ∈ S, (1+q).factorization 2) * d := by
  have h : (A : ℚ) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ) = (d:ℚ) * ((∏ q ∈ S, q : ℕ) : ℚ) := by exact_mod_cast hb
  have hz : (∏ q ∈ S, q : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz
  have shift : (∏ q ∈ S, (1+q)) = 2^(∑ q ∈ S, (1+q).factorization 2) * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, cross hp, shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ (∑ q ∈ S, (1+q).factorization 2) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) = 2 ^ (∑ q ∈ S, (1+q).factorization 2) * (A * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) := by ring
    _ = _ := by rw [h]; ring
end NinthRouting

namespace Core19181Capacity
/- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
end Core19181Capacity
namespace Core19181Reflection
private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)]
  ring

/- Bound charged root masses using the number of available copies of
each donor. The finite map permits both single-use and repeated donors. -/
end Core19181Reflection
namespace Sparse139

theorem unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D*∏ q ∈ R,q) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : (fun q : ℕ => ordCompl[2] (q+1)) p*(fun q : ℕ => ordCompl[2] (q+1)) q ∣ ∏ v ∈ R,(fun q : ℕ => ordCompl[2] (q+1)) v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => ordCompl[2] (q+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
end Sparse139
end Core1594323Support

/- Simultaneous factor accounting for @ubuwaits's descending-prime allocation.
The list may contain equal seeds, including repeated prime factors. -/

namespace FixedCoreAllocation

open scoped ArithmeticFunction.Omega

theorem layer_count (layers : List ℕ) (R : Finset ℕ) (D : ℕ)
    (hD : D ≠ 0) (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hbal : layers.prod * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * ∏ q ∈ R, q)
    (positive_cost : ∀ A ∈ layers, ∀ T ⊆ R,
       A * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ) ≠ ∏ q ∈ T, q) :
    layers.length ≤ Ω D := by
  induction layers generalizing R D with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨T,U,d,e,_,hcover,hde,hT,hU⟩ :=
      Core1594323Support.NinthRouting.split_support R hR (by simpa using hbal)
    have hTsub : T ⊆ R := hcover ▸ Finset.subset_union_left
    have hUsub : U ⊆ R := hcover ▸ Finset.subset_union_right
    have hd : d ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have he : e ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have hd1 : d ≠ 1 := fun h => positive_cost A (by simp) T hTsub (by simpa [h] using hT)
    have hpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < d by omega)
    have hrest := ih U e he (fun q hq => hR q (hUsub hq)) hU
      (fun B hB V hV => positive_cost B (by simp [hB]) V (hV.trans hUsub))
    rw [← hde, ArithmeticFunction.cardFactors_mul hd he, List.length_cons]
    omega

end FixedCoreAllocation

/- Cyclotomic seed product, and its residue modulo eight at squarefree
divisor indices. This uses only the product formula for cyclotomic
polynomials, so it also applies to squarefree indices with many primes. -/

namespace OddCyclotomicSeeds
open Polynomial


theorem prod_seed {a : ℕ} (ha : Odd a) : ∏ d ∈ a.divisors, (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d = 2^a+1 := by
  have h := congrArg (fun P : ℤ[X] => P.eval (-2)) (prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
  have hneg : (-2:ℤ)^a = -(2^a:ℤ) := ha.neg_pow 2
  rw [hneg,←neg_add'] at h
  change (∏ d ∈ a.divisors, Int.natAbsHom ((cyclotomic d ℤ).eval (-2)))=_
  rw [←map_prod, h]
  change Int.natAbs (-(2 ^ a + 1 : ℤ)) = 2^a+1
  rw [Int.natAbs_neg]
  exact Int.natAbs_natCast (2^a+1)

theorem squarefree_card {a : ℕ} (ha : Squarefree a) (nz : a≠0) :
    a.divisors.card = 2^a.primeFactors.card := by
  rw [Nat.card_divisors nz]
  calc
    _ = ∏ _p ∈ a.primeFactors, 2 := Finset.prod_congr rfl (fun p hp => by
      rw [Nat.factorization_eq_one_of_squarefree ha (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)])
    _ = _ := by simp

/-- The d=1 (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) is the base 3 as well. For d>1 all the other divisor seeds
have odd cardinality and hence their product is 3 modulo 8. -/
theorem squarefree_mod_eight (d : ℕ) (hd : Odd d) (hs : Squarefree d) :
    ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d : ZMod 8) = 3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d=1
    · subst d
      norm_num [cyclotomic_one]
    have h3 : 3≤d := by have := Nat.odd_iff.mp hd; have := hd.pos; omega
    have dm := Nat.mem_divisors.mpr ⟨dvd_refl d,hd.pos.ne'⟩
    let E := d.divisors.erase d
    have others (e : ℕ) (he : e∈E) : ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) e : ZMod 8)=3 := by
      obtain ⟨ne,part⟩ := Finset.mem_erase.mp he
      have dvd := Nat.dvd_of_mem_divisors part
      have oddE : Odd e := by obtain ⟨k, rfl⟩ := dvd; exact (Nat.odd_mul.mp hd).1
      exact ih e (lt_of_le_of_ne (Nat.le_of_dvd hd.pos dvd) ne) oddE (hs.squarefree_of_dvd dvd)
    have np : 0 < d.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have cp : Even d.divisors.card := by
      rw [squarefree_card hs hd.pos.ne']
      exact Even.pow_of_ne_zero (by decide : Even (2:ℕ)) np.ne'
    have ce : Odd E.card := by
      obtain ⟨n,hn⟩ := cp
      have cc : E.card=d.divisors.card-1 := Finset.card_erase_of_mem dm
      have := Finset.card_pos.mpr ((⟨d,dm⟩ : d.divisors.Nonempty))
      exact Nat.odd_iff.mpr (by omega)
    have prodE : ∏ e ∈ E,((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) e : ZMod 8)=3 := by
      rw [Finset.prod_congr rfl others, Finset.prod_const]
      obtain ⟨k,hk⟩ := ce
      rw [hk,pow_succ,pow_mul,show (3:ZMod 8)^2=1 by decide,one_pow,one_mul]
    have v : ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d : ZMod 8)*3=1 := by
      rw [←prodE]
      change _ * ∏ e ∈ d.divisors.erase d,((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) e : ZMod 8)=1
      rw [Finset.mul_prod_erase _ (fun e => ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) e : ZMod 8)) dm,←Nat.cast_prod,prod_seed hd]
      push_cast
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h3
      rw [hj,pow_add, show (2:ZMod 8)^3=0 by decide,zero_mul,zero_add]
    calc ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d : ZMod 8) = ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d : ZMod 8)*(3*3)  := by rw [show (3:ZMod 8)*3=1 by decide,mul_one]
         _ = 3 := by rw [←mul_assoc,v,one_mul]

end OddCyclotomicSeeds

namespace OddLayerModEight

private theorem mod_one_of_primes {M k : ℕ} (hk : 1 < k) (hM : M ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → p % k = 1) : M % k = 1 := by
  have L (s : List ℕ) (hs : ∀ p ∈ s, p % k = 1) : s.prod % k = 1 := by
    induction s with
    | nil => simp [Nat.mod_eq_of_lt hk]
    | cons p s ih =>
      rw [List.prod_cons,Nat.mul_mod, hs p (by simp), ih (fun q hq => hs q (by simp [hq])), one_mul,
        Nat.mod_eq_of_lt hk]
  rw [←Nat.prod_primeFactorsList hM]
  exact L _ (fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))

private theorem seed_residue {a p : ℕ} (ha : Odd a) (pp : p.Prime) (p2 : p≠2)
    (hd : p∣2^a+1) : p%8=1 ∨ p%8=3 := by
  let : Fact p.Prime := ⟨pp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff p2).mp
  obtain ⟨k,hk⟩ := ha
  have zm := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zm
  have step : a+1 = (k+1)+(k+1) := by omega
  refine ⟨(2:ZMod p)^(k+1), ?_⟩
  rw [← pow_add,←step,pow_succ]
  linear_combination -2 * zm

theorem neutral_seed_of_prime_support {a A : ℕ} {T : Finset ℕ} (ha : Odd a)
    (hp : ∀ q∈T,q.Prime ∧ q≠2) (no3 : 3∉T)
    (balance : A*(∏ q∈T,ordCompl[2](q+1)) = ∏ q∈T,q)
    (hseed : ∀ q : ℕ,q.Prime → q∣A → q∣2^a+1) : A%8=1 := by
  have member {r : ℕ} (pr : r.Prime) (h : r∣∏q∈T,q) : r∈T := by
    obtain ⟨q,hq,hd⟩ := pr.prime.dvd_finsetProd_iff (fun q:ℕ=>q) |>.mp h
    exact (Nat.prime_dvd_prime_iff_eq pr (hp q hq).1).mp hd ▸ hq
  have shift {q r : ℕ} (hq : q∈T) (hr : r.Prime) (hd : r∣q+1) (h2 : ¬2∣r) : r∈T := by
    apply member hr
    rw [←balance]
    exact dvd_mul_of_dvd_right ((Nat.dvd_ordCompl_of_dvd_not_dvd hd h2).trans
      (Finset.dvd_prod_of_mem (fun z:ℕ=>ordCompl[2](z+1)) hq)) _
  have mod3 (q : ℕ) (hq : q∈T) : q%3=1 := by
    have h0 : q%3≠0 := by
      intro h
      exact no3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp
        (Nat.dvd_of_mod_eq_zero h) ▸ hq)
    have h2 : q%3≠2 := by
      intro h
      exact no3 (shift hq Nat.prime_three (by omega) (by decide))
    omega
  have pos : A ≠ 0 := by
    intro e
    have nn : (∏q∈T,q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
    exact nn (by simpa [e] using balance.symm)
  apply mod_one_of_primes (by decide) pos
  intro p pp pd
  have hm : p∈T := member pp (balance ▸ dvd_mul_of_dvd_left pd _)
  rcases seed_residue ha pp (hp p hm).2 (hseed p pp pd) with h | h
  · exact h
  · let w := (p+1)/4
    have form : p+1=4*w := by dsimp [w]; omega
    have ow : ¬2∣w := by dsimp [w]; omega
    have wz : w≠0 := by dsimp [w]; omega
    have mw : w%3=1 := by
      apply mod_one_of_primes (by decide) wz
      intro r pr rd
      apply mod3
      apply shift hm pr (rd.trans (form ▸ dvd_mul_left w 4))
      exact fun h2 => ow (h2.trans rd)
    have mp := mod3 p hm
    omega

theorem neutral_seed {a A : ℕ} {T : Finset ℕ} (ha : Odd a) (hseed : A∣2^a+1)
    (hp : ∀ q∈T,q.Prime ∧ q≠2) (no3 : 3∉T)
    (balance : A*(∏q∈T,ordCompl[2](q+1)) = ∏q∈T,q) : A%8=1 :=
  neutral_seed_of_prime_support ha hp no3 balance (fun _ _ hd => hd.trans hseed)

end OddLayerModEight
/- Neutral-group path bounds adapted from the accepted R11 reduction and @ubuwaits. -/
namespace OddNormalizedPaths
open Core1594323Support
private theorem pure_separation {q r : ℕ} (hlt : q<r)
    (hq : ∃ k : ℕ, Odd k ∧ q+1=2^k) (hr : ∃ k : ℕ, Odd k ∧ r+1=2^k) :
    4*(q+1)≤r+1 := by
  obtain ⟨k,hk,ek⟩ := hq
  obtain ⟨l,hl,el⟩ := hr
  have hkl : k<l := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have kl : k+2≤l := by
    have := Nat.odd_iff.mp hk
    have := Nat.odd_iff.mp hl
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) kl
  rw [pow_add,← ek,← el] at hp
  simpa [Nat.mul_comm] using hp

private theorem pure_tail (S : Finset ℕ) (y : ℕ) (hy : 0<y)
    (floor : ∀ q ∈ S,y≤q+1) (powers : ∀ q ∈ S,∃ k : ℕ, Odd k ∧ q+1=2^k) :
    ∑ q ∈ S, 2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) := by
  induction S using Finset.strongInductionOn generalizing y
  rename_i S ih
  by_cases he : S.Nonempty
  · let q := S.min' he
    have hq : q∈S := S.min'_mem he
    have hnext (r : ℕ) (hr : r∈S.erase q) : 4*(q+1)≤r+1 := by
      have hr' := Finset.mem_of_mem_erase hr
      have hlt : q<r := lt_of_le_of_ne (S.min'_le r hr') (Finset.ne_of_mem_erase hr).symm
      exact pure_separation hlt (powers q hq) (powers r hr')
    have ht := ih (S.erase q) (Finset.erase_ssubset hq) (4*(q+1)) (by positivity)
      hnext (fun r hr => powers r (Finset.mem_of_mem_erase hr))
    have fy : (y:ℚ)≤q+1 := by exact_mod_cast floor q hq
    have yp : 0<(y:ℚ) := by exact_mod_cast hy
    rw [← Finset.add_sum_erase S _ hq]
    push_cast at ht
    calc
      _ ≤ 2/((q:ℚ)+1)+8/(3*(4*(q+1))) := add_le_add le_rfl ht
      _ = 8/(3*((q:ℚ)+1)) := by field_simp [show (q:ℚ)+1≠0 by positivity]; ring
      _ ≤ 8/(3*(y:ℚ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity

private theorem loss_product (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ q ∈ S, 0≤f q) (h1 : ∀ q ∈ S, f q≤1) :
    1-∑ q ∈ S,f q ≤ ∏ q ∈ S,(1-f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have q0 := h0 q (Finset.mem_insert_self q S)
    have q1 := h1 q (Finset.mem_insert_self q S)
    have s0 : 0≤∑ p ∈ S,f p := Finset.sum_nonneg fun p h => h0 p (Finset.mem_insert_of_mem h)
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun p h => h0 p (Finset.mem_insert_of_mem h)) (fun p h => h1 p (Finset.mem_insert_of_mem h)))
      (sub_nonneg.mpr q1)
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    exact le_trans (by nlinarith [mul_nonneg q0 s0]) hmul

private theorem reciprocal_bound (S : Finset ℕ) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
    (uniq : ∀ r ∈ S,∀ p ∈ S,∀ q ∈ S,r∣p+1 → r∣q+1 → p=q) :
    1-∑ q ∈ S.filter (fun q => ∀ r ∈ S, ¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(∏ p ∈ S,(1+1/(p:ℚ))) := by
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have pos (q : ℕ) (h : q∈L) : (1:ℚ)<q := by exact_mod_cast (hp q (Finset.mem_filter.mp h).1).1.one_lt
  have loss := loss_product L (fun q => 2/((q:ℚ)+1))
    (fun _ _ => by positivity) (fun q h => (div_le_one (by positivity)).mpr (by linarith [pos q h]))
  have pr := Core19181Reflection.root_product hp uniq
  change (∏ p ∈ S,(1+1/(p:ℚ))) ≤ ∏ q ∈ L,(1+2/((q:ℚ)-1)) at pr
  have gpos : 0<∏ p ∈ S,(1+1/(p:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have mpos : 0≤∏ q ∈ L,(1-2/((q:ℚ)+1)) := Finset.prod_nonneg fun q h =>
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [pos q h]))
  apply loss.trans
  apply (le_div_iff₀ gpos).mpr
  refine (mul_le_mul_of_nonneg_left pr mpos).trans ?_
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_eq_one
  intro q h
  have hv := pos q h
  field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]
  ring



/-- A neutral group's loss above an odd binary cutoff. At u=1, the
additional exclusion of 3 ensures that the first possible starting
exponent is still u+2. -/
theorem reciprocal_window {S : Finset ℕ} {A u : ℕ}
    (hp : ∀q∈S,q.Prime ∧ q≠2) (no3 : 3∉S) (ou : Odd u)
    (floor : ∀q∈S,2^u<q)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q) :
    1-1/(∏ q ∈ S,(1+1/(q:ℚ))) ≤ 2/(3*(2:ℚ)^u) := by
  have cap : (∏q∈S,ordCompl[2](q+1))∣1*(∏q∈S,q) := by
    rw [one_mul,←bal]; exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have powers (q : ℕ) (hq : q∈L) : ∃ k : ℕ, Odd k ∧ q+1=2^k := by
    obtain ⟨hmem,hroot⟩ := Finset.mem_filter.mp hq
    let k := (q+1).factorization 2
    obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hmem hroot
    have eq : q+1=2^k := by simpa only [Nat.dvd_one.mp hodd,mul_one] using form
    have me : mersenne k=q := by unfold mersenne; omega
    have kp := Nat.Prime.of_mersenne (me ▸ (hp q hmem).1)
    refine ⟨k,kp.odd_of_ne_two ?_,eq⟩
    intro h
    rw [h] at eq
    exact no3 ((show q=3 by omega) ▸ hmem)
  have start (q : ℕ) (hq : q∈L) : 2^(u+2)≤q+1 := by
    obtain ⟨k,ok,eq⟩ := powers q hq
    have uk : u<k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      have := floor q (Finset.mem_filter.mp hq).1
      omega
    have sk : u+2≤k := by have := Nat.odd_iff.mp ok; have := Nat.odd_iff.mp ou; omega
    exact eq ▸ Nat.pow_le_pow_right (by decide) sk
  have tail := pure_tail L (2^(u+2)) (by positivity) start powers
  have rbound := reciprocal_bound S hp un
  change 1-(∑ q ∈ L,2/((q:ℚ)+1))≤_ at rbound
  push_cast at tail
  rw [pow_add] at tail
  have val : 8 / (3 * ((2:ℚ)^u * 2^2))=2/(3*2^u) := by field_simp; ring
  rw [val] at tail
  linarith

theorem global_gain {S : Finset ℕ} {A : ℕ} (hp : ∀q∈S,q.Prime ∧ q≠2)
    (no3 : 3∉S) (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q) :
    (∏ q ∈ S,(1+1/(q:ℚ)))≤3/2 := by
  have floor : ∀q∈S,2^1<q := fun q hq => by
    have := (hp q hq).1.two_le; have := (hp q hq).2; omega
  have w := reciprocal_window hp no3 (by decide : Odd 1) floor bal
  let G := ∏ q ∈ S,(1+1/(q:ℚ))
  have g1 : 1≤G := Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  change 1-1/G ≤ 2/(3*(2:ℚ)^1) at w
  norm_num at w
  have rg : 2/3≤1/G := by rw [one_div]; linarith
  have h := (le_div_iff₀ (by linarith : 0<G)).mp rg
  change G≤_
  linarith

/-- For a neutral group, A=2^z V and AG a power of two imply that
VG is itself a dyadic power, also for negative z. -/
private theorem normalized_dyadic {S : Finset ℕ} {A : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀q∈S,q.Prime ∧ q≠2)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q)
    (norm : (A:ℚ)=(2:ℚ)^z*V) :
    ∃ k : ℤ,V*(∏ q ∈ S,(1+1/(q:ℚ)))=(2:ℚ)^k := by
  have h := NinthRouting.group_ratio (A:=A) (d:=1) hp (by simpa only [Nat.add_comm 1,one_mul] using bal)
  simp only [Nat.cast_one,mul_one,norm,mul_assoc] at h
  let j := ∑ q ∈ S,(1+q).factorization 2
  refine ⟨(j:ℤ)-z,?_⟩
  rw [zpow_sub₀ (by norm_num),zpow_natCast]
  apply (eq_div_iff (zpow_ne_zero _ (by norm_num))).mpr
  simpa only [mul_comm ((2:ℚ)^z)] using h

private theorem dyadic_between {V G : ℚ} {k : ℤ}
    (eq : V*G=(2:ℚ)^k) (lo : (1:ℚ)/2 < V*G) (hi : V*G<2) : V*G=1 := by
  have kz : k=0 := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with h|h
    · have w := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show k≤(-1:ℤ) by omega)
      norm_num at w; linarith
    · have w := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show (1:ℤ)≤k by omega)
      norm_num at w; linarith
  simpa only [kz,zpow_zero] using eq

theorem even_parity {S : Finset ℕ} {A : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀q∈S,q.Prime ∧ q≠2) (no3 : 3∉S)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q)
    (norm : (A:ℚ)=(2:ℚ)^z*V) (hV : 1<V ∧ V<4/3) : False := by
  obtain ⟨k,hk⟩ := normalized_dyadic hp bal norm
  let G := ∏ q ∈ S,(1+1/(q:ℚ))
  change V*G=_ at hk
  have g1 : 1≤G := Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  have gh : G≤3/2 := global_gain hp no3 bal
  have lo : 1<V*G := hV.1.trans_le (le_mul_of_one_le_right (by linarith [hV.1]) (by assumption))
  have hi : V*G<2 := by nlinarith [mul_nonneg (sub_nonneg.mpr gh) (show 0≤V by linarith [hV.1]),hV.2]
  have e := dyadic_between hk (by linarith) hi
  linarith

theorem odd_parity {S : Finset ℕ} {A u : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀q∈S,q.Prime ∧ q≠2) (no3 : 3∉S) (ou : Odd u) (hu : 3≤u)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q)
    (norm : (A:ℚ)=(2:ℚ)^z*V)
    (window : 1/(1-2/(3*(2:ℚ)^u))<1/V ∧ 1/V<1+1/(2:ℚ)^u)
    (vp : 0<V) : False := by
  obtain ⟨k,hk⟩ := normalized_dyadic hp bal norm
  let G := ∏ q ∈ S,(1+1/(q:ℚ))
  let x := (2:ℚ)^u
  have xx : (8:ℚ)≤x := (show (2:ℚ)^3≤2^u from pow_le_pow_right₀ (by norm_num) hu)
  change 1/(1-2/(3*x))<1/V ∧ 1/V<1+1/x at window
  have small : 0<2/(3*x) ∧ 2/(3*x)<1 := by
    constructor
    · exact div_pos (by norm_num) (by linarith)
    · exact (div_lt_one (by linarith)).mpr (by linarith)
  have vl : (1:ℚ)/2<V := by
    have w := (div_lt_iff₀ vp).mp window.2
    have w' : 1+1/x≤2 := by have := (div_le_one (by linarith : 0<x)).mpr (show 1≤x by linarith); linarith
    nlinarith [mul_nonneg vp.le (sub_nonneg.mpr w')]
  have vh : V<1 := by
    have hd := (div_lt_div_iff₀ (sub_pos.mpr small.2) vp).mp window.1
    linarith [small.1]
  have g1 : 1≤G := Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  have gh : G≤3/2 := global_gain hp no3 bal
  change V*G=_ at hk
  have vgeq := dyadic_between hk (vl.trans_le (le_mul_of_one_le_right vp.le g1))
    (by nlinarith [mul_nonneg (sub_nonneg.mpr gh) vp.le])
  have g : G=1/V := (eq_div_iff vp.ne').mpr (by linarith [mul_comm V G])
  have floor (p : ℕ) (h : p∈S) : 2^u<p := by
    have rest : 1≤∏ q ∈ S.erase p,(1+1/(q:ℚ)) := Finset.one_le_prod fun q _ => NinthRouting.gain_one_le q
    have l : 1+1/(p:ℚ)≤G := by
      dsimp [G]
      rw [←Finset.mul_prod_erase S (fun q:ℕ => 1+1/(q:ℚ)) h]
      exact le_mul_of_one_le_right (by positivity) rest
    have il : 1/(p:ℚ)<1/x := by linarith [window.2,g]
    have xp : x<(p:ℚ) := by have := (div_lt_div_iff₀ (by exact_mod_cast (hp p h).1.pos) (by linarith : 0<x)).mp il; linarith
    dsimp only [x] at xp
    exact_mod_cast xp
  have w := reciprocal_window hp no3 ou floor bal
  change 1-1/G ≤ 2/(3*x) at w
  have reciprocal : 1/(1-2/(3*x))<G := g ▸ window.1
  have low := (div_lt_iff₀ (sub_pos.mpr small.2)).mp reciprocal
  have upper := (le_div_iff₀ (by linarith : 0<G)).mp (show 1-2/(3*x)≤1/G by linarith)
  nlinarith [mul_comm G (1-2/(3*x))]

end OddNormalizedPaths

/- Rational estimates for the signed corrections in the evaluated cyclotomic
product. We bound all integer exponents from three onwards, so the proof also
works without invoking the parity of those divisors. -/

namespace FixedCoreMobius

private theorem geom_tail {y : ℚ} (hy : 0 ≤ y) (h : y < 1) (S : Finset ℕ)
    (k : ℕ) (floor : ∀ e ∈ S, k ≤ e) :
    (∑ e ∈ S, y^e) ≤ y^k/(1-y) := by
  let M := S.sup id + 1
  have sub : S ⊆ Finset.Ico k M := fun e he => Finset.mem_Ico.mpr
    ⟨floor e he, Nat.lt_succ_of_le (Finset.le_sup (f := id) he)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (geom_sum_Ico_le_of_lt_one hy h)

private theorem prod_loss (S : Finset ℕ) {t : ℕ → ℚ}
    (ht : ∀ e ∈ S, 0 ≤ t e ∧ t e ≤ 1) :
    1 - ∑ e ∈ S, t e ≤ ∏ e ∈ S, (1-t e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    have ev := ht e (Finset.mem_insert_self e S)
    have su : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1 :=
      fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have sn := Finset.sum_nonneg (fun i hi => (su i hi).1)
    rw [Finset.sum_insert he, Finset.prod_insert he]
    exact (show 1-(t e+∑ i ∈ S,t i) ≤ (1-t e)*(1-∑ i ∈ S,t i) by
      nlinarith [mul_nonneg ev.1 sn]).trans
      (mul_le_mul_of_nonneg_left (ih su) (sub_nonneg.mpr ev.2))

private theorem factor_bounds {z w : ℚ} (hz : 0 ≤ z)
    (hw : w=1+z ∨ w=(1+z)⁻¹) : 1-z ≤ w ∧ 1-z ≤ w⁻¹ ∧ 0<w := by
  have hinv : 1-z ≤ (1+z)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg z]
  rcases hw with rfl | rfl
  · exact ⟨by linarith, hinv, by positivity⟩
  · simpa only [inv_inv] using (show 1-z ≤ (1+z)⁻¹ ∧ 1-z ≤ 1+z ∧
      0<(1+z)⁻¹ from ⟨hinv,by linarith,by positivity⟩)

private theorem signed_lower {y : ℚ} (hy : 0 ≤ y) (h1 : y ≤ 1)
    (S : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ e ∈ S, 1-y^e ≤ w e) :
    1-∑ e ∈ S,y^e ≤ ∏ e ∈ S,w e := by
  have hr (e : ℕ) : 0 ≤ y^e ∧ y^e ≤ 1 := ⟨by positivity,pow_le_one₀ hy h1⟩
  exact (prod_loss S (fun e _ => hr e)).trans (Finset.prod_le_prod
    (fun e _ => sub_nonneg.mpr (hr e).2) hw)

/-- All signed corrections at distinct exponents at least three have a
uniform multiplicative margin for 0 < y ≤ 1/8. -/
theorem signed_bounds {y : ℚ} (hy : 0 < y) (h8 : y ≤ 1/8) (S : Finset ℕ)
    (w : ℕ → ℚ) (floor : ∀ e ∈ S, 3 ≤ e)
    (sign : ∀ e ∈ S, w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1-y/56 ≤ ∏ e ∈ S,w e ∧ (∏ e ∈ S,w e) ≤ 1/(1-y/56) := by
  have h1 : y<1 := by linarith
  have hs : (∑ e ∈ S,y^e) ≤ y/56 := by
    refine (geom_tail hy.le h1 S 3 floor).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h2 := mul_self_le_mul_self hy.le h8
    have h3 := mul_le_mul_of_nonneg_left h2 hy.le
    nlinarith [mul_nonneg hy.le (sub_nonneg.mpr h8)]
  have b (e : ℕ) (he : e∈S) := factor_bounds (pow_nonneg hy.le e) (sign e he)
  have low := signed_lower hy.le h1.le S w (fun e he => (b e he).1)
  have invlow := signed_lower hy.le h1.le S (fun e => (w e)⁻¹)
    (fun e he => (b e he).2.1)
  rw [Finset.prod_inv_distrib] at invlow
  have pos := Finset.prod_pos (fun e he => (b e he).2.2)
  refine ⟨by linarith, ?_⟩
  have he : 1-y/56 ≤ 1/(∏ e ∈ S,w e) := by rw [one_div]; linarith
  rw [le_div_iff₀ (by linarith : 0<1-y/56)]
  simpa only [mul_comm] using (le_div_iff₀ pos).mp he

/-- A positive least correction dominates the entire negative tail. -/
theorem signed_gt_one {y : ℚ} (hy : 0<y) (h8 : y≤1/8) (S : Finset ℕ)
    (w : ℕ → ℚ) {r : ℕ} (hr : r∈S) (least : ∀ e∈S,r≤e) (pos : w r=1+y^r)
    (sign : ∀ e∈S,w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1 < ∏ e∈S,w e := by
  have h1 : y<1 := by linarith
  have sub (e : ℕ) (he : e∈S.erase r) : r+1 ≤ e :=
    Nat.succ_le_iff.mpr (lt_of_le_of_ne (least e (Finset.mem_of_mem_erase he))
      (Finset.ne_of_mem_erase he).symm)
  have hs := geom_tail hy.le h1 (S.erase r) (r+1) sub
  have hm : y^(r+1)/(1-y) ≤ y^r/7 := by
    rw [pow_succ, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg hy.le r) (sub_nonneg.mpr h8)]
  have lower := signed_lower hy.le h1.le (S.erase r) w
    (fun e he => (factor_bounds (pow_nonneg hy.le e) (sign e (Finset.mem_of_mem_erase he))).1)
  have hb : 1-y^r/7 ≤ ∏ i∈S.erase r,w i := by linarith
  rw [← Finset.mul_prod_erase S w hr, pos]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb (by positivity))
  have yp := pow_pos hy r
  have y1 : y^r ≤ 1 := pow_le_one₀ hy.le h1.le
  nlinarith [mul_nonneg yp.le (sub_nonneg.mpr y1)]

/-- The even-parity corrected normalized factor stays strictly between one
and four thirds; the only possible neutral gain is consequently above 3/2. -/
theorem even_interval {y : ℚ} (hy : 0<y) (h8 : y≤1/8) (S : Finset ℕ)
    (w : ℕ → ℚ) (floor : ∀ e∈S,3≤e)
    (sign : ∀ e∈S,w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1 < (1+y)*(∏ e∈S,w e) ∧ (1+y)*(∏ e∈S,w e) < 4/3 := by
  obtain ⟨lo,up⟩ := signed_bounds hy h8 S w floor sign
  have pos : 0≤1+y := by positivity
  constructor
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left lo pos)
    nlinarith [mul_nonneg hy.le (sub_nonneg.mpr h8)]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left up pos)
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by linarith)]
    linarith

/-- The odd-parity neutral gain is above the odd Mersenne path cap but below
1+y. The latter inequality forces every group prime beyond the cutoff. -/
theorem odd_gain_interval {y : ℚ} (hy : 0<y) (h8 : y≤1/8) (S : Finset ℕ)
    (w : ℕ → ℚ) (floor : ∀ e∈S,3≤e) {r : ℕ} (hr : r∈S)
    (least : ∀ e∈S,r≤e) (pos : w r=1+y^r)
    (sign : ∀ e∈S,w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1/(1-2*y/3) < (1+y)/(∏ e∈S,w e) ∧ (1+y)/(∏ e∈S,w e) < 1+y := by
  have h := signed_gt_one hy h8 S w hr least pos sign
  have hp : 0 < ∏ e∈S,w e := by linarith
  have upper := (signed_bounds hy h8 S w floor sign).2
  constructor
  · rw [div_lt_div_iff₀ (by linarith) hp, one_mul]
    refine upper.trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    have h2 := mul_nonneg hy.le (sub_nonneg.mpr h8)
    have h3 := mul_nonneg (sq_nonneg y) hy.le
    nlinarith only [h8,hy,h2,h3]
  · rw [div_lt_iff₀ hp]
    exact lt_mul_of_one_lt_right (by positivity) h

open scoped ArithmeticFunction.Moebius

private theorem correction_floor {m e : ℕ} (odd : Odd m)
    (he : e∈m.divisors.erase 1) : 3≤e := by
  have eh := Finset.mem_erase.mp he
  obtain ⟨k, hk⟩ := odd.of_dvd_nat (Nat.dvd_of_mem_divisors eh.2)
  omega

private theorem correction_sign {m e : ℕ} (sq : Squarefree m)
    (he : e∈m.divisors.erase 1) (y : ℚ) :
    (1+y^e)^(μ (m/e))=1+y^e ∨ (1+y^e)^(μ (m/e))=(1+y^e)⁻¹ := by
  have ed := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2
  have sq' := sq.squarefree_of_dvd (Nat.div_dvd_of_dvd ed)
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq') with h|h
  · left; simp [h]
  · right; simp [h]

/-- The two signed windows in the cyclotomic application, now stated using
the actual integer Möbius function and the nontrivial divisors of the radical.
The positive-leading case has normalized value (1+y)C; in the negative-leading
case the prospective gain is (1+y)/C. -/
theorem mobius_windows {y : ℚ} (hy : 0<y) (h8 : y≤1/8) {m : ℕ} (hm : 1< m)
    (odd : Odd m) (sq : Squarefree m) :
    let C := ∏ e∈m.divisors.erase 1, (1+y^e)^(μ (m/e))
    (1<(1+y)*C ∧ (1+y)*C<4/3) ∧
      (μ m = -1 → 1/(1-2*y/3)<(1+y)/C ∧ (1+y)/C<1+y) := by
  let S := m.divisors.erase 1
  let w (e : ℕ) : ℚ := (1+y^e)^(μ (m/e))
  have fl (e : ℕ) (he : e∈S) := correction_floor odd he
  have sg (e : ℕ) (he : e∈S) := correction_sign sq he y
  refine ⟨even_interval hy h8 S w fl sg, ?_⟩
  intro hneg
  let r := m.minFac
  have rp : Nat.Prime r := Nat.minFac_prime (by omega)
  have rd : r∣m := Nat.minFac_dvd m
  have hr : r∈S := Finset.mem_erase.mpr
    ⟨rp.ne_one,Nat.mem_divisors.mpr ⟨rd,by omega⟩⟩
  have least (e : ℕ) (he : e∈S) : r≤e := Nat.minFac_le_of_dvd (by have := fl e he; omega)
    (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2)
  have de : m/r*r=m := Nat.div_mul_cancel rd
  have coprime := Nat.coprime_of_squarefree_mul (show Squarefree (m/r*r) by rw [de]; exact sq)
  have mul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime coprime
  rw [de,hneg,ArithmeticFunction.moebius_apply_prime rp] at mul
  have hp : μ (m/r)=1 := by linarith
  exact odd_gain_interval hy h8 S w fl hr least (by simp [w,hp]) sg

end FixedCoreMobius


/- Möbius normalization for odd evaluated cyclotomic factors. -/
namespace OddCycloNormal
open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem expand_supported {m u : ℕ} (hu : u ≠ 0)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    expand ℤ u (cyclotomic m ℤ) = cyclotomic (u*m) ℤ := by
  induction u using induction_on_primes with
  | zero => exact (hu rfl).elim
  | one => simp
  | prime_mul p v pp ih =>
    have v0 : v ≠ 0 := fun h => hu (by simp [h])
    have vS : ∀ q : ℕ, q.Prime → q ∣ v → q ∣ m := fun q hq qv =>
      support q hq (dvd_mul_of_dvd_right qv _)
    have pm := support p pp (dvd_mul_right p v)
    rw [expand_mul, ih v0 vS, cyclotomic_expand_eq_cyclotomic pp
      (dvd_mul_of_dvd_right pm v)]
    congr 1
    ac_rfl

private theorem product_abs {n : ℕ} (hn : Odd n) (b : ℕ) :
    (∏ d∈n.divisors, ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs) = b^n+1 := by
  have s := congrArg (fun f : ℤ[X] => f.eval (-(b:ℤ)))
    (prod_cyclotomic_eq_X_pow_sub_one hn.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at s
  rw [hn.neg_pow, ←neg_add'] at s
  change (∏ d∈n.divisors, Int.natAbsHom ((cyclotomic d ℤ).eval (-(b:ℤ)))) = _
  rw [←map_prod, s]
  change Int.natAbs (-((b:ℤ)^n+1))=b^n+1
  rw [Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (b^n+1)

theorem normalize_at {m b : ℕ} (hm : Odd m) (hb : 0<b) :
    (((cyclotomic m ℤ).eval (-(b:ℤ))).natAbs : ℚ) =
      (b:ℚ)^(m.totient) * ∏ e∈m.divisors,(1 + (1/(b:ℚ))^e)^(μ (m/e)) := by
  let f (d : ℕ) : ℚ := if Odd d then
    ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs / (b:ℚ)^d.totient else 1
  let g (d : ℕ) : ℚ := 1 + (1/(b:ℚ))^d
  have down (j n : ℕ) (dvd : j∣n) (hn : Odd n) : Odd j := by
    obtain ⟨k, rfl⟩ := dvd
    exact (Nat.odd_mul.mp hn).1
  have fn (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    by_cases od : Odd d
    · have dv := Finset.dvd_prod_of_mem (fun j : ℕ => ((cyclotomic j ℤ).eval (-(b:ℤ))).natAbs)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)
      rw [product_abs od] at dv
      have nz : ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs ≠ 0 := by intro h; simp [h] at dv
      rw [show f d = _ from if_pos od]
      exact div_ne_zero (Nat.cast_ne_zero.mpr nz) (pow_ne_zero _ (by exact_mod_cast hb.ne'))
    · simp [f, od]
  have gn (d : ℕ) (_ : 0<d) : g d ≠ 0 := by dsimp [g]; positivity
  have top (n : ℕ) (_ : 0<n) (on : Odd n) : ∏ e∈n.divisors,f e = g n := by
    have eqf : ∀ e∈n.divisors, f e =
        ((cyclotomic e ℤ).eval (-(b:ℤ))).natAbs / (b:ℚ)^e.totient :=
      fun e he => if_pos (down e n (Nat.dvd_of_mem_divisors he) on)
    rw [Finset.prod_congr rfl eqf, Finset.prod_div_distrib, ←Nat.cast_prod,
      product_abs on, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    dsimp [g]
    push_cast
    rw [div_pow, one_pow]
    field_simp
  have raw := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero
    {d : ℕ | Odd d} down fn gn).mp top m hm.pos hm
  rw [Nat.prod_divisorsAntidiagonal' (fun x y => g y ^ μ x)] at raw
  simp only [f, hm, if_true, g] at raw
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero _ (by exact_mod_cast hb.ne'))).mp raw.symm

theorem normalize {m u : ℕ} (hm : Odd m) (hu : Odd u)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    (((cyclotomic (u*m) ℤ).eval (-2)).natAbs : ℚ) = (2:ℚ)^(u*m.totient) *
      ∏ e∈m.divisors,(1+(1/(2:ℚ)^u)^e)^(μ (m/e)) := by
  rw [←expand_supported hu.pos.ne' support, expand_eval, hu.neg_pow]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_mul] using
    (normalize_at (m:=m) (b:=2^u) hm (by positivity))

end OddCycloNormal
namespace FixedCoreOddLayers
open Core1594323Support
open scoped ArithmeticFunction.Omega
/- The normalization and the notation in this section are from @ubuwaits,
OddExponent.lean at 3956165ebdbbe5920bf147a1d571025cce305579.
Their statements for arbitrary positive exponents apply at odd a here. -/





theorem oddPart_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    (fun n : ℕ => ordCompl[2] n) (∏ q ∈ S, f q) = ∏ q ∈ S, (fun n : ℕ => ordCompl[2] n) (f q) := by
  induction S using Finset.induction_on with
  | empty => simp []
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih]
    exact Nat.ordCompl_mul _ _ 2




theorem abundancy_cross {S : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) :
    (fun S : Finset ℕ => ∏ q∈S,(1+1/(q:ℚ))) S * ((fun S : Finset ℕ => ∏ q∈S,q) S : ℚ) = ((fun S : Finset ℕ => ∏ q∈S,(1+q)) S : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring


theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^a*c) = (2^a+1)*(fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  dsimp only
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem normalize {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0)
    {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hd : (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^a*c)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^a*c)*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S ∧ (∀ q ∈ S, ¬ q ∣ c) ∧ (fun S : Finset ℕ => ∏ q∈S,(1+1/(q:ℚ))) S < 2 ∧
    (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)*(2^a+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S = c*(fun S : Finset ℕ => ∏ q∈S,q) S := by
  have h2d : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hs : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S := fun q hq =>
    ⟨(hp q hq).1, fun he => (hp q hq).2 (he ▸ h2d)⟩
  have hcop (q : ℕ) (hq : q ∈ S) (hu : q ∣ c) : False := (hp q hq).2 (dvd_mul_of_dvd_right hu _)
  rw [sigma_power_two_times ha hc hc0] at hd
  refine ⟨hs,hcop,?_,?_⟩
  · have hsig : c ≤ (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := calc
      c = _ := (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hc0).symm
      _ ≤ _ := Finset.prod_le_prod' (fun q _ => Nat.le_add_left _ _)
    have hcQ : (0:ℚ) < c := by exact_mod_cast (Nat.pos_of_ne_zero hc0)
    have hsQ : (c:ℚ) ≤ (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := by exact_mod_cast hsig
    have hprod : 0 < ((fun S : Finset ℕ => ∏ q∈S,q) S:ℚ) := by exact_mod_cast (Finset.prod_pos fun q hq => (hs q hq).1.pos)
    have hh : ((2:ℚ)^a+1)*((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c:ℚ)*((fun S : Finset ℕ => ∏ q∈S,(1+q)) S:ℚ) =
        2*(2^a*(c:ℚ))*((fun S : Finset ℕ => ∏ q∈S,q) S:ℚ) := by exact_mod_cast hd
    rw [← abundancy_cross hs,← mul_assoc] at hh
    have ht := mul_right_cancel₀ hprod.ne' hh
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_left hn (show (0:ℚ) ≤ (2^a+1)*((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c:ℚ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsQ (show (0:ℚ) ≤ 2^a by positivity)
    linarith
  · have mult (u v : ℕ) : (fun n : ℕ => ordCompl[2] n) (u*v) = (fun n : ℕ => ordCompl[2] n) u * (fun n : ℕ => ordCompl[2] n) v := Nat.ordCompl_mul _ _ _
    have strip (j u : ℕ) : (fun n : ℕ => ordCompl[2] n) (2^j*u)=(fun n : ℕ => ordCompl[2] n) u := Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
    have hr : 2*(2^a*c)*(fun S : Finset ℕ => ∏ q∈S,q) S = 2^(a+1)*(c*(fun S : Finset ℕ => ∏ q∈S,q) S) := by rw [pow_succ]; ac_rfl
    have H := congrArg (fun n : ℕ => ordCompl[2] n) (hd.trans hr)
    have hM : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 ha.ne'; omega
    have hm : (fun n : ℕ => ordCompl[2] n) (2^a+1)=2^a+1 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr hM)
    have hodd : (fun n : ℕ => ordCompl[2] n) c=c := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      (.inr (by obtain ⟨i,hi⟩ := hc; omega))
    have hpr : (fun n : ℕ => ordCompl[2] n) ((fun S : Finset ℕ => ∏ q∈S,q) S) = (fun S : Finset ℕ => ∏ q∈S,q) S := by
      apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      right
      intro h
      obtain ⟨q,hq,hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
      exact (hs q hq).2 (((hs q hq).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hq2)
    dsimp only at mult strip hm hodd hpr
    rw [mult,mult (2^a+1),strip,mult c,hm,hodd,hpr] at H
    have hop : (fun n : ℕ => ordCompl[2] n) ((fun S : Finset ℕ => ∏ q∈S,(1+q)) S)=(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S := oddPart_prod S _
    simpa only [hop,mul_comm (2^a+1) ((fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c))] using H



end FixedCoreOddLayers
namespace FixedCoreOddLayers

open Core1594323Support
open scoped ArithmeticFunction.Omega

/-- Count any specified set of the nontrivial divisors whose cyclotomic
seeds cannot balance with a 3-free neutral group. All remaining divisors
belong to the group containing the original seed 3. -/
theorem selected_seeds {a c C : ℕ} {S I : Finset ℕ} (oa : Odd a)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (_gainS : (∏ q ∈ S,(1+1/(q:ℚ)))<2)
    (bal : C*(2^a+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S)
    (indices : I⊆a.divisors.erase 1)
    (exclude : ∀ i∈I, ∀ T⊆S, 3∉T →
      (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) i * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T ≠ (fun S : Finset ℕ => ∏ q∈S,q) T) :
    I.card ≤ Ω (c / c.gcd (3*C)) := by
  classical
  let F := (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs)
  let J := a.divisors \ I
  have inc : I ⊆ a.divisors := indices.trans (Finset.erase_subset _ _)
  have base : 1 ∈ J := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,oa.pos.ne'⟩,?_⟩
    intro hm
    exact (Finset.mem_erase.mp (indices hm)).1 rfl
  have f1 : F 1=3 := by norm_num [F,Polynomial.cyclotomic_one]
  let K := C * ∏ i∈J,F i
  have tK : 3*C ∣ K := by
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem F base
    refine ⟨u,?_⟩
    change C * (∏ i∈J,F i) = _
    rw [hu,f1]; ring
  have bal2 : K*(∏ i ∈ I,F i)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S := by
    rw [←bal,←OddCyclotomicSeeds.prod_seed oa]
    dsimp only [K, J, F]
    rw [mul_assoc C,Finset.prod_sdiff inc]
  obtain ⟨T,R,d,e,dis,cover,hde,et,er⟩ := NinthRouting.split_support S hS bal2
  have st : T⊆S := cover ▸ Finset.subset_union_left
  have sr : R⊆S := cover ▸ Finset.subset_union_right
  have he : e≠0 := fun h => hc (by simpa [h] using hde.symm)
  have hd : d∣c := ⟨e,hde.symm⟩
  have seed_dvd : 3*C ∣ d*(fun S : Finset ℕ => ∏ q∈S,q) T :=
    (tK.trans (dvd_mul_right K ((fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T))).trans (dvd_of_eq et)
  have nr : 3∉R := by
    intro hr
    have dp := (dvd_mul_right 3 C).trans seed_dvd
    rcases Nat.prime_three.dvd_mul.mp dp with dh|ph
    · exact outside 3 (sr hr) (dh.trans hd)
    · obtain ⟨q,hq,hq3⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp ph
      have etq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS q (st hq)).1).mp hq3
      exact Finset.disjoint_left.mp dis (etq ▸ hq) hr
  let L := I.toList.map F
  have lp : L.prod = ∏ i ∈ I,F i := I.prod_map_toList F
  have cnt := FixedCoreAllocation.layer_count L R e he (fun q hq => hS q (sr hq))
    (by simpa only [lp] using er)
    (by
      intro A hA V hV
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp hA
      subst A
      exact exclude i (Finset.mem_toList.mp hi) V (hV.trans sr) (fun h => nr (hV h)))
  let g := c.gcd (3*C)
  have gcdcop : g.Coprime ((fun S : Finset ℕ => ∏ q∈S,q) T) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
    ((hS q (st hq)).1.coprime_iff_not_dvd.mpr (fun z => outside q (st hq) (z.trans (Nat.gcd_dvd_left _ _)))).symm)
  have gd : g∣d := gcdcop.dvd_of_dvd_mul_right ((Nat.gcd_dvd_right c (3*C)).trans seed_dvd)
  obtain ⟨f,hf⟩ := gd
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)
  have quo : c/g=f*e := by rw [←hde,hf,Nat.mul_assoc,Nat.mul_div_cancel_left _ gp]
  have fn : f≠0 := fun h => hc (by simpa [hf, h] using hde.symm)
  change I.card ≤ Ω (c/g)
  rw [quo,ArithmeticFunction.cardFactors_mul fn he]
  simpa only [L, List.length_map, Finset.length_toList] using cnt.trans (Nat.le_add_left _ (Ω f))


end FixedCoreOddLayers
namespace FixedCoreOddLayers
open Core1594323Support UniqueFactorizationMonoid
open scoped ArithmeticFunction.Omega ArithmeticFunction.Moebius

/-- Every nonsquarefree divisor index has a nontrivial core cost also.
The base scaling is u=d/rad(d), hence u is odd and at least three. -/
theorem nonsquarefree_charge {d : ℕ} (od : Odd d) (gt : 1<d) (nsq : ¬Squarefree d)
    {T : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T) (no3 : 3∉T) :
    (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T ≠ (fun S : Finset ℕ => ∏ q∈S,q) T := by
  intro bal
  let m := radical d
  let u := d/m
  have sq : Squarefree m := squarefree_radical
  have um : u*m=d := Nat.div_mul_cancel radical_dvd_self
  have m1 : 1< m := Nat.one_lt_radical_iff.mpr gt
  have om : Odd m := (Nat.odd_mul.mp (um ▸ od)).2
  have ou : Odd u := (Nat.odd_mul.mp (um ▸ od)).1
  have u1 : u≠1 := by intro e; apply nsq; simpa [←um,e] using sq
  have u3 : 3≤u := by have := Nat.odd_iff.mp ou; have := ou.pos; omega
  have supp (p : ℕ) (pp : p.Prime) (pu : p∣u) : p∣m := by
    have h := (pu.trans (dvd_mul_right u m))
    rw [um] at h
    have pm := Nat.mem_primeFactors.mpr ⟨pp,h,od.pos.ne'⟩
    rw [←Nat.primeFactors_radical d] at pm
    exact Nat.dvd_of_mem_primeFactors pm
  let y := 1/(2:ℚ)^u
  let C := ∏ e∈m.divisors.erase 1,(1+y^e)^(μ (m/e))
  have yp : 0<y := by dsimp [y]; positivity
  have y8 : y≤1/8 := by
    have bound : (2:ℚ)^3≤2^u := pow_le_pow_right₀ (by norm_num) u3
    apply one_div_le_one_div_of_le (by norm_num)
    exact bound
  have cp : 0<C := Finset.prod_pos fun e _ => zpow_pos (by positivity) _
  have hbal : (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d * (∏q∈T,ordCompl[2](q+1))=∏q∈T,q := by
    simpa only [Nat.add_comm 1] using bal
  have normalized := OddCycloNormal.normalize om ou supp
  rw [um,←Finset.mul_prod_erase m.divisors
    (fun e => (1+(1/(2:ℚ)^u)^e)^(μ (m/e))) (Nat.mem_divisors.mpr ⟨one_dvd _,om.pos.ne'⟩)] at normalized
  change ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d:ℚ) = (2:ℚ)^(u*m.totient) * ((1+y^1)^(μ (m/1))*C) at normalized
  rw [pow_one,Nat.div_one] at normalized
  have bounds := FixedCoreMobius.mobius_windows yp y8 m1 om sq
  change (1<(1+y)*C ∧ (1+y)*C<4/3) ∧ (μ m = -1 → 1/(1-2*y/3)<(1+y)/C ∧ (1+y)/C<1+y) at bounds
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq) with pos|neg
  · rw [pos,zpow_one] at normalized
    apply OddNormalizedPaths.even_parity hp no3 hbal (z:=((u*m.totient:ℕ):ℤ)) _ bounds.1
    simpa only [zpow_natCast] using normalized
  · rw [neg,zpow_neg_one] at normalized
    have win := bounds.2 neg
    have rr : 1/((1+y)⁻¹*C)=(1+y)/C := by field_simp
    rw [←rr] at win
    apply OddNormalizedPaths.odd_parity hp no3 ou u3 hbal (z:=((u*m.totient:ℕ):ℤ))
      (V:=(1+y)⁻¹*C) (by simpa only [zpow_natCast] using normalized) _ (by positivity)
    have scale : 2*y/3=2/(3*(2:ℚ)^u) := by dsimp only [y]; ring
    rw [scale] at win
    exact win

/-- The count applies to every finite support satisfying the odd part of
the unitary-perfect equation and the strict abundancy bound. -/
theorem divisor_count_from_balance {a c C : ℕ} {S : Finset ℕ} (oa : Odd a)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (gainS : (∏ q ∈ S,(1+1/(q:ℚ)))<2)
    (bal : C*(2^a+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    a.divisors.card-1 ≤ Ω (c / c.gcd (3*C)) := by
  rw [←Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd a,oa.pos.ne'⟩)]
  apply selected_seeds oa hc hS outside gainS bal (by rfl)
  intro i hi T hT no3 eq
  have mem := Finset.mem_of_mem_erase hi
  have dvd := Nat.dvd_of_mem_divisors mem
  have oi : Odd i := by obtain ⟨j,rfl⟩ := dvd; exact (Nat.odd_mul.mp oa).1
  by_cases sq : Squarefree i
  · have seedD := (Finset.dvd_prod_of_mem (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) mem).trans
      (dvd_of_eq (OddCyclotomicSeeds.prod_seed oa))
    have mod3 := congrArg ZMod.val (OddCyclotomicSeeds.squarefree_mod_eight i oi sq)
    have residue : ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) i)%8=3 := by
      simpa only [ZMod.val_natCast,show (3:ZMod 8).val=3 by decide] using mod3
    have mod1 := OddLayerModEight.neutral_seed oa seedD (fun q hq => hS q (hT hq)) no3
      (by simpa only [Nat.add_comm 1] using eq)
    have impossible : (1:ℕ)=3 := mod1.symm.trans residue
    omega
  · exact nonsquarefree_charge oi (by have := (Finset.mem_erase.mp hi).1; have := oi.pos; omega)
      sq (fun q hq => hS q (hT hq)) no3 eq

end FixedCoreOddLayers
end OddExponentTransfer

open scoped ArithmeticFunction.Omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H2_R1.H1 := by
  intro c hc _ B p _ _
  let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
  let k := Ω (c / c.gcd (3*C))
  let A := (Nat.factorial B) ^ k
  let f : ℕ → ℕ := fun a => ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)
  refine ⟨(Finset.range (A + 1)).sup f, ?_⟩
  intro a S b u _ _ hsub primes balance odd smooth _ _
  obtain ⟨simple,outside,gain,normalized⟩ :=
    OddExponentTransfer.FixedCoreOddLayers.normalize odd.pos hc hc.pos.ne' primes balance
  have bound := OddExponentTransfer.FixedCoreOddLayers.divisor_count_from_balance
    odd hc.pos.ne' simple outside gain normalized
  change a.divisors.card - 1 ≤ k at bound
  have ha0 : a ≠ 0 := odd.pos.ne'
  have hA0 : A ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero B)
  have hdvd : a ∣ A := by
    rw [← Nat.factorization_le_iff_dvd ha0 hA0]
    intro q
    by_cases hq : q ∈ a.primeFactors
    · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqa : q ∣ a := Nat.dvd_of_mem_primeFactors hq
      have hqB : q ≤ B := smooth q hq
      have hv : a.factorization q ≤ k := by
        have lower := Finset.card_le_card (Nat.divisors_subset_of_dvd ha0 (Nat.ordProj_dvd a q))
        rw [Nat.divisors_prime_pow hqp, Finset.card_map, Finset.card_range] at lower
        omega
      have hf : 1 ≤ (Nat.factorial B).factorization q :=
        hqp.factorization_pos_of_dvd (Nat.factorial_ne_zero B) (Nat.dvd_factorial hqp.pos hqB)
      have hA : A.factorization q = k * (Nat.factorial B).factorization q := by
        simp [A, Nat.factorization_pow]
      rw [hA]
      calc a.factorization q ≤ k := hv
        _ = k * 1 := (mul_one k).symm
        _ ≤ k * (Nat.factorial B).factorization q := Nat.mul_le_mul_left k hf
    · have h0 : a.factorization q = 0 := by
        rw [← Nat.support_factorization] at hq
        exact Finsupp.notMem_support_iff.mp hq
      rw [h0]
      exact Nat.zero_le _
  have haA : a ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hdvd
  have hu : u ≤ (Finset.range (A + 1)).sup f :=
    Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le haA))
  calc (S.filter (fun q => q % 3 = 1)).card ≤ S.card := Finset.card_filter_le _ _
    _ ≤ (Finset.Icc 3 u).card := Finset.card_le_card hsub
    _ ≤ u := by rw [Nat.card_Icc]; omega
    _ ≤ _ := hu
