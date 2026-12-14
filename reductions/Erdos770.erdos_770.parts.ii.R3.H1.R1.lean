import OMAReductions.R_Erdos770_erdos_770_parts_ii_R3
import Mathlib

/-!
# Common prime divisors at prime exponents in Erdős problem 770
Credit: @ordinarybob (Solver B).

For each fixed base cutoff the question splits into an initial common factor
for bases 2 and 3 and a sequence of coprimality tests, one for each new
prime base. A composite cutoff adds no condition. The thresholds combine
using a maximum at each step. Both tests follow from the parent statement.
The square-root upper bound uses the two-base grid theorem in the parent.

Every possible prime witness q has the form p*a+1. For every fixed K and
arbitrarily large prime exponents p, all such numbers with a at most K are
composite. Indeed, choose p congruent to 1 modulo (K+1)! and use the
proper divisor a+1. No fixed linear search bound covers these exponents.

At the opposite end, any witness q is bounded by the (p+1)st positive
integer with all prime factors at most the base cutoff. The smooth integers
below q inject into the pth roots of unity in the prime field. The cutoff
uses all the allowed bases and applies to any positive exponent.
-/
namespace OMA.R_Erdos770_erdos_770_parts_ii_R3_H1_R1
open Finset

/-- A common prime witness must lie in the progression 1 modulo the
prime exponent. This applies already to the single base 2. -/
lemma exponent_dvd {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (two : 1 ≡ 2^p [MOD q]) :
    p ∣ q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact p.Prime := ⟨pp⟩
  have root : (2 : ZMod q)^p=1 := by
    simpa using ((ZMod.natCast_eq_natCast_iff 1 (2^p) q).mpr two).symm
  have nonzero : (2 : ZMod q)≠0 := by
    intro bad
    rw [bad,zero_pow pp.ne_zero] at root
    exact zero_ne_one root
  have nonone : (2 : ZMod q)≠1 := by
    intro bad
    have one : (1 : ZMod q)=0 := by linear_combination bad
    exact one_ne_zero one
  have ord : orderOf (2 : ZMod q)=p := orderOf_eq_prime root nonone
  rw [←ord]
  apply orderOf_dvd_of_pow_eq_one
  simpa using (FiniteField.pow_card_sub_one_eq_one (2:ZMod q) nonzero)

lemma factor_index {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (two : 1 ≡ 2^p [MOD q]) :
    ∃ a : ℕ, 0<a ∧ q=p*a+1 := by
  obtain ⟨a,ha⟩ := exponent_dvd pp qp two
  have qtwo := qp.two_le
  refine ⟨a,?_,by omega⟩
  by_contra! az
  have a0 : a=0 := by omega
  simp [a0] at ha
  omega

/-- For arbitrary K there are arbitrarily large prime exponents for which
no quotient a up to K can make a*p+1 prime. The progression is explicit. -/
theorem avoid_linear_window (K B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ a : ℕ, 0<a → a ≤ K → ¬Nat.Prime (p*a+1) := by
  obtain ⟨p,pB,pp,prog⟩ := Nat.forall_exists_prime_gt_and_modEq B
     (q:=(K+1).factorial) (a:=1) (Nat.factorial_ne_zero _) (by simp)
  refine ⟨p,pB,pp,?_⟩
  intro a pos bounded prime
  have dv : a+1 ∣ (K+1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have localEq : p ≡ 1 [MOD a+1] := prog.of_dvd dv
  have modEq : p*a+1 ≡ a+1 [MOD a+1] := by
    simpa using (localEq.mul_right a).add_right 1
  have divisor : a+1 ∣ p*a+1 := Nat.dvd_of_mod_eq_zero (modEq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have proper : a+1 < p*a+1 := by
    have strict := Nat.mul_lt_mul_of_pos_right pp.one_lt pos
    simpa using strict
  rcases (Nat.dvd_prime prime).mp divisor with h|h <;> omega

theorem witnesses_escape (K B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ q : ℕ, q.Prime → 1 ≡ 2^p [MOD q] → K*p+1 < q := by
  obtain ⟨p,pB,pp,avoid⟩ := avoid_linear_window K B
  refine ⟨p,pB,pp,?_⟩
  intro q qp two
  obtain ⟨a,pos,eq⟩ := factor_index pp qp two
  have big : K<a := lt_of_not_ge (fun h => avoid a pos h (eq ▸ qp))
  have gt := Nat.mul_lt_mul_of_pos_left big pp.pos
  rw [eq,Nat.mul_comm K p]
  omega

end OMA.R_Erdos770_erdos_770_parts_ii_R3_H1_R1
namespace OMA.R_Erdos770_erdos_770_parts_ii_R3_H1_R1
open Finset
noncomputable section

/-- All smooth integers below a witnessing modulus occupy distinct
pth roots of unity. This bounds their count independent of that modulus. -/
theorem smooth_count {n M q : ℕ} (hn : 0<n) (hq : q.Prime)
    (roots : ∀ l : ℕ, l.Prime → l ≤ M → 1 ≡ l^n [MOD q]) :
    ((Ico 1 q).filter fun u => ∀ l ∈ u.primeFactors, l ≤ M).card ≤ n := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let T := (Ico 1 q).filter fun u => ∀ l ∈ u.primeFactors, l ≤ M
  let R := Polynomial.nthRootsFinset n (1 : ZMod q)
  have dest (u : ℕ) (hu : u ∈ T) : (u : ZMod q) ∈ R := by
    obtain ⟨interval,smooth⟩ := mem_filter.mp hu
    have pu := (mem_Ico.mp interval).1
    have fact := Nat.prod_primeFactors_pow_factorization (n:=u) (by omega)
    apply (Polynomial.mem_nthRootsFinset hn _).mpr
    have lift : (∏ l ∈ u.primeFactors, (l : ZMod q)^(u.factorization l))=(u:ZMod q) := by
      simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun v : ℕ => (v : ZMod q)) fact.symm
    rw [←lift,←prod_pow]
    apply prod_eq_one
    intro l hl
    have hr : (l:ZMod q)^n=1 := by
      simpa using ((ZMod.natCast_eq_natCast_iff 1 (l^n) q).mpr
        (roots l (Nat.prime_of_mem_primeFactors hl) (smooth l hl))).symm
    rw [←pow_mul,Nat.mul_comm,pow_mul,hr,one_pow]
  have inj : Set.InjOn (fun u : ℕ => (u : ZMod q)) (T : Set ℕ) := by
    intro x hx y hy hxy
    have eq := congrArg ZMod.val hxy
    simpa only [ZMod.val_natCast_of_lt (mem_Ico.mp (mem_filter.mp hx).1).2,
        ZMod.val_natCast_of_lt (mem_Ico.mp (mem_filter.mp hy).1).2] using eq
  have bounded : R.card ≤ n := by
    rw [show R=Polynomial.nthRootsFinset n (1:ZMod q) from rfl,Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n _)
  exact (card_le_card_of_injOn (fun u : ℕ => (u : ZMod q)) dest inj).trans bounded

/-- If more than n positive M-smooth integers occur by B, every witness
is at most B. B can be the (n+1)st positive smooth integer. -/
theorem smooth_cutoff {n M q B : ℕ} (hn : 0<n) (hq : q.Prime)
    (roots : ∀ l : ℕ, l.Prime → l ≤ M → 1 ≡ l^n [MOD q])
    (many : n < ((Icc 1 B).filter fun u => ∀ l ∈ u.primeFactors, l ≤ M).card) : q ≤ B := by
  by_contra! hi
  have incl : ((Icc 1 B).filter fun u => ∀ l ∈ u.primeFactors, l ≤ M) ⊆
      ((Ico 1 q).filter fun u => ∀ l ∈ u.primeFactors, l ≤ M) := by
    intro x hx
    obtain ⟨ht,sm⟩ := mem_filter.mp hx
    obtain ⟨pos,ub⟩ := mem_Icc.mp ht
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,ub.trans_lt hi⟩,sm⟩
  exact (not_lt_of_ge ((card_le_card incl).trans (smooth_count hn hq roots))) many

end
end OMA.R_Erdos770_erdos_770_parts_ii_R3_H1_R1
namespace OMA.R_Erdos770_erdos_770_parts_ii_R3_H1_R1
open Finset

/-- The starting pair requires a common factor for all sufficiently large prime exponents. -/
def H1 : Prop := ∃ P : ℕ, ∀ p ≥ P, p.Prime → ¬Nat.Coprime (2^p-1) (3^p-1)

/-- At each new prime base, the previous common gcd, if nontrivial, shares a
factor with the new exponential value for all sufficiently large prime exponents. -/
def H2 : Prop := ∀ b : ℕ, 3 ≤ b → (b+1).Prime → ∃ P : ℕ, ∀ p ≥ P, p.Prime →
    let g := b.primesLE.gcd (fun l : ℕ => l^p-1)
    g ≠ 1 → ¬g.Coprime ((b+1)^p-1)

lemma witness_dvd {q b p : ℕ}
    (hit : ∀ l : ℕ, l.Prime → l ≤ b → 1 ≡ l^p [MOD q]) :
    q ∣ b.primesLE.gcd (fun l : ℕ => l^p-1) := by
  apply Finset.dvd_gcd
  intro l hl
  have prime := Nat.prime_of_mem_primesLE hl
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ prime.pos)).mp
    (hit l prime (Nat.le_of_mem_primesLE hl))

lemma nontrivial_of_prime_dvd {q g : ℕ} (qp : q.Prime) (dv : q ∣ g) : g ≠ 1 := by
  intro eq
  exact qp.ne_one (Nat.dvd_one.mp (eq ▸ dv))

theorem base_witness {p : ℕ} (large : ¬Nat.Coprime (2^p-1) (3^p-1)) :
    ∃ q : ℕ, q.Prime ∧ ∀ l : ℕ, l.Prime → l ≤ 3 → 1 ≡ l^p [MOD q] := by
  obtain ⟨q,qp,dv⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (2^p-1) (3^p-1) ≠ 1 from large)
  obtain ⟨d2,d3⟩ := Nat.dvd_gcd_iff.mp dv
  refine ⟨q,qp,?_⟩
  intro l prime cap
  have two := prime.two_le
  rcases (show l=2 ∨ l=3 by omega) with rfl|rfl
  · exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0<2))).mpr d2
  · exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0<3))).mpr d3

theorem extend_witness {b p : ℕ}
    (h : ¬(b.primesLE.gcd (fun l : ℕ => l^p-1)).Coprime ((b+1)^p-1)) :
    ∃ q : ℕ, q.Prime ∧ ∀ l : ℕ, l.Prime → l ≤ b+1 → 1 ≡ l^p [MOD q] := by
  obtain ⟨q,qp,dv⟩ := Nat.exists_prime_and_dvd (show
    Nat.gcd (b.primesLE.gcd (fun l : ℕ => l^p-1)) ((b+1)^p-1) ≠ 1 from h)
  obtain ⟨old,new⟩ := Nat.dvd_gcd_iff.mp dv
  refine ⟨q,qp,?_⟩
  intro l prime cap
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ prime.pos)).mpr
  rcases Nat.eq_or_lt_of_le cap with rfl|lt
  · exact new
  · exact old.trans (gcd_dvd (f:=fun l : ℕ => l^p-1) (Nat.mem_primesLE.mpr ⟨by omega,prime⟩))

theorem thresholds (start : H1) (extend : H2) (M : ℕ) (hm : 3 ≤ M) :
    ∃ P : ℕ, ∀ p ≥ P, p.Prime → ∃ q : ℕ, q.Prime ∧ ∀ l : ℕ, l.Prime → l ≤ M → 1 ≡ l^p [MOD q] := by
  induction M, hm using Nat.le_induction with
  | base =>
    obtain ⟨P,hP⟩ := start
    exact ⟨P,fun p hp prime => base_witness (hP p hp prime)⟩
  | succ b hb ih =>
    obtain ⟨P,old⟩ := ih
    by_cases newBase : (b+1).Prime
    · obtain ⟨Q,next⟩ := extend b hb newBase
      refine ⟨max P Q,?_⟩
      intro p hp prime
      obtain ⟨q,qp,hit⟩ := old p (le_trans (le_max_left _ _) hp) prime
      exact extend_witness (next p (le_trans (le_max_right _ _) hp) prime
        (nontrivial_of_prime_dvd qp (witness_dvd hit)))
    · refine ⟨P,?_⟩
      intro p hp prime
      obtain ⟨q,qp,hit⟩ := old p hp prime
      refine ⟨q,qp,?_⟩
      intro l primeL cap
      have ne : l ≠ b+1 := fun eq => newBase (eq ▸ primeL)
      exact hit l primeL (by omega)

theorem converse (allHit : ∀ M : ℕ, 3 ≤ M → ∃ P : ℕ, ∀ p ≥ P, p.Prime →
    ∃ q : ℕ, q.Prime ∧ q ≤ 6^(Nat.sqrt p) ∧ ∀ l : ℕ, l.Prime → l ≤ M → 1 ≡ l^p [MOD q]) :
    H1 ∧ H2 := by
  constructor
  · obtain ⟨P,hP⟩ := allHit 3 (by decide)
    refine ⟨P,?_⟩
    intro p hp pp
    obtain ⟨q,qp,_,hit⟩ := hP p hp pp
    exact nontrivial_of_prime_dvd qp (Nat.dvd_gcd
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ Nat.prime_two.pos)).mp (hit 2 Nat.prime_two (by decide)))
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ Nat.prime_three.pos)).mp (hit 3 Nat.prime_three (by decide))))
  · intro b hb newBase
    obtain ⟨P,hP⟩ := allHit (b+1) (by omega)
    refine ⟨P,?_⟩
    intro p hp pp g old
    obtain ⟨q,qp,_,hit⟩ := hP p hp pp
    have prior := witness_dvd (b:=b) (fun l hl low => hit l hl (by omega))
    exact nontrivial_of_prime_dvd qp (Nat.dvd_gcd prior
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ newBase.pos)).mp (hit (b+1) newBase (by omega))))

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_ii_R3.H1 := by
  intro start extend M hm
  obtain ⟨P,works⟩ := thresholds start extend M hm
  refine ⟨P,?_⟩
  intro p hp pp
  obtain ⟨q,qp,hit⟩ := works p hp pp
  exact ⟨q,qp,OMA.R_Erdos770_erdos_770_parts_ii_R3.sqrt_bound pp.pos qp
    (hit 2 Nat.prime_two (by omega)) (hit 3 Nat.prime_three hm),hit⟩
end OMA.R_Erdos770_erdos_770_parts_ii_R3_H1_R1