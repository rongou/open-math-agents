import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1
import Mathlib

/-!
A246133, the Jones converse for odd composites having at least two prime factors.
Credit: @Deldor14. Statement and ancestor Jacobsthal reduction by @Pampasgras.
See also Helou and Terjanian, J. Number Theory 128 (2008), 475-499,
https://pure.psu.edu/en/publications/on-wolstenholmes-theorem-and-its-converse/ .
Split off any low block b with 2b < p^g and the next block starting
at p^(g+2). Removing p-parts in the factorial ratios gives a product
modulo p^3, using the ancestor Jacobsthal lemma for the high block.
A finite partition check then gives a uniform lower bound independent
of both the sizes of the gaps and the exponent of the prime in n.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1
open OMA.R_oeis_a246133_R1_H2_R1 OMA.R_oeis_a246133_R1_H2_R1_H2_R1
open Nat

/-- Finite partition test. For a fixed list only primes with p^3 at most
the product minus two matter. This does not depend on the block positions. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ D : List ℕ, (∀ j ∈ D, 0 < j) →
    3 ≤ D.sum → D.sum ≤ 15 → D.sum % 2 = 1 →
    (D.map Nat.centralBinom).prod ≡ 2 [MOD p^3] → ∀ j ∈ D, p ∣ j

/-- Residual obstruction after imposing the separated block sieve at every p ≥ 5. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ IsPrimePow n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p])) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) →
    (3 ∣ n →
      Nat.centralBinom (n / 3 ^ n.factorization 3) *
        (1 + 9 * (n / 3 ^ n.factorization 3) ^ 3) ≡ 2 [MOD 27]) →
    (∀ p : ℕ, p.Prime → 7 ≤ p → 2 ≤ n.factorization p →
      (Nat.centralBinom (n / p ^ n.factorization p) : ZMod (p ^ 5)) *
        (1 + 2 * ((n / p ^ n.factorization p : ℕ) : ZMod (p ^ 5)) ^ 3 * (p : ZMod (p ^ 5)) *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹) = 2) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → ∀ L : List (ℕ × ℕ),
      (∀ d ∈ L, 0 < d.1 ∧ 2*d.1 < p^d.2) →
      n / p ^ n.factorization p = L.foldr (fun d u => p^(d.2+2)*u+d.1) 0 →
      let D := L.map Prod.fst
      17 ≤ D.sum ∧ (D.map Nat.centralBinom).prod ≡ 2 [MOD p^3] ∧ p^3+2 ≤ 4^D.sum) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧
      ¬ Nat.centralBinom (n / p) ≡ 2 [MOD p ^ (3 * n.factorization p)]) ∨
    (3 ∣ n ∧ ¬ Nat.centralBinom (n / 3) * (1 + 9 * (n / 3) ^ 3) ≡ 2
      [MOD 3 ^ (3 * n.factorization 3)])

/-- Remove exactly the powers of p that occur in one factorial ratio. -/
theorem step_ratio {p A j g : ℕ} (hp : p.Prime) (ha : p^(g+2) ∣ A)
    (hj : 0 < j) (bound : j < p^g) :
    ∃ u v : ℕ, ¬p ∣ v ∧ u ≡ v [MOD p^3] ∧ (A+j)*v=j*u := by
  let : Fact p.Prime := ⟨hp⟩
  let t := padicValNat p j
  obtain ⟨v,hv⟩ := (show p^t ∣ j from pow_padicValNat_dvd)
  have nd : ¬p ∣ v := by
    intro bad
    exact pow_succ_padicValNat_not_dvd (p:=p) hj.ne'
      (by rw [pow_succ];exact (mul_dvd_mul_left _ bad).trans (dvd_of_eq hv.symm))
  have small : t < g := by
    by_contra! h
    exact (not_le_of_gt bound) ((Nat.pow_le_pow_right hp.pos h).trans
      (Nat.le_of_dvd hj ((show p^t ∣ j from pow_padicValNat_dvd))))
  have div : p^t * p^3 ∣ A := by rw [← pow_add];exact (pow_dvd_pow _ (by omega)).trans ha
  obtain ⟨w,hw⟩ := div
  refine ⟨p^3*w+v,v,nd,by simp [Nat.ModEq],?_⟩
  change j=p^t*v at hv
  rw [hw,hv];ring

theorem factorial_ratio {p A g : ℕ} (hp : p.Prime) (ha : p^(g+2) ∣ A)
    (b : ℕ) (bound : b < p^g) :
    ∃ u v : ℕ, ¬p ∣ v ∧ u ≡ v [MOD p^3] ∧
      (A+b).factorial*v=A.factorial*b.factorial*u := by
  induction b with
  | zero => exact ⟨1,1,hp.not_dvd_one,rfl,by simp⟩
  | succ b ih =>
    obtain ⟨u,v,nd,eq,r⟩ := ih (by omega)
    obtain ⟨x,y,n,e,t⟩ := step_ratio hp ha (by omega : 0 < b+1) bound
    refine ⟨u*x,v*y,fun bad => (hp.dvd_mul.mp bad).elim nd n,eq.mul e,?_⟩
    rw [← add_assoc, factorial_succ,factorial_succ b]
    calc
      _ = ((A+b).factorial*v)*((A+(b+1))*y) := by ring
      _ = _ := by rw [r,t];ring

/-- The gap gives a product modulo p^3 even when b has many digits. -/
theorem gap {p A b g : ℕ} (hp : p.Prime) (ha : p^(g+2) ∣ A)
    (bound : 2*b < p^g) :
    centralBinom (A+b) ≡ centralBinom A*centralBinom b [MOD p^3] := by
  obtain ⟨u,v,nd,eq,r⟩ := factorial_ratio hp ha b (by omega)
  obtain ⟨x,y,n,e,t⟩ := factorial_ratio hp (ha.mul_left 2) (2*b) bound
  have nu : ¬p ∣ u := fun h => nd ((eq.dvd_iff (dvd_pow_self _ (by decide : 3 ≠ 0))).mp h)
  have ident : centralBinom (A+b) * (u*u*y) = centralBinom A*centralBinom b*(x*v*v) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < A.factorial*b.factorial*(A.factorial*b.factorial) by positivity)
    calc
      _ = centralBinom (A+b)*(A.factorial*b.factorial*u)*(A.factorial*b.factorial*u)*y := by ring
      _ = centralBinom (A+b)*(A+b).factorial*(A+b).factorial*y*(v*v) := by rw [← r]; ring
      _ = (2*A+2*b).factorial*y*(v*v) := by rw [centralBinom_mul_factorial_sq,mul_add]
      _ = _ := by rw [t,← centralBinom_mul_factorial_sq,← centralBinom_mul_factorial_sq];ring
  have c := (hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ u*u*y from fun h =>
    (hp.dvd_mul.mp h).elim (fun k => (hp.dvd_mul.mp k).elim nu nu) n)).pow_left 3
  apply Nat.ModEq.cancel_right_of_coprime c.gcd_eq_one
  rw [ident]
  apply Nat.ModEq.mul_left
  exact ((e.mul eq.symm).mul eq.symm).trans (by ring_nf;exact Nat.ModEq.refl _)

theorem blocks {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) (L : List (ℕ × ℕ))
    (ok : ∀ d ∈ L, 0 < d.1 ∧ 2*d.1 < p^d.2) :
    let m := L.foldr (fun d u => p^(d.2+2)*u+d.1) 0
    let D := L.map Prod.fst
    centralBinom m ≡ (D.map centralBinom).prod [MOD p^3] ∧
    m % 2 = D.sum % 2 ∧
    (D.sum ≤ 1 → m ≤ 1) ∧
    ((∀ j ∈ D, p ∣ j) → p ∣ m) := by
  induction L with
  | nil => simp [Nat.ModEq]
  | cons d L ih =>
    obtain ⟨pos,bd⟩ := ok d (by simp)
    have rest : ∀ j ∈ L, 0 < j.1 ∧ 2*j.1 < p^j.2 := fun j hj => ok j (by simp [hj])
    let u := L.foldr (fun d z => p^(d.2+2)*z+d.1) 0
    obtain ⟨c,modulo,_,_⟩ := ih rest
    simp only [List.foldr_cons,List.map_cons,List.prod_cons,List.sum_cons]
    refine ⟨?_,?_,?_,?_⟩
    · have h := gap hp (dvd_mul_right (p^(d.2+2)) u) bd
      rw [mul_comm (centralBinom d.1)]
      exact h.trans (((cb_pow_modEq_p3 p hp big (d.2+2) u).trans c).mul_right _)
    · have oddp := hp.eq_two_or_odd.resolve_left (by omega)
      have po : p^(d.2+2) % 2 = 1 := by rw [Nat.pow_mod,oddp,one_pow];decide
      rw [Nat.add_mod,Nat.mul_mod,po,one_mul,modulo,Nat.mod_mod,add_comm]
      exact (Nat.add_mod _ _ _).symm
    · cases L with
      | nil => simp
      | cons a l =>
        have := (rest a (by simp)).1
        simp only [List.map_cons,List.sum_cons]
        omega
    · intro hd
      exact dvd_add ((dvd_pow_self _ (by omega : d.2+2 ≠ 0)).mul_right _)
        (hd d.1 (by simp))

theorem prod_bound (D : List ℕ) :
    2^D.sum ≤ (D.map centralBinom).prod ∧ (D.map centralBinom).prod ≤ 4^D.sum := by
  have lower (n : ℕ) : 2^n ≤ centralBinom n := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
      rw [succ_mul_centralBinom_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left (n+1) ih]
  induction D with
  | nil => simp
  | cons j ds ih =>
    obtain ⟨a,b⟩ := ih
    simp only [List.sum_cons,List.map_cons,List.prod_cons,pow_add]
    exact ⟨Nat.mul_le_mul (lower _) a,Nat.mul_le_mul (centralBinom_le_four_pow _) b⟩

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1.H3 := by
  intro small obstruction n oddn h1 notpower digits cubes three repeated
  apply obstruction n oddn h1 notpower digits cubes three repeated
  intro p hp big divides L ok rep
  let m := n / p ^ n.factorization p
  let D := L.map Prod.fst
  have name : m=L.foldr (fun d u => p^(d.2+2)*u+d.1) 0 := rep
  have nd : ¬p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
  have split : p ^ n.factorization p * m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : 1 < m := by
    by_contra! h
    have hh : m=1 := by
      by_cases z : m=0
      · rw [z,mul_zero] at split;omega
      omega
    rw [hh,mul_one] at split
    exact notpower ((isPrimePow_nat_iff n).mpr ⟨p,_,hp,hp.factorization_pos_of_dvd (by omega) divides,split⟩)
  have om : m%2=1 := by
    have z := Nat.odd_iff.mp oddn
    rw [← split,Nat.mul_mod] at z
    by_contra h
    rw [show m%2=0 by omega,mul_zero] at z
    omega
  have data := blocks hp big L ok
  rw [← name] at data
  obtain ⟨eq,par,unit,div⟩ := data
  have lift : (D.map centralBinom).prod ≡ 2 [MOD p^3] :=
    eq.symm.trans (cubes p hp big divides)
  have oddD : D.sum % 2 = 1 := par.symm.trans om
  have many : 3 ≤ D.sum := by
    have q : ¬D.sum ≤ 1 := fun h => (not_le_of_gt hm) (unit h)
    omega
  have minSum : 17 ≤ D.sum := by
    by_contra! h
    apply nd
    apply div
    apply small p hp big D _ many (by omega) oddD lift
    intro j hj
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hj
    exact (ok d mem).1
  obtain ⟨low,high⟩ := prod_bound D
  have large : 2^3 ≤ (D.map centralBinom).prod := (Nat.pow_le_pow_right (by decide) many).trans low
  have dv : p^3 ∣ (D.map centralBinom).prod-2 :=
    Nat.dvd_of_mod_eq_zero (by rw [Nat.sub_mod_eq_zero_of_mod_eq lift])
  have le := Nat.le_of_dvd (show 0 < (D.map centralBinom).prod-2 by omega) dv
  exact ⟨minSum,lift,by change p^3+2 ≤ 4^D.sum;omega⟩

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1
