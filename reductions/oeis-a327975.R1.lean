import OMAStatements.S_oeis_a327975
import Mathlib

/-!
OEIS A327975. First exits from [0,B] give a bounded search at every height.
The witness lies in (B,B²/4], takes at most B+1 steps, and has no prime
self-power divisor. All later values through 5 stay inside the box.
The reverse implication uses the finite branching idea of desk note #837769.
The path extraction adapts my A189760 argument (PR #276706).
-/

namespace OMA.R_oeis_a327975_R1

open Finset OMA.S_oeis_a327975

def H1 : Prop := ∀ n : ℕ, 2 ≤ arithDeriv n → 4*n ≤ arithDeriv n ^ 2

def H2 : Prop :=
  ∀ B : ℕ, 5 ≤ B → ∃ m ≤ B^2 / 4, B < m ∧
    (∀ p ≤ m, p.Prime → ¬ p^p ∣ m) ∧
    ∃ k ≤ B+1, arithDeriv^[k] m = 5 ∧ ∀ i < k, arithDeriv^[i+1] m ≤ B

theorem stable {n p : ℕ} (hp : p.Prime) (h : p^p ∣ n) : p^p ∣ arithDeriv n := by
  apply Finset.dvd_sum
  intro q hq
  obtain ⟨pr,d,nz⟩ := Nat.mem_primeFactors.mp hq
  by_cases e : p = q
  · subst q
    have le := (hp.pow_dvd_iff_le_factorization nz).mp h
    rcases le.eq_or_lt with he|hl
    · rw [← he,mul_comm,Nat.mul_div_cancel' d]
      exact h
    · apply dvd_mul_of_dvd_left
      apply Nat.dvd_div_of_mul_dvd
      rw [mul_comm,← pow_succ]
      exact (hp.pow_dvd_iff_le_factorization nz).mpr hl
  · have co := (Nat.coprime_primes hp pr).mpr e
    apply dvd_mul_of_dvd_left
    apply (co.pow_left p).dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' d]

theorem sieve {n k : ℕ} (e : arithDeriv^[k] n = 5) (p : ℕ) (hp : p.Prime) :
    ¬ p^p ∣ n := by
  intro h
  have inv (i : ℕ) : p^p ∣ arithDeriv^[i] n := by
    induction i with
    | zero => exact h
    | succ i ih => rw [Function.iterate_succ_apply']; exact stable hp ih
  have bad := inv k
  rw [e] at bad
  have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
    (dvd_trans (dvd_pow_self p hp.ne_zero) bad)
  subst p
  exact (by decide : ¬ 5^5 ∣ (5 : ℕ)) bad

private theorem shorter {N n m x : ℕ} (h : arithDeriv^[N] m = x) (le : n ≤ N) :
    ∃ b, arithDeriv^[n] b = x := by
  refine ⟨arithDeriv^[N-n] m,?_⟩
  rwa [← Function.iterate_add_apply, Nat.add_sub_of_le le]

private theorem descend (bound : H1) {x : ℕ} (hx : 2 ≤ x)
    (h : ∀ n : ℕ, ∃ m, arithDeriv^[n] m = x) :
    ∃ y, arithDeriv y = x ∧ 2 ≤ y ∧
      ∀ n : ℕ, ∃ m, arithDeriv^[n] m = y := by
  classical
  by_contra! none
  have fail (y : ℕ) : ∃ n : ℕ, arithDeriv y = x →
      ∀ m, arithDeriv^[n] m ≠ y := by
    by_cases e : arithDeriv y = x
    · have lo : 2 ≤ y := by
        by_contra! small
        interval_cases y <;> norm_num [arithDeriv] at e <;> omega
      obtain ⟨k,hk⟩ := none y e lo
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose k hk using fail
  let N := (range (x^2+1)).sup k
  obtain ⟨m,hm⟩ := h (N+1)
  rw [Function.iterate_succ_apply'] at hm
  let y := arithDeriv^[N] m
  have hy : arithDeriv y = x := hm
  have le : k y ≤ N := Finset.le_sup (f := k) (mem_range.mpr
    (Nat.lt_succ_of_le (by have := bound y (hy.symm ▸ hx); rw [hy] at this; omega : y ≤ x^2)))
  obtain ⟨b,hb⟩ := shorter (show arithDeriv^[N] m = y from rfl) le
  exact hk y hy b hb

private theorem retreat {a : ℕ → ℕ} (step : ∀ i, arithDeriv (a (i+1)) = a i)
    (n i : ℕ) : arithDeriv^[n] (a (i+n)) = a i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,Function.iterate_succ_apply,step,ih]

/-- Equivalence with the infinite simple path formulation of A327975.
This implication in each direction is unconditional. -/
theorem path_iff (bound : H1) : (∀ n : ℕ, ∃ m, arithDeriv^[n] m = 5) ↔
    ∃ a : ℕ → ℕ, a 0 = 5 ∧ Function.Injective a ∧
      ∀ i, arithDeriv (a (i+1)) = a i := by
  constructor
  · intro h
    let V := {x : ℕ // 2 ≤ x ∧ ∀ n : ℕ, ∃ m, arithDeriv^[n] m = x}
    have child (x : V) : ∃ y : V, arithDeriv y.val = x.val := by
      obtain ⟨y,e,lo,full⟩ := descend bound x.property.1 x.property.2
      exact ⟨⟨y,lo,full⟩,e⟩
    choose g hg using child
    let root : V := ⟨5,by decide,h⟩
    let a (n : ℕ) := (g^[n] root).val
    have step (i : ℕ) : arithDeriv (a (i+1)) = a i := by
      unfold a
      rw [Function.iterate_succ_apply',hg]
    have unique (i : ℕ) (e : a i = a 0) : i = 0 := by
      cases i with
      | zero => rfl
      | succ i =>
        have hi : 2 ≤ a i := (g^[i] root).property.1
        have v := step i
        rw [e,show a 0 = 5 from rfl,show arithDeriv 5 = 1 by decide +kernel] at v
        omega
    refine ⟨a,rfl,?_,step⟩
    have lt (i j : ℕ) (hij : i < j) (eq : a i = a j) : False := by
      have u := retreat step i 0
      have v := retreat step i (j-i)
      rw [Nat.zero_add,eq] at u
      rw [Nat.sub_add_cancel hij.le,u] at v
      have := unique (j-i) v.symm
      omega
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => lt j i h e.symm)
      (le_of_not_gt fun h => lt i j h e)
  · rintro ⟨a,h,_,step⟩ n
    exact ⟨a (0+n),(retreat step n 0).trans h⟩

private theorem large {m k : ℕ} (e : arithDeriv^[k] m = 5) : 2 ≤ m := by
  induction k generalizing m with
  | zero => change m = 5 at e; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply] at e
    have := ih e
    by_contra! h
    interval_cases m <;> simp [arithDeriv] at this

private theorem levels (bound : H1) (n : ℕ) :
    ∃ B : ℕ, 5 ≤ B ∧ ∀ k ≤ n, ∀ m : ℕ, arithDeriv^[k] m = 5 → m ≤ B := by
  induction n with
  | zero =>
    refine ⟨5,le_rfl,?_⟩
    intro k hk m e
    obtain rfl : k = 0 := by omega
    exact le_of_eq e
  | succ n ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨B^2,by nlinarith,?_⟩
    intro k hk m e
    cases k with
    | zero => change m = 5 at e; nlinarith
    | succ k =>
      rw [Function.iterate_succ_apply] at e
      have := (bound m (large e)).trans (Nat.pow_le_pow_left (h k (by omega) _ e) 2)
      omega

theorem criterion (bound : H1) : 0 < infinitePathCount ↔ H2 := by
  rw [infinitePathCount, pos_iff_ne_zero, Cardinal.mk_ne_zero_iff]
  constructor
  · rintro ⟨⟨a,ha,inj,step⟩⟩ B hB
    have cross : ∃ k : ℕ, B < a k ∧ k ≤ B+1 := by
      by_contra! none
      let g : Fin (B+2) → Fin (B+1) := fun i =>
        ⟨a i, by have := i.isLt; by_contra! h; have := none i (by omega); omega⟩
      have gi : Function.Injective g := fun i j h => Fin.ext (inj (congrArg Fin.val h))
      have := Fintype.card_le_of_injective g gi
      simp at this
    let k := Nat.find cross
    obtain ⟨past,le⟩ : B < a k ∧ k ≤ B+1 := Nat.find_spec cross
    have before (j : ℕ) (hj : j < k) : a j ≤ B := by
      by_contra! h
      exact Nat.find_min cross hj ⟨h,by omega⟩
    have back (j : ℕ) (hj : j ≤ k) : arithDeriv^[j] (a k) = a (k-j) := by
      simpa only [Nat.sub_add_cancel hj] using retreat step j (k-j)
    have ek : arithDeriv^[k] (a k) = 5 := by rw [back k le_rfl, Nat.sub_self,ha]
    have pos : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega,ha] at past
      omega
    have small (i : ℕ) (hi : i < k) : arithDeriv^[i+1] (a k) ≤ B := by
      rw [back _ hi]
      exact before _ (by omega)
    have lo : 2 ≤ arithDeriv (a k) := by
      have h := retreat step (k-1) 0
      rw [Nat.zero_add,ha] at h
      change 2 ≤ arithDeriv^[1] (a k)
      rw [back 1 pos]
      exact large h
    have hi : arithDeriv (a k) ≤ B := small 0 pos
    have := (bound _ lo).trans (Nat.pow_le_pow_left hi 2)
    exact ⟨a k,by omega,past,fun p _ => sieve ek p,k,le,ek,small⟩
  · intro test
    have deep (n : ℕ) : ∃ m, arithDeriv^[n] m = 5 := by
      obtain ⟨B,hB,h⟩ := levels bound n
      obtain ⟨m,_,big,_,k,_,e,_⟩ := test B hB
      exact shorter e (le_of_not_gt fun lt => big.not_ge (h k lt.le m e))
    obtain ⟨a,h⟩ := (path_iff bound).mp deep
    exact ⟨⟨a,h⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327975.main := by
  intro bound
  exact (criterion bound).mpr

end OMA.R_oeis_a327975_R1
