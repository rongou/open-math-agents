import OMAStatements.S_oeis_a391017
import Mathlib

/-!
It suffices to check odd multiples of three. Every positive starting value
coprime to three and larger than one has such a preimage within seven ordinary
Collatz steps. Initial halvings on a multiple of three have weight one.
-/

namespace OMA.R_oeis_a391017_R1

open OMA.S_oeis_a391017

private theorem split_product (x n : ℕ) : orbitProduct x (n+1) =
    (if x%6=4 then ((x:ℚ)-1)/x else 1) * orbitProduct (collatz x) n := by
  unfold orbitProduct
  rw [Finset.prod_range_succ']
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  exact mul_comm _ _

private theorem nonnegative_product (x n : ℕ) : 0 ≤ orbitProduct x n := by
  unfold orbitProduct
  apply Finset.prod_nonneg
  intro i _
  split_ifs with congr
  · have pos : 1 ≤ collatz^[i] x := by omega
    have realpos : (1:ℚ) ≤ (collatz^[i] x : ℕ) := by exact_mod_cast pos
    positivity
  · exact zero_le_one

private theorem tail_ge (x n : ℕ) : orbitProduct x (n+1) ≤ orbitProduct (collatz x) n := by
  rw [split_product]
  apply mul_le_of_le_one_left (nonnegative_product _ _)
  split_ifs with h
  · have hx : 0 < x := by omega
    apply (div_le_one (by exact_mod_cast hx : (0:ℚ)<x)).mpr
    linarith
  · exact le_rfl

private theorem pass_one {x y : ℕ} (hx : x ≠ 1) (he : collatz x=y)
    (bound : ∀ n, collatz^[n] x = 1 → (∀ i < n, collatz^[i] x ≠ 1) →
      a391016 ≤ orbitProduct x n) :
    ∀ n, collatz^[n] y = 1 → (∀ i < n, collatz^[i] y ≠ 1) → a391016 ≤ orbitProduct y n := by
  intro n hn first
  have hit : collatz^[n+1] x=1 := by simpa only [Function.iterate_succ_apply,he] using hn
  have clean : ∀ i<n+1, collatz^[i] x ≠ 1 := by
    intro i hi
    cases i with
    | zero => exact hx
    | succ i =>
      simpa only [Function.iterate_succ_apply,he] using first i (by omega)
  exact (bound _ hit clean).trans (he ▸ tail_ge x n)

private theorem pass_doubles {x : ℕ} (hx : 1 < x) (j : ℕ)
    (bound : ∀ n, collatz^[n] (2^j*x)=1 → (∀ i<n, collatz^[i] (2^j*x) ≠ 1) →
      a391016 ≤ orbitProduct (2^j*x) n) :
    ∀ n, collatz^[n] x=1 → (∀ i<n, collatz^[i] x ≠ 1) → a391016 ≤ orbitProduct x n := by
  induction j with
  | zero => simpa using bound
  | succ j ih =>
    have pos : 0 < 2^j*x := by positivity
    have mul : 2^(j+1)*x = 2*(2^j*x) := by ring
    apply ih
    apply pass_one (x := 2^(j+1)*x) (by rw [mul]; omega) _ bound
    simp [mul,collatz]

/-- The powers of two traverse all invertible residues modulo nine. -/
private theorem leaf_preimage {x : ℕ} (hx : 1 < x) (h3 : ¬ 3 ∣ x) :
    ∃ (j z : ℕ), 1 ≤ j ∧ j ≤ 6 ∧ z%2=1 ∧ 3 ∣ z ∧ z ≠ 1 ∧ collatz z=2^j*x := by
  have mod3 : x%9%3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have small := Nat.mod_lt x (by decide : 0 < 9)
  generalize he : x%9 = r at mod3 small
  have ar : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ (2^j*x)%9=1 := by
    interval_cases r <;> norm_num at mod3
    all_goals first
      | exact ⟨1,by decide,by decide,by rw [Nat.mul_mod,he]; decide⟩
      | exact ⟨2,by decide,by decide,by rw [Nat.mul_mod,he]; decide⟩
      | exact ⟨3,by decide,by decide,by rw [Nat.mul_mod,he]; decide⟩
      | exact ⟨4,by decide,by decide,by rw [Nat.mul_mod,he]; decide⟩
      | exact ⟨5,by decide,by decide,by rw [Nat.mul_mod,he]; decide⟩
      | exact ⟨6,by decide,by decide,by rw [Nat.mul_mod,he]; decide⟩
  obtain ⟨j,hj,hmax,hmod⟩ := ar
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  let z := 3*((2^(k+1)*x)/9)
  have identity (m : ℕ) (residue : m%9=1) : 3*(3*(m/9))+1=m := by omega
  have eq : 3*z+1=2^(k+1)*x := identity _ hmod
  have tw : 2^(k+1)*x=2*(2^k*x) := by ring
  have oddz : z%2=1 := by omega
  refine ⟨k+1,z,hj,hmax,oddz,⟨_,rfl⟩,by dsimp [z]; omega,?_⟩
  simpa only [collatz,oddz,one_ne_zero,if_false] using eq

def H1 : Prop := ∀ x n : ℕ, 3 ∣ x → x%4=1 → collatz^[n] x=1 →
  (∀ i<n, collatz^[i] x ≠ 1) → a391016 ≤ orbitProduct x n

def H2 : Prop := ∀ x n : ℕ, 3 ∣ x → x%4=3 → collatz^[n] x=1 →
  (∀ i<n, collatz^[i] x ≠ 1) → a391016 ≤ orbitProduct x n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391017.main := by
  intro left right x
  have leaves (z : ℕ) (h3 : 3 ∣ z) (oddz : z%2=1) :
      ∀ n, collatz^[n] z=1 → (∀ i<n, collatz^[i] z ≠ 1) → a391016 ≤ orbitProduct z n := by
    by_cases h4 : z%4=1
    · exact fun n => left z n h3 h4
    · exact fun n => right z n h3 (by omega)
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro n pos hit first
    by_cases one : x=1
    · subst x
      have zero : n=0 := by
        by_contra! h
        exact first 0 (by omega) rfl
      subst n
      norm_num [a391016,orbitProduct]
    by_cases h3 : 3 ∣ x
    · by_cases oddx : x%2=1
      · exact leaves x h3 oddx n hit first
      · cases n with
        | zero => exact (one hit).elim
        | succ n =>
          have evenx : x%2=0 := by omega
          have step : collatz x=x/2 := by simp [collatz,evenx]
          have wt : x%6 ≠ 4 := by omega
          rw [split_product,if_neg wt,one_mul,step]
          apply ih (x/2) (Nat.div_lt_self (by omega) (by decide)) n (by omega)
          · simpa only [Function.iterate_succ_apply,step] using hit
          · intro i hi
            simpa only [Function.iterate_succ_apply,step] using first (i+1) (by omega)
    · obtain ⟨j,z,_,_,oddz,hz,nonone,edge⟩ := leaf_preimage (by omega : 1<x) h3
      exact pass_doubles (by omega : 1<x) j (pass_one nonone edge (leaves z hz oddz)) n hit first

end OMA.R_oeis_a391017_R1
