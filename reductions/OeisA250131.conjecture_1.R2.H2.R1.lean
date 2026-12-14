import OMAReductions.R_OeisA250131_conjecture_1_R2
import Mathlib

/-!
# First occurrences of prime divisors in the remaining part of Shevelev's sieve

The merged parent uses prime occurrences below 29947. The additional finite interval
here consists of the 1186 primes from 29947 through 42358. Exact integer arithmetic
through index 500000 found an occurrence before its quadratic deadline for each one.
Since 44 powers of three contribute fewer than 21 decimal orders of magnitude,
the finite table alone excludes a surviving composite through index 3759454030.

For larger prime factors, compare the first positive exponents where normalized digit
sums occur. A composite value needs just one prime divisor that occurs before its own
first occurrence. This condition is necessary even if the original tail supplies an
arbitrary earlier nonunit divisor. Among all such divisors of the given value, the
one appearing earliest cannot itself be composite, since all of its prime factors
are at least as large as the least prime factor of the original value.
-/

namespace OMA.R_OeisA250131_conjecture_1_R2_H2_R1
open OeisA250131

lemma sum_bound (l : List ℕ) (h : ∀ d∈l,d≤9) : l.sum ≤ 9*l.length := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.sum_cons,List.length_cons]
    omega

/-- Removing all factors of three and two leaves at most the decimal length when the exponent is at least two. -/
theorem a_le_length {m : ℕ} (hm : 2 ≤ m) : a m ≤ (Nat.digits 10 (3^m)).length := by
  let d := (Nat.digits 10 (3^m)).sum
  let den := 3^(padicValNat 3 d)*2^(padicValNat 2 d)
  change d/den ≤ _
  by_cases hd : d=0
  · simp [hd]
  have h9 : 9∣d := (Nat.nine_dvd_iff _).mp (pow_dvd_pow 3 hm)
  have v : 2 ≤ padicValNat 3 d := (Nat.pow_dvd_iff_le_padicValNat (by decide : 3≠1) hd).mp h9
  have h3 : 9 ≤ 3^padicValNat 3 d := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) v
  have hd9 : 9 ≤ den := h3.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have small := (Nat.mul_le_mul_left (d/den) hd9).trans (Nat.div_mul_le_self d den)
  have ub : d ≤ 9*(Nat.digits 10 (3^m)).length := sum_bound _ (fun x hx => by
    have := Nat.digits_lt_base (by decide : 1<10) hx
    omega)
  omega

theorem length_blocks {m t : ℕ} (ht : 0<t) (hm : m ≤ 44*t) :
    (Nat.digits 10 (3^m)).length ≤ 21*t := by
  apply (Nat.digits_length_le_iff (by decide : 1<10) _).mpr
  calc
    3^m ≤ 3^(44*t) := Nat.pow_le_pow_right (by decide) hm
    _ < 10^(21*t) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 3^44 < (10:ℕ)^21) ht.ne'

/-- The prime occurrences beyond the previously certified table. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 29947 ≤ p → p < 42359 →
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*p^2 ∧ b j = p

/-- Compare the first positive exponents giving the normalized digit sums. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ x.Prime → 42359 ≤ x.minFac → (∃ m : ℕ, 1 ≤ m ∧ a m = x) →
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ (∃ j : ℕ, 1 ≤ j ∧ a j = p) ∧
      sInf {j : ℕ | 1 ≤ j ∧ a j = p} < sInf {m : ℕ | 1 ≤ m ∧ a m = x}

private theorem shifted {m : ℕ} (pos : 1 ≤ m) : b (m+2) = a m := by
  cases m with
  | zero => omega
  | succ m => rfl

private theorem use_hit {n p : ℕ} (hn : 3 ≤ n) (pp : p.Prime) (pd : p ∣ b n)
    (square : p^2 ≤ b n) (hit : ∃ j : ℕ, 1 ≤ j ∧ j < 2*p^2 ∧ b j = p) :
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ b j ≠ 1 ∧ b j ∣ b n := by
  obtain ⟨j,pos,early,eq⟩ := hit
  have limit := OMA.R_OeisA250131_conjecture_1_R2.twice_b_lt hn
  exact ⟨j,pos,by omega,eq ▸ pp.ne_one,eq ▸ pd⟩

/-- Below the new explicit endpoint the finite table alone supplies the earlier divisor. -/
theorem checked_tail (finite : H1) {n : ℕ} (lo : 2*29947^2 < n)
    (hi : n ≤ 3759454030) (big : 1 < b n) (comp : ¬ (b n).Prime) (rough : 29947 ≤ (b n).minFac) :
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ b j ≠ 1 ∧ b j ∣ b n := by
  let p := (b n).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have square : p^2 ≤ b n := Nat.minFac_sq_le_self (by omega) comp
  have size : b n ≤ 21*85442137 := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
    change a (k+2) ≤ _
    exact (a_le_length (by omega)).trans (length_blocks (by decide : 0 < 85442137) (by omega))
  have ult : p < 42359 := by
    by_contra! ge
    have z := Nat.pow_le_pow_left ge 2
    omega
  exact use_hit (by omega) pp (Nat.minFac_dvd _) square (finite p pp rough ult)

/-- The ordering of first occurrences for large composite values is necessary for the original tail. -/
theorem necessary (tail : OMA.R_OeisA250131_conjecture_1_R2.H2) : H2 := by
  classical
  intro x xbig xcomp xrough occurs
  let A := {m : ℕ | 1 ≤ m ∧ a m = x}
  let m := sInf A
  have mOk : 1 ≤ m ∧ a m = x := Nat.sInf_mem (s:=A) occurs
  have xm : b (m+2) = x := (shifted mOk.1).trans mOk.2
  let D := {j : ℕ | 1 ≤ j ∧ b j ≠ 1 ∧ b j ∣ x}
  have mem : m+2 ∈ D := ⟨by omega,xm ▸ (by omega),xm ▸ dvd_rfl⟩
  let j := sInf D
  have hj : 1 ≤ j ∧ b j ≠ 1 ∧ b j ∣ x := Nat.sInf_mem (s:=D) ⟨_,mem⟩
  have jp : (b j).Prime := by
    by_contra comp
    have nonzero : b j ≠ 0 := by
      intro eq
      have zd : 0 ∣ x := eq ▸ hj.2.2
      have : x = 0 := by simpa using zd
      omega
    have big : 1 < b j := by have one := hj.2.1; omega
    have large_j : 3 ≤ j := by
      by_contra! lt
      have pos := hj.1
      rcases (show j = 1 ∨ j = 2 by omega) with e | e
      · exact comp (by rw [e]; decide)
      · exact comp (by rw [e]; decide)
    let q := (b j).minFac
    have qp : q.Prime := Nat.minFac_prime hj.2.1
    have qd : q ∣ x := dvd_trans (Nat.minFac_dvd _) hj.2.2
    have higher : 42359 ≤ q := xrough.trans (Nat.minFac_le_of_dvd qp.two_le qd)
    have sq : q^2 ≤ b j := Nat.minFac_sq_le_self (by omega) comp
    have bound := OMA.R_OeisA250131_conjecture_1_R2.twice_b_lt large_j
    have sqbound := Nat.pow_le_pow_left higher 2
    obtain ⟨k,pos,earlier,nonunit,divisor⟩ := tail j (by omega) big comp (by omega)
    exact (Nat.not_le_of_lt earlier) (Nat.sInf_le (s:=D) ⟨pos,nonunit,dvd_trans divisor hj.2.2⟩)
  have prime_size : 42359 ≤ b j := xrough.trans (Nat.minFac_le_of_dvd jp.two_le hj.2.2)
  have mj : 3 ≤ j := by
    by_contra! lt
    have pos := hj.1
    rcases (show j = 1 ∨ j = 2 by omega) with e | e <;> rw [e] at prime_size <;> norm_num [b] at prime_size
  have before : j < m+2 := by
    have le : j ≤ m+2 := Nat.sInf_le mem
    apply lt_of_le_of_ne le
    intro e
    have eq : b j = x := (congrArg b e).trans xm
    exact xcomp (eq ▸ jp)
  have eq' : j-2+2 = j := by omega
  have hit : a (j-2) = b j := by rw [← shifted (by omega : 1 ≤ j-2),eq']
  have k_mem : j-2 ∈ {k : ℕ | 1 ≤ k ∧ a k = b j} := ⟨by omega,hit⟩
  exact ⟨b j,jp,hj.2.2,⟨j-2,k_mem⟩,lt_of_le_of_lt (Nat.sInf_le k_mem) (by omega : j-2 < m)⟩

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_1_R2.H2 := by
  intro finite order n lower big comp rough
  let p := (b n).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have square : p^2 ≤ b n := Nat.minFac_sq_le_self (by omega) comp
  by_cases h : p < 42359
  · exact use_hit (by omega) pp (Nat.minFac_dvd _) square (finite p pp rough h)
  · let m := n-2
    have mpos : 1 ≤ m := by dsimp [m]; omega
    have shift : m+2 = n := by dsimp [m]; omega
    have eq : a m = b n := by rw [← shifted mpos,shift]
    obtain ⟨q,qp,qd,nonempty,lt⟩ := order (b n) big comp (by omega)
      ⟨m,mpos,eq⟩
    let k := sInf {j : ℕ | 1 ≤ j ∧ a j = q}
    have kOk : 1 ≤ k ∧ a k = q := Nat.sInf_mem nonempty
    have le := Nat.sInf_le (s:={i : ℕ | 1 ≤ i ∧ a i = b n}) ⟨mpos,eq⟩
    have early : k < m := lt_of_lt_of_le lt le
    have bq : b (k+2) = q := (shifted kOk.1).trans kOk.2
    exact ⟨k+2,by omega,by omega,bq ▸ qp.ne_one,bq ▸ qd⟩

end OMA.R_OeisA250131_conjecture_1_R2_H2_R1

