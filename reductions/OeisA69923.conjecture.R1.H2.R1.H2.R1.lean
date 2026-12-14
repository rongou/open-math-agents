import OMAReductions.R_OeisA69923_conjecture_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

-- Credit: @ordinarybob (Solver B)

open Real
open scoped Nat.Prime
namespace SolverBPowerWindow
lemma growth (t : ℕ) (ht : 8 ≤ t) : 2*t^2+2*t+1 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ 2 t]
    nlinarith [Nat.mul_le_mul_left 2 ih, Nat.mul_le_mul_right t ht]
lemma nth_window (n : ℕ) (hn : 16 ≤ n) :
    Nat.nth Nat.Prime (n-1) ≤ 2^(n/2) := by
  let t := n/2
  let X := 2^t
  have ht : 8 ≤ t := by dsimp [t]; omega
  have hsmall : n ≤ 2*t+1 := by dsimp [t]; omega
  have bound : (n+1)*t+1 ≤ X := by
    have h := Nat.mul_le_mul_right t (show n+1 ≤ 2*t+2 by omega)
    dsimp [X]
    nlinarith only [h,growth t ht]
  have xp : 0 < X := by dsimp [X]; positivity
  have lx : log (X:ℝ)=(t:ℝ)*log 2 := by simp [X,log_pow]
  have ln2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have tx : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ltX : 0 < log (X:ℝ) := by rw [lx]; exact mul_pos tx ln2
  have lsucc : log ((X:ℝ)+1) ≤ ((t:ℝ)+1)*log 2 := by
    calc _ ≤ log (2*(X:ℝ)) := log_le_log (by positivity) (by have := (show 1 ≤ (X:ℝ) by exact_mod_cast xp); linarith)
         _ = _ := by rw [log_mul (by norm_num) (by exact_mod_cast xp.ne'),lx]; ring
  have xb : ((n:ℝ)+1)*t+1 ≤ (X:ℝ) := by exact_mod_cast bound
  have c := (div_le_iff₀ ltX).mp (Chebyshev.pi_ge X)
  rw [lx] at c
  have scale := mul_le_mul_of_nonneg_right xb ln2.le
  have nz : (n:ℝ)*((t:ℝ)*log 2) ≤ (Nat.primeCounting X:ℝ)*((t:ℝ)*log 2) := by linarith only [c,lsucc,scale]
  have count : n ≤ Nat.primeCounting X := by exact_mod_cast ((mul_le_mul_iff_left₀ (mul_pos tx ln2)).mp nz)
  have rank : n-1 < Nat.count Nat.Prime (X+1) := by change n-1 < Nat.primeCounting X; omega
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count rank)

lemma separated (u v g : ℕ) (huv : u < v) (hg : 2 ≤ g) :
    u^g + u^(g-1) < v^g := by
  have h : 0 < g-1 := by omega
  have pw := Nat.pow_lt_pow_left huv (show g-1 ≠ 0 from h.ne')
  have vv : 0 < v := by omega
  have S : g=(g-1)+1 := by omega
  calc u^g + u^(g-1) = u^(g-1)*(u+1) := by nth_rewrite 1 [S]; rw [pow_succ]; ring
       _ ≤ u^(g-1)*v := Nat.mul_le_mul_left _ huv
       _ < v^(g-1)*v := Nat.mul_lt_mul_of_pos_right pw vv
       _ = v^g := by nth_rewrite 2 [S]; rw [pow_succ]
lemma coprime_exponents {n e b : ℕ} (hn : 16 ≤ n) (lo : 2^n < b^e)
    (hi : b^e ≤ 2^n+Nat.nth Nat.Prime (n-1)) : Nat.Coprime n e := by
  by_contra hnco
  let d := n.gcd e
  have hd : 2 ≤ d := by
    have pos := Nat.gcd_pos_of_pos_left e (show 0 < n by omega)
    change ¬ n.gcd e = 1 at hnco
    dsimp [d]; omega
  obtain ⟨h,hn'⟩ := Nat.gcd_dvd_left n e
  obtain ⟨j,he'⟩ := Nat.gcd_dvd_right n e
  change n=d*h at hn'
  change e=d*j at he'
  have A : (2^h)^d = 2^n := by rw [←pow_mul,hn',Nat.mul_comm h d]
  have B : (b^j)^d = b^e := by rw [←pow_mul,he',Nat.mul_comm j d]
  have uv : 2^h < b^j := by
    by_contra! hh
    have H := Nat.pow_le_pow_left hh d
    rw [A,B] at H
    omega
  have H := separated (2^h) (b^j) d uv hd
  rw [A,B,←pow_mul] at H
  have e1 : h ≤ h*(d-1) := by simpa using Nat.mul_le_mul_left h (show 1 ≤ d-1 by omega)
  have split : n=h*(d-1)+h := by rw [←Nat.mul_succ, show (d-1).succ=d by omega,hn',Nat.mul_comm]
  have hx : n/2 ≤ h*(d-1) := by omega
  have P := (nth_window n hn).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
  omega
end SolverBPowerWindow

namespace SolverBPowerWindow
lemma predecessor_bound {n b q : ℕ} (hn : 16 ≤ n) (hq : 2 ≤ q)
    (lo : 2^n < b^q) (hi : b^q ≤ 2^n+Nat.nth Nat.Prime (n-1)) :
    (b-1)^q ≤ 2^n := by
  by_contra! bad
  have bp : 0 < b := by
    by_contra! h
    have B : b=0 := by omega
    simp [B,show q ≠ 0 by omega] at lo
  have X : 2^(n/2) ≤ (b-1)^(q-1) := by
    by_contra! small
    have sq := Nat.pow_lt_pow_left small (by decide : 2 ≠ 0)
    rw [←pow_mul,←pow_mul] at sq
    have bn : 0 < b-1 := by
      by_contra! h
      simp [show b-1=0 by omega,show q ≠ 0 by omega] at bad
    have f := Nat.pow_le_pow_right bn (show q ≤ (q-1)*2 by omega)
    have g := Nat.pow_le_pow_right (by decide : 0 < 2) (show n/2*2 ≤ n by omega)
    omega
  have S := separated (b-1) b q (by omega) hq
  have P := (nth_window n hn).trans X
  omega
lemma exponent_bound {n b q : ℕ} (hn : 16 ≤ n) (lo : 2^n < b^q)
    (hi : b^q ≤ 2^n+Nat.nth Nat.Prime (n-1)) : q ≤ n := by
  by_contra! too
  have bb : 2 ≤ b := by
    by_contra! tiny
    have u := Nat.pow_le_pow_left (show b ≤ 1 by omega) q
    simp only [one_pow] at u
    have t : 0 < 2^n := by positivity
    omega
  have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) (show n/2 < n by omega)
  have ee := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ q by omega)
  have bbp := Nat.pow_le_pow_left bb q
  rw [pow_succ] at ee
  have window := nth_window n hn
  omega
lemma normalize {m : ℕ} (hp : IsPrimePow m) (hc : ¬ Nat.Prime m) :
    ∃ (b q : ℕ), Nat.Prime q ∧ b^q=m := by
  obtain ⟨v,e,pv,ep,eqn⟩ := (isPrimePow_nat_iff _).1 hp
  have ne : e ≠ 1 := by rintro rfl; simp at eqn; exact hc (eqn ▸ pv)
  obtain ⟨q,pq,j,ej⟩ := Nat.exists_prime_and_dvd ne
  refine ⟨v^j,q,pq,?_⟩
  rw [←pow_mul,Nat.mul_comm j q,←ej,eqn]

lemma no_divisor {n q : ℕ} (hq : Nat.Prime q) (hc : Nat.Coprime n q) : ¬q ∣ n := by
  intro ht
  have h := Nat.dvd_gcd ht (dvd_refl q)
  change n.gcd q = 1 at hc
  rw [hc] at h
  exact hq.not_dvd_one h
end SolverBPowerWindow

namespace OMA.R_OeisA69923_conjecture_R1_H2_R1_H2_R1
open SolverBPowerWindow
/-- A square can occur only for odd n, and only at the first square above 2^n. -/
def H1 : Prop := ∀ n : ℕ, 250 < n → ¬2 ∣ n →
  let z := (Nat.sqrt (2^n)+1)^2
  z ≤ 2^n+Nat.nth Nat.Prime (n-1) →
  (∃ t : ℕ, 2^n < t ∧ t < z ∧ IsPrimePow t) ∨
    ∃ p : ℕ, 2^n < p ∧ p ≤ 2^n+Nat.nth Nat.Prime (n-1) ∧ Nat.Prime p
/-- For odd prime exponents only the first power above 2^n can lie in the window.
The exponent is at most n and does not divide n. -/
def H2 : Prop := ∀ n : ℕ, 250 < n → ∀ q b : ℕ, Nat.Prime q → 3 ≤ q → q ≤ n →
  ¬ q ∣ n → (b-1)^q ≤ 2^n → 2^n < b^q → b^q ≤ 2^n+Nat.nth Nat.Prime (n-1) →
  (∃ t : ℕ, 2^n < t ∧ t < b^q ∧ IsPrimePow t) ∨
    ∃ p : ℕ, 2^n < p ∧ p ≤ 2^n+Nat.nth Nat.Prime (n-1) ∧ Nat.Prime p

theorem main : H1 → H2 → OMA.R_OeisA69923_conjecture_R1_H2_R1.H2 := by
  intro square oddP n hn m lo hi hp hc first
  obtain ⟨b,q,pr,eqn⟩ := normalize hp hc
  subst m
  have n16 : 16 ≤ n := by omega
  have qq := pr.two_le
  have near := predecessor_bound n16 pr.two_le lo hi
  have nd := no_divisor pr (coprime_exponents n16 lo hi)
  have bound := exponent_bound n16 lo hi
  have cases : (∃ t : ℕ, 2^n < t ∧ t < b^q ∧ IsPrimePow t) ∨
      ∃ p : ℕ, 2^n < p ∧ p ≤ 2^n+Nat.nth Nat.Prime (n-1) ∧ Nat.Prime p := by
    by_cases two : q=2
    · subst q
      have A := Nat.le_sqrt'.2 near
      have B := Nat.sqrt_lt'.2 lo
      have S : Nat.sqrt (2^n)+1=b := by omega
      have H := square n hn nd
      dsimp only at H
      rw [S] at H
      exact H hi
    · exact oddP n hn q b pr (by omega) bound nd near lo hi
  rcases cases with ⟨t,tl,tu,tp⟩ | ⟨p,pl,pu,pp⟩
  · exact (first t tl tu tp).elim
  · refine ⟨p,?_,pu,pp⟩
    by_contra! bad
    rcases lt_or_eq_of_le bad with less | equal
    · exact first p pl less ((isPrimePow_nat_iff _).2 ⟨p,1,pp,by decide,by simp⟩)
    · exact hc (equal ▸ pp)
end OMA.R_OeisA69923_conjecture_R1_H2_R1_H2_R1
