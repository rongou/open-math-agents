import OMAReductions.R_oeis_a329475_R2
import Mathlib

-- Step oeis-a329475.R2.H4 of reduction oeis-a329475.R2.
-- The body below is the ACCEPTED root proof proofs/oeis-a329475.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a329475, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a329475).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-
Problem: OEIS A329475, registered Left to Solve statement.
Mathematical sources: Z.-W. Sun, arXiv:1911.05456 (Lemmas 2.3–2.4,
Conjecture 4.11 and telescoping certificates); V. J. W. Guo,
arXiv:1404.6978 (Franel identity and related congruences).
The finite Dixon, gamma and quartic Jacobi-sum argument and its Lean
formalization were developed in the A329475 research investigation,
using Mathlib and building on earlier prime-local arithmetic research
for A364118. Standard mathematical identities are proved in Lean below.
-/

open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N21.N23
def conv (A B:ℕ → ℚ) (n:ℕ):ℚ :=
  ∑ k ∈ Finset.range (n+1), A k*B (n-k)
theorem conv_weight (A B:ℕ → ℚ) (n:ℕ) :
    ((n:ℚ)+1)*conv A B (n+1) =
      (∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k)) +
      (∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k)):=by
  let f:ℕ → ℚ:=fun k => (k:ℚ)*A k*B (n+1-k)
  let g:ℕ → ℚ:=fun k => ((n:ℚ)+1-(k:ℚ))*A k*B (n+1-k)
  have hf:(∑ k ∈ Finset.range (n+2), f k) =
      ∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k):=by
    rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ']
    have h0:f 0 = 0:=by simp [f]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have he:n+1-(k+1)=n-k:=by omega
    simp [f, he, Nat.cast_succ]
  have hg:(∑ k ∈ Finset.range (n+2), g k) =
      ∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k):=by
    rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ]
    have h0:g (n+1) = 0:=by simp [g, Nat.cast_succ]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [g]
    ring
  rw [← hf, ← hg, ← Finset.sum_add_distrib]
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp [f,g]
  ring
theorem conv_binomial_step (A B:ℕ → ℚ) (a b:ℚ)
    (ha:∀ k:ℕ, ((k:ℚ)+1)*A (k+1)=(a-k)*A k)
    (hb:∀ k:ℕ, ((k:ℚ)+1)*B (k+1)=(b-k)*B k) (n:ℕ) :
    ((n:ℚ)+1)*conv A B (n+1)=(a+b-n)*conv A B n:=by
  rw [conv_weight]
  have hA:(∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k)) =
      ∑ k ∈ Finset.range (n+1), (a-k)*A k*B (n-k):=by
    apply Finset.sum_congr rfl
    intro k hk
    rw [ha]
  have hB:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k)) =
      ∑ k ∈ Finset.range (n+1), (b-((n-k:ℕ):ℚ))*A k*B (n-k):=by
    apply Finset.sum_congr rfl
    intro k hk
    have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
    have he:n+1-k=(n-k)+1:=by omega
    rw [← Nat.cast_sub hle, he]
    calc
      _ = A k * ((((n-k:ℕ):ℚ)+1)*B ((n-k)+1)):=by ring
      _ = _:=by rw [hb]; ring
  rw [hA, hB, ← Finset.sum_add_distrib]
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
  rw [Nat.cast_sub hle]
  ring
theorem conv_vandermonde (A B C:ℕ → ℚ) (a b:ℚ)
    (hA:A 0=1) (hB:B 0=1) (hC:C 0=1)
    (ha:∀ k:ℕ, ((k:ℚ)+1)*A (k+1)=(a-k)*A k)
    (hb:∀ k:ℕ, ((k:ℚ)+1)*B (k+1)=(b-k)*B k)
    (hc:∀ k:ℕ, ((k:ℚ)+1)*C (k+1)=(a+b-k)*C k) :
    ∀ n, conv A B n=C n:=by
  intro n
  induction n with
  | zero => simp [conv,hA,hB,hC]
  | succ n ih =>
    have h:=conv_binomial_step A B a b ha hb n
    rw [ih, ← hc n] at h
    have hn:(n:ℚ)+1 ≠ 0:=by positivity
    exact mul_left_cancel₀ hn h
end N57.N21.N23
namespace N57.N21.N24
open N57.N21.N23
theorem mixed_weight (A E:ℕ → ℚ) (n:ℕ)
    (he:∀ j:ℕ, ((j:ℚ)+1)*E (j+1) = -2*E j) :
    (∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*((n:ℚ)-k)*A (k+1)*E (n-k)) =
      -2 * ∑ k ∈ Finset.range (n+1), (k:ℚ)*A k*E (n-k):=by
  rw [Finset.sum_range_succ (f:=fun k => ((k:ℚ)+1)*((n:ℚ)-k)*A (k+1)*E (n-k))]
  simp only [sub_self, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ' (f:=fun k => (k:ℚ)*A k*E (n-k))]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hlt:k < n:=Finset.mem_range.mp hk
  have hle:k ≤ n:=by omega
  have hle' : k+1 ≤ n:=by omega
  have hh:=he (n-(k+1))
  have hidx:n-(k+1)+1 = n-k:=by omega
  rw [hidx, Nat.cast_sub hle', Nat.cast_succ] at hh
  push_cast
  have hx:(n:ℚ)-(k:ℚ) = (n:ℚ)-((k:ℚ)+1)+1:=by ring
  calc
    _ = ((k:ℚ)+1)*A (k+1)*(((n:ℚ)-((k:ℚ)+1)+1)*E (n-k)):=by rw [hx]; ring
    _ = _:=by rw [hh]; ring
theorem kummer_convolution (A E:ℕ → ℚ) (N:ℚ) (n:ℕ)
    (ha:∀ k ≤ n, ((k:ℚ)+1)*((k:ℚ)-2*N)*A (k+1) = 4*((k:ℚ)-N)*A k)
    (he:∀ j:ℕ, ((j:ℚ)+1)*E (j+1) = -2*E j) :
    ((n:ℚ)+1)*((n:ℚ)-2*N)*conv A E (n+1) =
      -2 * ∑ k ∈ Finset.range (n+1), ((n:ℚ)-k)*A k*E (n-k):=by
  have hA:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-2*N)*(((k:ℚ)+1)*A (k+1)*E (n-k))) =
      (∑ k ∈ Finset.range (n+1), 4*((k:ℚ)-N)*A k*E (n-k)) +
      (∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*((n:ℚ)-k)*A (k+1)*E (n-k)):=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
    linear_combination E (n-k) * ha k hle
  have hE:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-2*N)*(((n:ℚ)-(k:ℚ)+1)*A k*E (n+1-k))) =
      ∑ k ∈ Finset.range (n+1), (-2)*((n:ℚ)-2*N)*A k*E (n-k):=by
    apply Finset.sum_congr rfl
    intro k hk
    have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
    have hidx:n-k+1 = n+1-k:=by omega
    have hh:=he (n-k)
    rw [Nat.cast_sub hle, hidx] at hh
    linear_combination ((n:ℚ)-2*N)*A k*hh
  calc
    _ = ((n:ℚ)-2*N)*(((n:ℚ)+1)*conv A E (n+1)):=by ring
    _ = _:=by
      rw [conv_weight, mul_add, Finset.mul_sum, Finset.mul_sum, hA, hE,
        mixed_weight A E n he, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
theorem kummer_rhs (A E:ℕ → ℚ) (n:ℕ)
    (he:∀ j:ℕ, ((j:ℚ)+1)*E (j+1) = -2*E j) :
    (∑ k ∈ Finset.range (n+2), (((n+1:ℕ):ℚ)-(k:ℚ))*A k*E (n+1-k)) =
      -2*conv A E n:=by
  rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ]
  simp only [sub_self, zero_mul, add_zero]
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
  have h:=he (n-k)
  have hidx:n-k+1=n+1-k:=by omega
  rw [Nat.cast_sub hle,hidx] at h
  push_cast
  linear_combination A k*h
end N57.N21.N24
namespace N57.N21.N24
open N57.N21.N23
def fallK (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a-(j:ℚ))
theorem fallK_succ (a:ℚ) (n:ℕ):fallK a (n+1) = fallK a n*(a-n):=by
  simp [fallK,Finset.prod_range_succ]
theorem fallK_nat_nonzero (L n:ℕ) (hn:n ≤ L):fallK (L:ℚ) n ≠ 0:=by
  induction n with
  | zero => simp [fallK]
  | succ n ih =>
    rw [fallK_succ]
    apply mul_ne_zero (ih (by omega))
    have hlt:(n:ℚ) < (L:ℚ):=by exact_mod_cast (show n<L by omega)
    linarith
def kernelA (L n:ℕ):ℚ:=4^n*fallK ((L:ℚ)/2) n / ((n.factorial:ℚ)*fallK (L:ℚ) n)
def expMinusTwo (n:ℕ):ℚ:=(-2:ℚ)^n/(n.factorial:ℚ)
def kernelG (L n:ℕ):ℚ:=conv (kernelA L) expMinusTwo n
theorem kernelA_step (L n:ℕ) (hn:n < L) :
    ((n:ℚ)+1)*((n:ℚ)-L)*kernelA L (n+1) = 4*((n:ℚ)-(L:ℚ)/2)*kernelA L n:=by
  have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hF:=fallK_nat_nonzero L n (by omega)
  have hlt:(n:ℚ) < (L:ℚ):=by exact_mod_cast hn
  have hD:(L:ℚ)-(n:ℚ) ≠ 0:=by linarith
  have hN:(n:ℚ)+1 ≠ 0:=by positivity
  unfold kernelA
  rw [pow_succ,fallK_succ,Nat.factorial_succ,fallK_succ]
  push_cast
  field_simp [hf,hF,hD,hN] <;> ring
theorem expMinusTwo_step (n:ℕ):((n:ℚ)+1)*expMinusTwo (n+1) = -2*expMinusTwo n:=by
  have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1 ≠ 0:=by positivity
  unfold expMinusTwo
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  field_simp [hf,hn] <;> ring
theorem kernelG_zero (L:ℕ):kernelG L 0 = 1:=by
  norm_num [kernelG,conv,kernelA,fallK,expMinusTwo]
theorem kernelG_one (L:ℕ) (hL:0 < L):kernelG L 1 = 0:=by
  have hh:=kummer_convolution (kernelA L) expMinusTwo ((L:ℚ)/2) 0
    (fun k hk => by
      have h:=kernelA_step L k (by omega)
      convert h using 1 <;> ring) expMinusTwo_step
  norm_num at hh
  have hL' : (L:ℚ) ≠ 0:=by exact_mod_cast (show L ≠ 0 by omega)
  change conv (kernelA L) expMinusTwo 1 = 0
  exact hh.resolve_left (by omega)
theorem kernelG_step (L n:ℕ) (hn:n+1 < L) :
    ((n:ℚ)+2)*((n:ℚ)+1-L)*kernelG L (n+2) = 4*kernelG L n:=by
  have hh:=kummer_convolution (kernelA L) expMinusTwo ((L:ℚ)/2) (n+1)
    (fun k hk => by
      have h:=kernelA_step L k (by omega)
      convert h using 1 <;> ring) expMinusTwo_step
  rw [kummer_rhs (kernelA L) expMinusTwo n expMinusTwo_step] at hh
  push_cast at hh
  unfold kernelG
  linear_combination hh
theorem kernelG_odd (L s:ℕ) (hs:2*s+1 ≤ L):kernelG L (2*s+1) = 0:=by
  induction s with
  | zero => simpa using kernelG_one L (by omega)
  | succ s ih =>
    have h:=kernelG_step L (2*s+1) (by omega)
    rw [ih (by omega),mul_zero] at h
    have ha:((↑(2*s+1):ℚ)+2) ≠ 0:=by positivity
    have hb:((↑(2*s+1):ℚ)+1-(L:ℚ)) ≠ 0:=by
      have hlt:((↑(2*s+1:ℕ):ℚ)+1) < (L:ℚ):=by
        exact_mod_cast (show (2*s+1)+1 < L by omega)
      exact sub_ne_zero.mpr (ne_of_lt hlt)
    have hzero:=(mul_eq_zero.mp h).resolve_left (mul_ne_zero ha hb)
    simpa only [show 2*(s+1)+1=2*s+1+2 by omega] using hzero
end N57.N21.N24
namespace N57.N21.N25
open N57.N21.N24
def riseE (a:ℚ) (s:ℕ):ℚ := ∏ j ∈ Finset.range s, (a+j)
theorem riseE_succ (a:ℚ) (s:ℕ):riseE a (s+1) = riseE a s * (a+s):=by
  simp [riseE,Finset.prod_range_succ]
theorem riseE_boundary_nonzero (L s:ℕ) (hs:2*s ≤ L) :
    riseE (1/2-(L:ℚ)/2) s ≠ 0:=by
  unfold riseE
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hj' : 2*j+1 < L:=by have:=Finset.mem_range.mp hj; omega
  have hq:(2:ℚ)*(j:ℚ)+1 < (L:ℚ):=by exact_mod_cast hj'
  linarith
theorem kernelG_even (L s:ℕ) (hs:2*s ≤ L) :
    kernelG L (2*s) = 1/((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s):=by
  induction s with
  | zero => simp [riseE,kernelG_zero]
  | succ s ih =>
    have h:=kernelG_step L (2*s) (by omega)
    rw [ih (by omega)] at h
    have hf:(s.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero s
    have hr:=riseE_boundary_nonzero L s (by omega)
    have hlt:(2:ℚ)*(s:ℚ)+1 < (L:ℚ):=by exact_mod_cast (show 2*s+1<L by omega)
    have hz:1/2-(L:ℚ)/2+(s:ℚ) ≠ 0:=by linarith
    have hn:(s:ℚ)+1 ≠ 0:=by positivity
    rw [show 2*(s+1)=2*s+2 by omega, riseE_succ,Nat.factorial_succ]
    have hD:(s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s ≠ 0:=mul_ne_zero hf hr
    have hc:4*(1/((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s))*((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s) = 4:=by
      rw [mul_assoc, div_mul_cancel₀ _ hD, mul_one]
    have hh:=congrArg (fun z:ℚ => z*((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s)) h
    change _ = 4*(1/((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s))*((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s) at hh
    rw [hc] at hh
    push_cast at hh ⊢
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hn hf) (mul_ne_zero hr hz))).2
    linear_combination hh/4
end N57.N21.N25
namespace N57.N21.N23
def fall (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a-(j:ℚ))
def gb (a:ℚ) (n:ℕ):ℚ:=fall a n / (n.factorial:ℚ)
@[simp] theorem fall_zero (a:ℚ):fall a 0 = 1:=by simp [fall]
@[simp] theorem gb_zero (a:ℚ):gb a 0 = 1:=by simp [gb]
theorem fall_succ (a:ℚ) (n:ℕ):fall a (n+1) = fall a n*(a-n):=by
  simp [fall, Finset.prod_range_succ]
theorem fall_shift (a:ℚ) (n:ℕ):fall (a+1) (n+1) = (a+1)*fall a n:=by
  induction n with
  | zero => simp [fall_succ]
  | succ n ih =>
    rw [fall_succ (a+1) (n+1), ih, fall_succ a n]
    push_cast
    ring
theorem gb_pascal (a:ℚ) (n:ℕ):gb (a+1) (n+1) = gb a (n+1)+gb a n:=by
  have hn:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn1:(n:ℚ)+1 ≠ 0:=by positivity
  unfold gb
  rw [fall_shift, fall_succ a n, Nat.factorial_succ]
  push_cast
  field_simp [hn, hn1] <;> ring
theorem gb_nat (a n:ℕ):gb (a:ℚ) n = (a.choose n:ℚ):=by
  induction a generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      have hf:fall 0 (n+1) = 0:=by
        unfold fall
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega:0 < n+1)) (by norm_num)
      simp [gb, hf]
  | succ a ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ, gb_pascal, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring
end N57.N21.N23
namespace N57.N21.N24
open N57.N21.N23
theorem gb_step (a:ℚ) (n:ℕ) :
    ((n:ℚ)+1)*gb a (n+1) = (a-n)*gb a n:=by
  have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1 ≠ 0:=by positivity
  unfold gb
  rw [fall_succ, Nat.factorial_succ]
  push_cast
  field_simp [hf,hn] <;> ring
theorem gb_vandermonde (a b:ℚ) (n:ℕ) :
    (∑ k ∈ Finset.range (n+1), gb a k * gb b (n-k)) = gb (a+b) n:=by
  exact conv_vandermonde (gb a) (gb b) (gb (a+b)) a b
    (gb_zero _) (gb_zero _) (gb_zero _) (gb_step _) (gb_step _) (gb_step _) n
def rising (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a+j)
theorem rising_succ (a:ℚ) (n:ℕ):rising a (n+1) = rising a n*(a+n):=by
  simp [rising, Finset.prod_range_succ]
theorem rising_reverse (a:ℚ) (n:ℕ):rising a n = fall (a+n-1) n:=by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_succ, ih]
    have h:a+((n+1:ℕ):ℚ)-1 = (a+(n:ℚ)-1)+1:=by push_cast; ring
    rw [h, fall_shift]
    ring
theorem gb_rising (a:ℚ) (n:ℕ):gb (a+n-1) n = rising a n/(n.factorial:ℚ):=by
  unfold gb
  rw [rising_reverse]
theorem chu_scaled (a:ℚ) (s:ℕ) :
    (∑ k ∈ Finset.range (s+1), (s.choose k:ℚ)*
      (rising (a+k) (s-k)/((s-k).factorial:ℚ))) =
      rising (a+s) s/(s.factorial:ℚ):=by
  calc
    _ = ∑ k ∈ Finset.range (s+1), gb (s:ℚ) k * gb (a+s-1) (s-k):=by
      apply Finset.sum_congr rfl
      intro k hk
      have hle:k ≤ s:=by have:=Finset.mem_range.mp hk; omega
      have h:a+(k:ℚ)+((s-k:ℕ):ℚ)-1 = a+s-1:=by rw [Nat.cast_sub hle]; ring
      rw [gb_nat, ← h, gb_rising]
    _ = gb ((s:ℚ)+(a+s-1)) s:=gb_vandermonde _ _ _
    _ = _:=by
      rw [show (s:ℚ)+(a+s-1) = (a+s)+(s:ℚ)-1 by ring, gb_rising]
end N57.N21.N24
namespace N57.N21.N25
open N57.N21.N23 N57.N21.N24
theorem rising_add (a:ℚ) (s t:ℕ):rising a (s+t) = rising a s * rising (a+s) t:=by
  induction t with
  | zero => simp [rising]
  | succ t ih =>
    rw [show s+(t+1)=(s+t)+1 by omega,rising_succ,ih,rising_succ]
    push_cast
    ring
theorem chu_reciprocal (a:ℚ) (s:ℕ) (ha:∀ k ≤ s, rising a k ≠ 0) :
    (∑ k ∈ Finset.range (s+1), 1/((k.factorial:ℚ)*rising a k*((s-k).factorial:ℚ)^2)) =
      rising (a+s) s / ((s.factorial:ℚ)^2*rising a s):=by
  have hf:(s.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero s
  have hD:(s.factorial:ℚ)*rising a s ≠ 0:=mul_ne_zero hf (ha s le_rfl)
  apply (mul_left_cancel₀ hD)
  calc
    _ = ∑ k ∈ Finset.range (s+1), (s.choose k:ℚ)* (rising (a+k) (s-k)/((s-k).factorial:ℚ)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hle:k ≤ s:=by have:=Finset.mem_range.mp hk; omega
      have hkf:(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
      have hsf:((s-k).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (s-k)
      have hfact:(s.choose k:ℚ)*(k.factorial:ℚ)*((s-k).factorial:ℚ) = (s.factorial:ℚ):=by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hr:rising a s = rising a k * rising (a+k) (s-k):=by
        simpa [Nat.add_sub_of_le hle] using rising_add a k (s-k)
      rw [hr,← hfact]
      field_simp [hkf,hsf,ha k hle] <;> ring
    _ = rising (a+s) s/(s.factorial:ℚ):=chu_scaled a s
    _ = _:=by field_simp [hf,ha s le_rfl] <;> ring
def coeffD (L s:ℕ):ℚ :=
  fall ((L:ℚ)/2) (2*s)/(s.factorial:ℚ)^2 *
    (rising (1/2-(L:ℚ)/2+s) s / rising (1/2-(L:ℚ)/2) s)
theorem coeffD_cutoff (L s:ℕ) (hs:2*s ≤ L) (hh:L < 4*s):coeffD L s = 0:=by
  by_cases he:L%2=0
  · have hL:(L:ℚ)/2 = ((L/2:ℕ):ℚ):=by
      have h:L=2*(L/2):=by omega
      have hq:(L:ℚ)=2*((L/2:ℕ):ℚ):=by exact_mod_cast h
      linarith
    have hz:fall ((L:ℚ)/2) (2*s) = 0:=by
      unfold fall
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (show L/2 < 2*s by omega)) (by rw [hL,sub_self])
    simp [coeffD,hz]
  · have hL:(L:ℚ)/2 = ((L/2:ℕ):ℚ)+1/2:=by
      have h:L=2*(L/2)+1:=by omega
      have hq:(L:ℚ)=2*((L/2:ℕ):ℚ)+1:=by exact_mod_cast h
      linarith
    have hz:rising (1/2-(L:ℚ)/2+s) s = 0:=by
      unfold rising
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (show L/2-s < s by omega))
      rw [hL,Nat.cast_sub (show s≤L/2 by omega)]
      ring
    unfold coeffD
    rw [hz, zero_div, mul_zero]
end N57.N21.N25
namespace N57.N21.N26
open N57.N21.N23 N57.N21.N24 N57.N21.N25
def evenArray (B:ℕ → ℚ) (n:ℕ):ℚ :=
  if n % 2 = 0 then B (n/2) else 0
theorem evenArray_even (B:ℕ → ℚ) (s:ℕ):evenArray B (2*s) = B s:=by
  unfold evenArray
  rw [if_pos (by omega:(2*s)%2=0), show 2*s/2=s by omega]
theorem evenArray_odd (B:ℕ → ℚ) (s:ℕ):evenArray B (2*s+1) = 0:=by
  unfold evenArray
  rw [if_neg (by omega:¬(2*s+1)%2=0)]
theorem sum_even_terms (f:ℕ → ℚ) (s:ℕ) (h:∀ j < s, f (2*j+1)=0) :
    (∑ j ∈ Finset.range (2*s+1), f j) = ∑ j ∈ Finset.range (s+1), f (2*j):=by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1)+1=(2*s+1)+2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun j hj => h j (by omega)), h s (by omega), add_zero, Finset.sum_range_succ]
    simp only [Nat.mul_succ, Nat.add_assoc]
    change _ = ∑ x ∈ Finset.range ((s+1)+1), f (2*x)
    simp only [Finset.sum_range_succ, Nat.mul_succ]
theorem conv_even_support (A B:ℕ → ℚ) (s:ℕ) (hA:∀ j < s, A (2*j+1)=0) :
    conv A (evenArray B) (2*s) = ∑ j ∈ Finset.range (s+1), A (2*j)*B (s-j):=by
  unfold conv
  rw [sum_even_terms (fun j => A j * evenArray B (2*s-j)) s (fun j hj => by rw [hA j hj,zero_mul])]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ s:=by have:=Finset.mem_range.mp hj; omega
  rw [show 2*s-2*j=2*(s-j) by omega,evenArray_even]
theorem conv_odd_support (A B:ℕ → ℚ) (s:ℕ) (hA:∀ j ≤ s, A (2*j+1)=0) :
    conv A (evenArray B) (2*s+1) = 0:=by
  unfold conv
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j ≤ 2*s+1:=by have:=Finset.mem_range.mp hj; omega
  by_cases he:j%2=0
  · have h:2*s+1-j=2*((2*s+1-j)/2)+1:=by omega
    rw [h,evenArray_odd,mul_zero]
  · have h:j=2*(j/2)+1:=by omega
    have hz:A j=0:=by rw [h]; exact hA (j/2) (by omega)
    rw [hz,zero_mul]
def bessel (n:ℕ):ℚ:=evenArray (fun s => 1/(s.factorial:ℚ)^2) n
def transformedCoeff (L j:ℕ):ℚ :=
  fall ((L:ℚ)/2) j * conv (kernelG L) bessel j
theorem transformedCoeff_odd (L s:ℕ) (hs:2*s+1≤L):transformedCoeff L (2*s+1)=0:=by
  unfold transformedCoeff bessel
  rw [conv_odd_support _ _ s (fun j hj => kernelG_odd L j (by omega)),mul_zero]
theorem transformedCoeff_even (L s:ℕ) (hs:2*s≤L):transformedCoeff L (2*s)=coeffD L s:=by
  unfold transformedCoeff bessel
  rw [conv_even_support _ _ s (fun j hj => kernelG_odd L j (by omega))]
  have hsum:(∑ j ∈ Finset.range (s+1), kernelG L (2*j)*(1/((s-j).factorial:ℚ)^2)) =
      ∑ j ∈ Finset.range (s+1), 1/((j.factorial:ℚ)*rising (1/2-(L:ℚ)/2) j*((s-j).factorial:ℚ)^2):=by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ s:=by
      have hjlt:=Finset.mem_range.mp hj
      omega
    rw [kernelG_even L j (by omega)]
    change 1/((j.factorial:ℚ)*rising (1/2-(L:ℚ)/2) j)*(1/((s-j).factorial:ℚ)^2) = _
    rw [div_mul_div_comm,one_mul]
  rw [hsum,chu_reciprocal (1/2-(L:ℚ)/2) s (fun k hk => by
    exact riseE_boundary_nonzero L k (by omega))]
  unfold coeffD
  rw [div_mul_div_comm] <;> ring
theorem transformedCoeff_cutoff (L j:ℕ) (hj:j≤L) (hh:L<2*j):transformedCoeff L j=0:=by
  by_cases he:j%2=0
  · have h:j=2*(j/2):=by omega
    rw [h,transformedCoeff_even L (j/2) (by omega)]
    exact coeffD_cutoff L (j/2) (by omega) (by omega)
  · have h:j=2*(j/2)+1:=by omega
    rw [h]
    exact transformedCoeff_odd L (j/2) (by omega)
end N57.N21.N26
namespace N57.N21.N26
open N57.N21.N23
theorem triangle_swap (f:ℕ → ℕ → ℚ) (n:ℕ) :
    (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1), f i j) =
      ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-j+1), f i j:=by
  have hrow (i:ℕ) (hi:i≤n) :
      (∑ j ∈ Finset.range (n-i+1), f i j) =
        ∑ j ∈ Finset.range (n+1), if i+j≤n then f i j else 0:=by
    calc
      _ = ∑ j ∈ Finset.range (n-i+1), if i+j≤n then f i j else 0:=by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (by have:=Finset.mem_range.mp hj; omega)]
      _ = _:=by
        apply Finset.sum_subset
        · intro j hj
          apply Finset.mem_range.mpr
          have:=Finset.mem_range.mp hj
          omega
        · intro j hj hnot
          have hnot' : ¬j<n-i+1:=fun h => hnot (Finset.mem_range.mpr h)
          rw [if_neg (by omega)]
  calc
    _ = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), if i+j≤n then f i j else 0:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrow i (by have:=Finset.mem_range.mp hi; omega)
    _ = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1), if i+j≤n then f i j else 0:=by
      rw [Finset.sum_comm]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = ∑ i ∈ Finset.range (n-j+1), if i+j≤n then f i j else 0:=by
          symm
          apply Finset.sum_subset
          · intro i hi
            apply Finset.mem_range.mpr
            have:=Finset.mem_range.mp hi
            omega
          · intro i hi hnot
            have hnot' : ¬i<n-j+1:=fun h => hnot (Finset.mem_range.mpr h)
            rw [if_neg (by omega)]
        _ = _:=by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_pos (by have:=Finset.mem_range.mp hi; have:=Finset.mem_range.mp hj; omega)]
theorem conv_comm (A B:ℕ → ℚ) (n:ℕ):conv A B n=conv B A n:=by
  unfold conv
  have hr:(∑ k ∈ Finset.range (n+1), B (n-k)*A (n-(n-k))) =
      ∑ k ∈ Finset.range (n+1), B k*A (n-k):=by
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun k:ℕ => B k*A (n-k)) (n+1))
  rw [← hr]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤n:=by have:=Finset.mem_range.mp hk; omega
  rw [show n-(n-k)=k by omega,mul_comm]
theorem conv_assoc (A B C:ℕ → ℚ) (n:ℕ) :
    conv A (fun j => conv B C j) n = conv (fun j => conv A B j) C n:=by
  have hswap (X Y Z:ℕ → ℚ) :
      conv X (fun j => conv Y Z j) n = conv Y (fun j => conv X Z j) n:=by
    unfold conv
    simp only [Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1), X i*Y j*Z (n-i-j):=by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-j+1), X i*Y j*Z (n-i-j):=triangle_swap _ n
      _ = _:=by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        rw [show n-i-j=n-j-i by omega]
        ring
  calc
    _ = conv A (fun j => conv C B j) n:=by congr 1; funext j; exact conv_comm B C j
    _ = conv C (fun j => conv A B j) n:=hswap A C B
    _ = _:=conv_comm _ _ _
def expArray (a:ℚ) (n:ℕ):ℚ:=a^n/(n.factorial:ℚ)
theorem expArray_step (a:ℚ) (n:ℕ):((n:ℚ)+1)*expArray a (n+1)=a*expArray a n:=by
  unfold expArray
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  have hf:(n.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1≠0:=by positivity
  field_simp [hf,hn] <;> ring
theorem exp_conv (a b:ℚ) (n:ℕ):conv (expArray a) (expArray b) n=expArray (a+b) n:=by
  induction n with
  | zero => simp [conv,expArray]
  | succ n ih =>
    have h:=conv_weight (expArray a) (expArray b) n
    have hA:(∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*expArray a (k+1)*expArray b (n-k)) = a*conv (expArray a) (expArray b) n:=by
      unfold conv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [expArray_step]
      ring
    have hB:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*expArray a k*expArray b (n+1-k)) = b*conv (expArray a) (expArray b) n:=by
      unfold conv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k≤n:=by have:=Finset.mem_range.mp hk; omega
      have he:=expArray_step b (n-k)
      rw [Nat.cast_sub hk',show n-k+1=n+1-k by omega] at he
      linear_combination expArray a k*he
    rw [hA,hB,ih] at h
    have hh:=expArray_step (a+b) n
    have hn:(n:ℚ)+1≠0:=by positivity
    apply mul_left_cancel₀ hn
    linear_combination h-hh
theorem conv_exp_zero (A:ℕ → ℚ) (n:ℕ):conv A (expArray 0) n=A n:=by
  unfold conv
  rw [Finset.sum_range_succ]
  have hz:(∑ k ∈ Finset.range n, A k*expArray 0 (n-k))=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    have hn:n-k≠0:=by have:=Finset.mem_range.mp hk; omega
    simp [expArray,zero_pow hn]
  rw [hz]
  simp [expArray]
theorem conv_exp_cancel (A:ℕ → ℚ) (a:ℚ) (n:ℕ) :
    conv (fun j => conv A (expArray a) j) (expArray (-a)) n=A n:=by
  rw [← conv_assoc]
  have he:(fun j => conv (expArray a) (expArray (-a)) j)=expArray 0:=by
    funext j
    rw [exp_conv,add_neg_cancel]
  rw [he,conv_exp_zero]
end N57.N21.N26
namespace N57.N21.N26
open N57.N21.N23 N57.N21.N24
def centralA (n:ℕ):ℚ:=((2*n).factorial:ℚ)/(n.factorial:ℚ)^3
theorem centralA_step (n:ℕ):((n:ℚ)+1)^2*centralA (n+1)=4*((n:ℚ)+1/2)*centralA n:=by
  unfold centralA
  rw [show 2*(n+1)=(2*n+1)+1 by omega,Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),Nat.factorial_succ n]
  push_cast
  have hf:(n.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1≠0:=by positivity
  field_simp [hf,hn] <;> ring
def centralG (n:ℕ):ℚ:=conv centralA expMinusTwo n
theorem centralG_zero:centralG 0=1:=by norm_num [centralG,conv,centralA,expMinusTwo]
theorem centralG_one:centralG 1=0:=by norm_num [centralG,conv,centralA,expMinusTwo,Finset.sum_range_succ]
theorem centralG_step (n:ℕ):((n:ℚ)+2)^2*centralG (n+2)=4*centralG n:=by
  have hh:=kummer_convolution centralA expMinusTwo (-1/2) (n+1)
    (fun k hk => by have h:=centralA_step k; linear_combination h) expMinusTwo_step
  rw [kummer_rhs centralA expMinusTwo n expMinusTwo_step] at hh
  push_cast at hh
  unfold centralG
  linear_combination hh
theorem centralG_odd (s:ℕ):centralG (2*s+1)=0:=by
  induction s with
  | zero => simpa using centralG_one
  | succ s ih =>
    have h:=centralG_step (2*s+1)
    rw [ih,mul_zero] at h
    have hn:((↑(2*s+1:ℕ):ℚ)+2)^2≠0:=by positivity
    have hz:=(mul_eq_zero.mp h).resolve_left hn
    simpa only [show 2*(s+1)+1=2*s+1+2 by omega] using hz
theorem centralG_even (s:ℕ):centralG (2*s)=1/(s.factorial:ℚ)^2:=by
  induction s with
  | zero => simpa using centralG_zero
  | succ s ih =>
    have h:=centralG_step (2*s)
    rw [ih] at h
    have hf:(s.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero s
    have hn:(s:ℚ)+1≠0:=by positivity
    rw [show 2*(s+1)=2*s+2 by omega,Nat.factorial_succ]
    push_cast at h ⊢
    apply (eq_div_iff (pow_ne_zero 2 (mul_ne_zero hn hf))).2
    field_simp [hf] at h
    linear_combination h/4
theorem centralG_explicit (n:ℕ):centralG n=if n%2=0 then 1/((n/2).factorial:ℚ)^2 else 0:=by
  by_cases he:n%2=0
  · rw [if_pos he]
    have h:n=2*(n/2):=by omega
    exact (congrArg centralG h).trans (centralG_even (n/2))
  · rw [if_neg he]
    have h:n=2*(n/2)+1:=by omega
    rw [h]
    exact centralG_odd (n/2)
end N57.N21.N26
namespace N57.N21.N26
open N57.N21.N23 N57.N21.N24 N57.N21.N25
def signArray (A:ℕ → ℚ) (n:ℕ):ℚ:=(-1:ℚ)^n*A n
theorem conv_sign (A B:ℕ → ℚ) (n:ℕ) :
    conv (signArray A) (signArray B) n=signArray (fun j => conv A B j) n:=by
  unfold conv signArray
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤n:=by have:=Finset.mem_range.mp hk; omega
  have hp:(-1:ℚ)^k*(-1:ℚ)^(n-k)=(-1:ℚ)^n:=by
    rw [← pow_add,Nat.add_sub_of_le hk']
  linear_combination A k*B (n-k)*hp
theorem sign_expMinusTwo:signArray expMinusTwo=expArray 2:=by
  funext n
  unfold signArray expMinusTwo expArray
  rw [← mul_div_assoc,← mul_pow]
  norm_num
theorem centralG_eq_bessel:centralG=bessel:=by
  funext n
  exact centralG_explicit n
theorem sign_bessel:signArray bessel=bessel:=by
  funext n
  by_cases he:n%2=0
  · have h:n=2*(n/2):=by omega
    have hp:(-1:ℚ)^n=1:=by
      calc
        _ = (-1:ℚ)^(2*(n/2)):=congrArg (fun m:ℕ => (-1:ℚ)^m) h
        _ = _:=by rw [pow_mul]; norm_num
    unfold signArray
    rw [hp,one_mul]
  · unfold signArray bessel evenArray
    rw [if_neg he,mul_zero]
theorem signed_central_convolution (n:ℕ) :
    signArray centralA n=conv expMinusTwo bessel n:=by
  have h:(fun j => conv (signArray centralA) (expArray 2) j)=bessel:=by
    funext j
    rw [← sign_expMinusTwo,conv_sign]
    change signArray centralG j=bessel j
    rw [centralG_eq_bessel,sign_bessel]
  have hh:=conv_exp_cancel (signArray centralA) 2 n
  rw [h] at hh
  have he:expArray (-(2:ℚ))=expMinusTwo:=rfl
  rw [he,conv_comm] at hh
  exact hh.symm
def directCoeff (L j:ℕ):ℚ :=
  fall ((L:ℚ)/2) j * conv (kernelA L) (signArray centralA) j
theorem directCoeff_eq_transformed (L j:ℕ):directCoeff L j=transformedCoeff L j:=by
  unfold directCoeff transformedCoeff kernelG
  have hh:signArray centralA=(fun n => conv expMinusTwo bessel n):=by
    funext n
    exact signed_central_convolution n
  rw [hh,conv_assoc]
theorem directCoeff_even (L s:ℕ) (hs:2*s≤L):directCoeff L (2*s)=coeffD L s:=by
  rw [directCoeff_eq_transformed]
  exact transformedCoeff_even L s hs
theorem directCoeff_odd (L s:ℕ) (hs:2*s+1≤L):directCoeff L (2*s+1)=0:=by
  rw [directCoeff_eq_transformed]
  exact transformedCoeff_odd L s hs
theorem directCoeff_cutoff (L j:ℕ) (hj:j≤L) (hh:L<2*j):directCoeff L j=0:=by
  rw [directCoeff_eq_transformed]
  exact transformedCoeff_cutoff L j hj hh
end N57.N21.N26
open Polynomial
namespace N57.N21.N27
noncomputable section
def lin {R:Type*} [CommRing R] (a:R):Polynomial R:=C a * X + 1
theorem lin_expand {R:Type*} [CommRing R] (a:R) (m:ℕ) :
    lin a ^ m = ∑ j ∈ Finset.range (m+1), C ((m.choose j:R)*a^j)*X^j:=by
  unfold lin
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [one_pow, mul_one, mul_pow, map_mul, map_pow, C_eq_natCast]
  ring
theorem lin_coeff {R:Type*} [CommRing R] (a:R) (m n:ℕ) :
    (lin a ^ m).coeff n = (m.choose n:R)*a^n:=by
  rw [lin_expand, Polynomial.finsetSum_coeff]
  by_cases h:n ≤ m
  · rw [Finset.sum_eq_single n]
    · simp only [Polynomial.coeff_C_mul_X_pow, if_pos rfl] <;> simp
    · intro j hj hne
      simp only [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · have hz:m.choose n = 0:=Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hne:j ≠ n:=by omega
    simp only [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
theorem quadratic_poly (m:ℕ) :
    lin ((X:Polynomial ℚ)^2)^m * lin (1:Polynomial ℚ)^m =
      ((lin (X:Polynomial ℚ))^2 + C (((X:Polynomial ℚ)-1)^2)*X)^m:=by
  rw [← mul_pow]
  congr 1
  unfold lin
  simp only [C_pow, C_1, one_mul, map_pow, map_sub, map_one]
  ring
theorem outer_shift {R:Type*} [CommRing R] (a b:R) (m n j:ℕ) :
    (((C a*X)^j * (lin b ^ 2)^(m-j)) * (m.choose j:Polynomial R)).coeff n =
      if j ≤ n then (m.choose j:R)*a^j*((2*(m-j)).choose (n-j):R)*b^(n-j) else 0:=by
  have h:((C a*X)^j * (lin b ^ 2)^(m-j)) * (m.choose j:Polynomial R) =
      C ((m.choose j:R)*a^j)*(lin b^(2*(m-j))*X^j):=by
    rw [← pow_mul (lin b) 2 (m-j), mul_pow]
    simp only [map_mul, map_pow, C_eq_natCast]
    ring
  rw [h, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  by_cases hj:j ≤ n
  · rw [if_pos hj, if_pos hj, lin_coeff]
    ring
  · rw [if_neg hj, if_neg hj, mul_zero]
theorem left_diagonal (m n:ℕ) :
    ((lin ((X:Polynomial ℚ)^2)^m * lin (1:Polynomial ℚ)^m).coeff n).coeff n =
      if n%2=0 then ((m.choose (n/2):ℚ)^2) else 0:=by
  rw [Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => (lin ((X:Polynomial ℚ)^2)^m).coeff ij.1 *
      (lin (1:Polynomial ℚ)^m).coeff ij.2) n]
  simp_rw [lin_coeff, one_pow, mul_one]
  rw [Polynomial.finsetSum_coeff]
  have hterm (i:ℕ) :
      (((m.choose i:Polynomial ℚ) * (X^2)^i) * (m.choose (n-i):Polynomial ℚ)).coeff n =
        if 2*i=n then (m.choose i:ℚ)*(m.choose (n-i):ℚ) else 0:=by
    rw [← pow_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases he:2*i=n
    · simp [he]
    · simp [he, Ne.symm he]
  simp_rw [hterm]
  by_cases he:n%2=0
  · rw [if_pos he, Finset.sum_eq_single (n/2)]
    · have h2:2*(n/2)=n:=by omega
      rw [if_pos h2, show n-n/2=n/2 by omega]
      ring
    · intro j hj hne
      rw [if_neg (by omega)]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (by omega)]
theorem right_diagonal (m n:ℕ) (hm:n ≤ m) :
    ((((lin (X:Polynomial ℚ))^2 + C (((X:Polynomial ℚ)-1)^2)*X)^m).coeff n).coeff n =
      ∑ j ∈ Finset.range (n+1), (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ):=by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp_rw [outer_shift]
  rw [Polynomial.finsetSum_coeff]
  have hterm (j:ℕ) (hj:j ≤ n) :
      (((m.choose j:Polynomial ℚ)*((X-1)^2)^j*((2*(m-j)).choose (n-j):Polynomial ℚ)*X^(n-j)).coeff n) =
      (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ):=by
    have hidx:n-j+j=n:=by omega
    have hidx' : j+(n-j)=n:=by omega
    rw [← pow_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega:n-j ≤ n)]
    rw [show n-(n-j)=j by omega, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
    have hminus:(X:Polynomial ℚ)-1 = X+C (-1:ℚ):=by simp [sub_eq_add_neg]
    rw [hminus, Polynomial.coeff_X_add_C_pow, show 2*j-j=j by omega,
      show 2*(m-j)=2*m-2*j by omega]
    ring
  calc
    _ = ∑ j ∈ Finset.range (n+1),
        ((if j ≤ n then (m.choose j:Polynomial ℚ)*((X-1)^2)^j*((2*(m-j)).choose (n-j):Polynomial ℚ)*X^(n-j) else 0).coeff n):=by
          symm
          apply Finset.sum_subset
          · intro j hj
            exact Finset.mem_range.mpr (by have:=Finset.mem_range.mp hj; omega)
          · intro j hj hnot
            have h:¬j ≤ n:=by intro h; exact hnot (Finset.mem_range.mpr (by omega))
            simp [h]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n:=by have:=Finset.mem_range.mp hj; omega
      rw [if_pos hj']
      exact hterm j hj'
theorem natural_quadratic (m n:ℕ) (hm:n ≤ m) :
    (∑ j ∈ Finset.range (n+1), (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ)) =
      if n%2=0 then ((m.choose (n/2):ℚ)^2) else 0:=by
  rw [← right_diagonal m n hm, ← quadratic_poly, left_diagonal]
end
end N57.N21.N27
namespace N57.N21.N27
open Polynomial N57.N21.N23
noncomputable section
def gbP (a:Polynomial ℚ) (n:ℕ):Polynomial ℚ :=
  C (1/(n.factorial:ℚ)) * ∏ j ∈ Finset.range n, (a-C (j:ℚ))
theorem eval_gbP (x:ℚ) (a:Polynomial ℚ) (n:ℕ) :
    (gbP a n).eval x = gb (a.eval x) n:=by
  unfold gbP gb fall
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub]
  ring
def quadP (n:ℕ):Polynomial ℚ :=
  ∑ j ∈ Finset.range (n+1), gbP X j * C ((-1:ℚ)^j*((2*j).choose j:ℚ)) *
    gbP (2*X-C (2*(j:ℚ))) (n-j)
def diagP (n:ℕ):Polynomial ℚ:=if n%2=0 then gbP X (n/2)^2 else 0
def quad (a:ℚ) (n:ℕ):ℚ :=
  ∑ j ∈ Finset.range (n+1), gb a j*(-1:ℚ)^j*((2*j).choose j:ℚ)*gb (2*a-2*j) (n-j)
def diag (a:ℚ) (n:ℕ):ℚ:=if n%2=0 then gb a (n/2)^2 else 0
theorem eval_quadP (x:ℚ) (n:ℕ):(quadP n).eval x = quad x n:=by
  unfold quadP quad
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, eval_gbP, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_natCast]
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem eval_diagP (x:ℚ) (n:ℕ):(diagP n).eval x = diag x n:=by
  unfold diagP diag
  split <;> simp_all [eval_gbP]
theorem quad_nat (m n:ℕ) (hm:n ≤ m) :
    quad (m:ℚ) n = ∑ j ∈ Finset.range (n+1),
      (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ):=by
  unfold quad
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m:=by have:=Finset.mem_range.mp hj; omega
  have hcast:2*(m:ℚ)-2*(j:ℚ) = ((2*m-2*j:ℕ):ℚ):=by
    rw [Nat.cast_sub (show 2*j ≤ 2*m by omega)]
    push_cast
    ring
  rw [gb_nat, hcast, gb_nat]
theorem quad_rational_of_nat (n:ℕ)
    (h:∀ m:ℕ, n ≤ m →
      (∑ j ∈ Finset.range (n+1), (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ)) =
        if n%2=0 then ((m.choose (n/2):ℚ)^2) else 0) (x:ℚ):quad x n = diag x n:=by
  have hp:quadP n = diagP n:=by
    apply Polynomial.eq_of_infinite_eval_eq
    let f:ℕ → ℚ:=fun m => ((n+m:ℕ):ℚ)
    have hf:Function.Injective f:=by
      intro a b hab
      dsimp [f] at hab
      have he:n+a=n+b:=by exact_mod_cast hab
      omega
    apply (Set.infinite_range_of_injective hf).mono
    intro y hy
    obtain ⟨m,rfl⟩:=hy
    change (quadP n).eval (f m) = (diagP n).eval (f m)
    rw [eval_quadP, eval_diagP]
    dsimp [f]
    rw [quad_nat (n+m) n (by omega), h (n+m) (by omega)]
    unfold diag
    rw [gb_nat]
  rw [← eval_quadP, ← eval_diagP, hp]
end
end N57.N21.N27
namespace N57.N21.N27
theorem triangle_diag (f:ℕ → ℕ → ℚ) (n:ℕ) :
    (∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-r+1), f r j) =
      ∑ t ∈ Finset.range (n+1), ∑ r ∈ Finset.range (t+1), f r (t-r):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow:(∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1-r+1), f r j) =
        (∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-r+1), f r j) +
          ∑ r ∈ Finset.range (n+1), f r (n+1-r):=by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hle:r ≤ n:=by have:=Finset.mem_range.mp hr; omega
      rw [show n+1-r+1=(n-r+1)+1 by omega, Finset.sum_range_succ,
        show n-r+1=n+1-r by omega]
    change (∑ r ∈ Finset.range ((n+1)+1), ∑ j ∈ Finset.range (n+1-r+1), f r j) =
      ∑ t ∈ Finset.range ((n+1)+1), ∑ r ∈ Finset.range (t+1), f r (t-r)
    rw [Finset.sum_range_succ
      (f:=fun r => ∑ j ∈ Finset.range (n+1-r+1), f r j) (n+1)]
    rw [Finset.sum_range_succ
      (f:=fun t => ∑ r ∈ Finset.range (t+1), f r (t-r)) (n+1)]
    rw [hrow, ih]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one]
    rw [Finset.sum_range_succ
      (f:=fun r => f r (n+1-r)) (n+1)]
    simp only [Nat.sub_self]
    ring
theorem central_choose_factorial (j:ℕ) :
    ((2*j).choose j:ℚ)/(j.factorial:ℚ)=((2*j).factorial:ℚ)/(j.factorial:ℚ)^3:=by
  have hn:=Nat.choose_mul_factorial_mul_factorial (n:=2*j) (k:=j) (by omega)
  rw [show 2*j-j=j by omega] at hn
  have hc:((2*j).choose j:ℚ)*(j.factorial:ℚ)*(j.factorial:ℚ)=((2*j).factorial:ℚ):=by exact_mod_cast hn
  have hf:(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
  apply (div_eq_div_iff hf (pow_ne_zero 3 hf)).2
  linear_combination (j.factorial:ℚ)*hc
end N57.N21.N27
namespace N57.N21.N22
theorem cancel_odd (L:ℕ) (hL:L % 2 = 1) (v:ℕ → ℚ)
    (hv:∀ l ≤ L, v (L-l) = v l) :
    ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l * v l = 0:=by
  let S:ℚ := ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l * v l
  have hneg:(-1:ℚ)^L = -1:=by
    have he:L = 2*(L/2)+1:=by omega
    conv_lhs => rw [he, pow_add, pow_mul]
    norm_num
  have hreflect : ∑ l ∈ Finset.range (L+1), (-1:ℚ)^(L-l)*v (L-l) = S:=by
    simpa [S, Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun l:ℕ => (-1:ℚ)^l*v l) (L+1))
  have hterm (l:ℕ) (hl:l ∈ Finset.range (L+1)) :
      (-1:ℚ)^(L-l)*v (L-l) = -((-1:ℚ)^l*v l):=by
    have hle:l ≤ L:=by simp only [Finset.mem_range] at hl; omega
    have hpow:(-1:ℚ)^(L-l)*(-1:ℚ)^l = -1:=by
      rw [← pow_add, Nat.sub_add_cancel hle, hneg]
    have hsquare:((-1:ℚ)^l)^2 = 1:=by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [hv l hle]
    calc
      (-1:ℚ)^(L-l)*v l = ((-1:ℚ)^(L-l)*(-1:ℚ)^l)*(-1:ℚ)^l*v l:=by
        calc
          _ = (-1:ℚ)^(L-l)*(((-1:ℚ)^l)^2)*v l:=by rw [hsquare, mul_one]
          _ = _:=by ring
      _ = _:=by rw [hpow]; ring
  have hS:S = -S:=by
    calc
      S = ∑ l ∈ Finset.range (L+1), (-1:ℚ)^(L-l)*v (L-l):=hreflect.symm
      _ = ∑ l ∈ Finset.range (L+1), -((-1:ℚ)^l*v l):=Finset.sum_congr rfl hterm
      _ = -S:=by rw [Finset.sum_neg_distrib]
  change S = 0
  linarith
end N57.N21.N22
open scoped BigOperators
namespace N57.N21.N23
def basis (L j l:ℕ):ℚ :=
  if j ≤ l ∧ l ≤ L-j then (Nat.choose (L-2*j) (l-j):ℚ) else 0
theorem basis_reflect (L j l:ℕ) (hj:2*j ≤ L) (hl:l ≤ L) :
    basis L j (L-l) = basis L j l:=by
  have hs:(j ≤ L-l ∧ L-l ≤ L-j) ↔ (j ≤ l ∧ l ≤ L-j):=by omega
  unfold basis
  by_cases h:j ≤ l ∧ l ≤ L-j
  · simp only [if_pos h, if_pos (hs.mpr h)]
    have hk:l-j ≤ L-2*j:=by omega
    have he:L-l-j = (L-2*j)-(l-j):=by omega
    rw [he]
    congr 1
    first | exact Nat.choose_symm hk | exact (Nat.choose_symm hk).symm | exact?
  · simp only [if_neg h, if_neg (fun hh => h (hs.mp hh))]
theorem basis_sum_reflect (L n l:ℕ) (hl:l ≤ L) (d:ℕ → ℚ)
    (hd:∀ j < n, 2*j ≤ L) :
    (∑ j ∈ Finset.range n, d j * basis L j (L-l)) =
      ∑ j ∈ Finset.range n, d j * basis L j l:=by
  apply Finset.sum_congr rfl
  intro j hj
  rw [basis_reflect L j l (hd j (Finset.mem_range.mp hj)) hl]
theorem weighted_reflect (L l:ℕ) (hl:l ≤ L) (v:ℕ → ℚ)
    (hv:v (L-l) = v l) :
    (Nat.choose L (L-l):ℚ) * v (L-l) = (Nat.choose L l:ℚ) * v l:=by
  have h:Nat.choose L (L-l) = Nat.choose L l:=by
    first | exact Nat.choose_symm hl | exact (Nat.choose_symm hl).symm | exact?
  rw [h, hv]
end N57.N21.N23
namespace N57.N21.N27
open N57.N21.N23 N57.N21.N26
theorem quad_rational (x:ℚ) (n:ℕ):quad x n = diag x n :=
  quad_rational_of_nat n (fun m hm => natural_quadratic m n hm) x
theorem fall_split (a:ℚ) (r j:ℕ):fall a (r+j) = fall a r * fall (a-r) j:=by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, fall_succ, ih, fall_succ]
    push_cast
    ring
def W (L l:ℕ):ℚ :=
  ∑ r ∈ Finset.range (l+1), N24.kernelA L r * fall ((L:ℚ)/2) r * diag ((L:ℚ)/2-r) (l-r)
theorem W_direct (L l:ℕ):W L l =
    ∑ t ∈ Finset.range (l+1), directCoeff L t * gb ((L:ℚ)-2*t) (l-t):=by
  let N:ℚ:=(L:ℚ)/2
  let f:ℕ → ℕ → ℚ:=fun r j => N24.kernelA L r * fall N r *
    (gb (N-r) j * (-1:ℚ)^j * ((2*j).choose j:ℚ) * gb (2*(N-r)-2*j) (l-r-j))
  calc
    W L l = ∑ r ∈ Finset.range (l+1), ∑ j ∈ Finset.range (l-r+1), f r j:=by
      unfold W
      apply Finset.sum_congr rfl
      intro r hr
      change N24.kernelA L r * fall N r * diag (N-r) (l-r) = _
      rw [← quad_rational, quad, Finset.mul_sum] <;> rfl
    _ = ∑ t ∈ Finset.range (l+1), ∑ r ∈ Finset.range (t+1), f r (t-r):=triangle_diag f l
    _ = _:=by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' : t ≤ l:=by have:=Finset.mem_range.mp ht; omega
      unfold directCoeff conv
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ t:=by have:=Finset.mem_range.mp hr; omega
      have hs:r+(t-r)=t:=by omega
      have hfall:fall N r * fall (N-r) (t-r) = fall N t:=by
        rw [← fall_split, hs]
      have harg:2*(N-(r:ℚ))-2*((t-r:ℕ):ℚ) = (L:ℚ)-2*(t:ℚ):=by
        dsimp [N]
        rw [Nat.cast_sub hr']
        ring
      have hidx:l-r-(t-r)=l-t:=by omega
      have hcentral:((2*(t-r)).choose (t-r):ℚ)/((t-r).factorial:ℚ)=centralA (t-r) :=
        central_choose_factorial (t-r)
      dsimp only [f, signArray]
      rw [harg,hidx]
      unfold gb
      have hf:((t-r).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (t-r)
      calc
        _ = N24.kernelA L r * (fall N r * fall (N-r) (t-r)) * (-1:ℚ)^(t-r) *
            (((2*(t-r)).choose (t-r):ℚ)/((t-r).factorial:ℚ)) *
            (fall ((L:ℚ)-2*t) (l-t)/((l-t).factorial:ℚ)):=by ring
        _ = _:=by rw [hfall,hcentral] <;> ring
theorem W_basis (L l:ℕ) (hl:l ≤ L):W L l =
    ∑ j ∈ Finset.range (L+1), directCoeff L j * basis L j l:=by
  rw [W_direct]
  have hterm (j:ℕ) (hj:j ≤ l) :
      directCoeff L j * gb ((L:ℚ)-2*j) (l-j) = directCoeff L j * basis L j l:=by
    by_cases hc:2*j ≤ L
    · have hcast:(L:ℚ)-2*(j:ℚ)=((L-2*j:ℕ):ℚ):=by
        rw [Nat.cast_sub hc]
        push_cast
        ring
      rw [hcast, gb_nat]
      unfold basis
      by_cases hs:l ≤ L-j
      · rw [if_pos ⟨hj,hs⟩]
      · rw [if_neg (fun h => hs h.2), Nat.choose_eq_zero_of_lt (by omega:L-2*j < l-j), Nat.cast_zero]
    · rw [directCoeff_cutoff L j (by omega) (by omega),zero_mul,zero_mul]
  calc
    _ = ∑ j ∈ Finset.range (l+1), directCoeff L j * basis L j l:=by
      apply Finset.sum_congr rfl
      intro j hj
      exact hterm j (by have:=Finset.mem_range.mp hj; omega)
    _ = _:=by
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_range.mpr (by have:=Finset.mem_range.mp hj; omega)
      · intro j hj hnot
        have hn:¬j ≤ l:=by intro h; exact hnot (Finset.mem_range.mpr (by omega))
        simp [basis, hn]
theorem W_reflect (L l:ℕ) (hl:l ≤ L):W L (L-l) = W L l:=by
  rw [W_basis L (L-l) (by omega), W_basis L l hl]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ L:=by have:=Finset.mem_range.mp hj; omega
  by_cases hc:2*j ≤ L
  · rw [basis_reflect L j l hc hl]
  · rw [directCoeff_cutoff L j hj' (by omega),zero_mul,zero_mul]
theorem W_odd_cancel (L:ℕ) (hL:L%2=1) :
    ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l*((L.choose l:ℚ)*W L l)=0:=by
  apply N57.N21.N22.cancel_odd L hL
  intro l hl
  exact weighted_reflect L l hl (W L) (W_reflect L l hl)
end N57.N21.N27
namespace N57.N21.N28
open N57.N21.N23 N57.N21.N27
def lowerTerm (L r i:ℕ):ℚ :=
  4^r * fall ((L:ℚ)/2) (r+i)^2 * fall ((L:ℚ)-r) (2*i) /
    ((r.factorial:ℚ)*((r+2*i).factorial:ℚ)*(i.factorial:ℚ)^2)
theorem weighted_W_even (L r i:ℕ) (h:r+2*i ≤ L) :
    (L.choose (r+2*i):ℚ) *
      (N24.kernelA L r * fall ((L:ℚ)/2) r * diag ((L:ℚ)/2-r) (r+2*i-r)) =
    lowerTerm L r i:=by
  have hc:(L.choose (r+2*i):ℚ) = fall (L:ℚ) (r+2*i)/((r+2*i).factorial:ℚ) :=
    (gb_nat L (r+2*i)).symm
  have hF:fall (L:ℚ) r ≠ 0:=N24.fallK_nat_nonzero L r (by omega)
  have hf:(r.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero r
  have hg:((r+2*i).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (r+2*i)
  have hi:(i.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero i
  rw [hc, show r+2*i-r=2*i by omega]
  unfold diag
  rw [if_pos (by omega:(2*i)%2=0),show 2*i/2=i by omega]
  unfold lowerTerm gb N24.kernelA
  change fall (L:ℚ) (r+2*i)/((r+2*i).factorial:ℚ) *
    (4^r * fall ((L:ℚ)/2) r / ((r.factorial:ℚ)*fall (L:ℚ) r) * fall ((L:ℚ)/2) r *
      (fall ((L:ℚ)/2-r) i/(i.factorial:ℚ))^2) = _
  rw [fall_split (L:ℚ) r (2*i),fall_split ((L:ℚ)/2) r i]
  field_simp [hF,hf,hg,hi] <;> ring
def lowerByIndex (L l r:ℕ):ℚ :=
  if (l-r)%2=0 then lowerTerm L r ((l-r)/2) else 0
theorem weighted_W_factorial (L l:ℕ) (hl:l≤L) :
    (L.choose l:ℚ)*W L l = ∑ r ∈ Finset.range (l+1),lowerByIndex L l r:=by
  unfold W
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrl:r≤l:=by have:=Finset.mem_range.mp hr; omega
  by_cases he:(l-r)%2=0
  · unfold lowerByIndex
    rw [if_pos he]
    have hh:r+2*((l-r)/2)=l:=by omega
    have h:=weighted_W_even L r ((l-r)/2) (by omega)
    rw [hh] at h
    exact h
  · unfold lowerByIndex diag
    rw [if_neg he,if_neg he,mul_zero,mul_zero]
theorem weighted_factorial_odd_cancel (L:ℕ) (hL:L%2=1) :
    ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l *
      (∑ r ∈ Finset.range (l+1),lowerByIndex L l r) = 0:=by
  calc
    _ = ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l*((L.choose l:ℚ)*W L l):=by
      apply Finset.sum_congr rfl
      intro l hl
      rw [weighted_W_factorial L l (by have:=Finset.mem_range.mp hl; omega)]
    _ = 0:=W_odd_cancel L hL
def step2Fall (L n:ℕ):ℤ := ∏ j ∈ Finset.range n, ((L:ℤ)-2*(j:ℤ))
theorem step2Fall_cast (L n:ℕ):(step2Fall L n:ℚ) = 2^n * fall ((L:ℚ)/2) n:=by
  induction n with
  | zero => simp [step2Fall,fall]
  | succ n ih =>
    have hstep:step2Fall L (n+1) =
        step2Fall L n * ((L:ℤ)-2*(n:ℤ)):=by
      simp only [step2Fall, Finset.prod_range_succ]
    rw [hstep,Int.cast_mul,ih,fall_succ,pow_succ]
    push_cast
    ring
def ordinaryFall (L r n:ℕ):ℤ := ∏ j ∈ Finset.range n, ((L:ℤ)-(r:ℤ)-(j:ℤ))
theorem ordinaryFall_cast (L r n:ℕ):(ordinaryFall L r n:ℚ)=fall ((L:ℚ)-r) n:=by
  unfold ordinaryFall fall
  push_cast <;> rfl
def lowerNum (L r i:ℕ):ℤ:=step2Fall L (r+i)^2 * ordinaryFall L r (2*i)
def lowerDen (r i:ℕ):ℤ:=4^i*(r.factorial:ℤ)*((r+2*i).factorial:ℤ)*(i.factorial:ℤ)^2
theorem lowerTerm_integer_fraction (L r i:ℕ) :
    lowerTerm L r i = (lowerNum L r i:ℚ)/(lowerDen r i:ℚ):=by
  unfold lowerTerm lowerNum lowerDen
  push_cast
  rw [step2Fall_cast, ordinaryFall_cast, pow_add]
  have hf:(r.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero r
  have hg:((r+2*i).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (r+2*i)
  have hi:(i.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero i
  have hp:(4:ℚ)^i ≠ 0:=pow_ne_zero _ (by norm_num)
  have h2 (n:ℕ):((2:ℚ)^n)^2 = 4^n:=by rw [←pow_mul, Nat.mul_comm,pow_mul]; norm_num
  rw [mul_pow, mul_pow, h2 r, h2 i]
  field_simp [hf,hg,hi,hp] <;> ring
end N57.N21.N28
open scoped BigOperators
namespace N57.N21.N28
def sumDen (d:ℕ → ℤ):ℕ → ℤ
  | 0 => 1
  | n+1 => sumDen d n*d n
def sumNum (a d:ℕ → ℤ):ℕ → ℤ
  | 0 => 0
  | n+1 => sumNum a d n*d n+a n*sumDen d n
theorem clear_sum {R:Type*} [CommRing R] (a d:ℕ → ℤ) (v:ℕ → R) (n:ℕ)
    (hv:∀ j < n, (d j:R)*v j=1) :
    (sumDen d n:R)*(∑ j ∈ Finset.range n, (a j:R)*v j) = (sumNum a d n:R):=by
  induction n with
  | zero => simp [sumNum,sumDen]
  | succ n ih =>
    have h:=ih (fun j hj => hv j (by omega))
    have hd:=hv n (by omega)
    rw [Finset.sum_range_succ]
    simp only [sumNum,sumDen,Int.cast_add,Int.cast_mul]
    calc
      _ = (d n:R)*((sumDen d n:R)*(∑ j ∈ Finset.range n, (a j:R)*v j)) +
          (a n:R)*(sumDen d n:R)*((d n:R)*v n):=by ring
      _ = _:=by rw [h,hd]; ring
theorem denominator_inverse {R:Type*} [CommRing R] (d:ℕ → ℤ) (v:ℕ → R) (n:ℕ)
    (hv:∀ j < n, (d j:R)*v j=1) :
    (sumDen d n:R)*(∏ j ∈ Finset.range n, v j)=1:=by
  induction n with
  | zero => simp [sumDen]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    simp only [sumDen,Int.cast_mul]
    calc
      _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n, v j))*((d n:R)*v n):=by ring
      _ = 1:=by rw [ih (fun j hj => hv j (by omega)), hv n (by omega),one_mul]
theorem rational_zero_transfer {R:Type*} [CommRing R] (a d:ℕ → ℤ) (v:ℕ → R) (n:ℕ)
    (hd:∀ j < n, d j ≠ 0) (hv:∀ j < n, (d j:R)*v j=1)
    (hz:(∑ j ∈ Finset.range n, (a j:ℚ)/(d j:ℚ))=0) :
    ∑ j ∈ Finset.range n, (a j:R)*v j=0:=by
  have hQ:=clear_sum a d (fun j => ((d j:ℚ))⁻¹) n (fun j hj => by
    apply mul_inv_cancel₀
    exact_mod_cast hd j hj)
  simp only [← div_eq_mul_inv] at hQ
  rw [hz,mul_zero] at hQ
  have hN:sumNum a d n=0:=by exact_mod_cast hQ.symm
  have hR:=clear_sum a d v n hv
  rw [hN,Int.cast_zero] at hR
  have hD:=denominator_inverse d v n hv
  calc
    _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n,v j))*(∑ j ∈ Finset.range n,(a j:R)*v j):=by rw [hD,one_mul]
    _ = (∏ j ∈ Finset.range n,v j)*((sumDen d n:R)*(∑ j ∈ Finset.range n,(a j:R)*v j)):=by ring
    _ = 0:=by rw [hR,mul_zero]
end N57.N21.N28
namespace N57.N21.N29
open N57.N21.N28
theorem row_eval {R:Type*} [CommRing R] (a d:ℕ → ℤ) (v:ℕ → R) (n:ℕ)
    (hv:∀ j < n, (d j:R)*v j=1) :
    (∑ j ∈ Finset.range n, (a j:R)*v j) =
      (sumNum a d n:R)*(∏ j ∈ Finset.range n,v j):=by
  have hc:=clear_sum a d v n hv
  have hi:=denominator_inverse d v n hv
  calc
    _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n,v j)) * (∑ j ∈ Finset.range n,(a j:R)*v j):=by rw [hi,one_mul]
    _ = ((sumDen d n:R)*(∑ j ∈ Finset.range n,(a j:R)*v j)) * (∏ j ∈ Finset.range n,v j):=by ring
    _ = _:=by rw [hc]
theorem nested_zero_transfer {R:Type*} [CommRing R] (a d:ℕ → ℕ → ℤ)
    (v:ℕ → ℕ → R) (m:ℕ → ℕ) (n:ℕ)
    (hd:∀ i < n, ∀ j < m i, d i j ≠ 0)
    (hv:∀ i < n, ∀ j < m i, (d i j:R)*v i j=1)
    (hz:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ))=0) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:R)*v i j=0:=by
  let A:ℕ → ℤ:=fun i => sumNum (a i) (d i) (m i)
  let D:ℕ → ℤ:=fun i => sumDen (d i) (m i)
  let V:ℕ → R:=fun i => ∏ j ∈ Finset.range (m i), v i j
  have hQ (i:ℕ) (hi:i < n):∀ j < m i, (d i j:ℚ)*((d i j:ℚ))⁻¹=1:=by
    intro j hj
    apply mul_inv_cancel₀
    exact_mod_cast hd i hi j hj
  have hDQ (i:ℕ) (hi:i < n):(D i:ℚ) ≠ 0:=by
    have h:=denominator_inverse (d i) (fun j => ((d i j:ℚ))⁻¹) (m i) (hQ i hi)
    change (D i:ℚ)*_ = 1 at h
    intro hzero
    rw [hzero,zero_mul] at h
    norm_num at h
  have hrowQ (i:ℕ) (hi:i < n):(∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ)) = (A i:ℚ)/(D i:ℚ):=by
    have h:=clear_sum (a i) (d i) (fun j => ((d i j:ℚ))⁻¹) (m i) (hQ i hi)
    simp only [← div_eq_mul_inv] at h
    change (D i:ℚ)*(∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ)) = (A i:ℚ) at h
    apply (eq_div_iff (hDQ i hi)).2
    rw [mul_comm]
    exact h
  have hzero:(∑ i ∈ Finset.range n, (A i:ℚ)/(D i:ℚ)) = 0:=by
    calc
      _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ):=by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hrowQ i (Finset.mem_range.mp hi)).symm
      _ = 0:=hz
  have houter:=rational_zero_transfer A D V n
    (fun i hi => by exact_mod_cast hDQ i hi)
    (fun i hi => denominator_inverse (d i) (v i) (m i) (hv i hi)) hzero
  calc
    _ = ∑ i ∈ Finset.range n, (A i:R)*V i:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact row_eval (a i) (d i) (v i) (m i) (hv i (Finset.mem_range.mp hi))
    _ = 0:=houter
end N57.N21.N29
open scoped BigOperators
namespace N57.N21.N29
theorem small_nat_ne_zero (p n:ℕ) [Fact p.Prime] (hn:n < p) (hpos:0 < n):(n:ZMod p) ≠ 0:=by
  intro hz
  have hdiv:p ∣ n:=by
    first
    | exact (ZMod.natCast_eq_zero_iff n p).mp hz
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd n p).mp hz
    | exact?
  have hle:=Nat.le_of_dvd hpos hdiv
  omega
theorem factorial_unit (p n:ℕ) [Fact p.Prime] (hn:n < p):(n.factorial:ZMod p) ≠ 0:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (small_nat_ne_zero p (n+1) hn (by omega)) (ih (by omega))
theorem four_unit (p:ℕ) [Fact p.Prime] (hp:2 < p):(4:ZMod p) ≠ 0:=by
  have h2:=small_nat_ne_zero p 2 hp (by decide)
  have he:(4:ZMod p) = (2:ZMod p)*2:=by ring
  rw [he]
  exact mul_ne_zero h2 h2
theorem lower_den_unit (p L r i:ℕ) [Fact p.Prime] (hp:2 < p) (hL:L < p)
    (h:r+2*i ≤ L):(4:ZMod p)^i*(r.factorial:ZMod p)*((r+2*i).factorial:ZMod p)*(i.factorial:ZMod p)^2 ≠ 0:=by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (four_unit p hp))
    (factorial_unit p r (by omega))) (factorial_unit p (r+2*i) (by omega)))
      (pow_ne_zero _ (factorial_unit p i (by omega)))
end N57.N21.N29
namespace N57.N21.N28
theorem tail_regions (p n L r i:ℕ) (hn:n < p) (hL:2*n=p+L)
    (hr:r ≤ L) (hi:i ≤ n-r) :
    (p ≤ 2*n-r-2*i ↔ r+2*i ≤ L) ∧
    (p ≤ r+2*i ↔ r+2*(n-r-i) ≤ L):=by omega
theorem tail_disjoint (p n L r i:ℕ) (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:i≤n-r):¬(r+2*i≤L ∧ r+2*(n-r-i)≤L):=by omega
theorem lower_factorial_unit_bound (p n L r i:ℕ) (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:r+2*i≤L):r<p ∧ i<p ∧ r+2*i<p ∧ r+i≤n:=by omega
theorem half_row_bounds (p n r i:ℕ) (hn:n<p) (hr:r≤n)
    (hi:i≤n-r-i):r+2*i≤n ∧ r+2*i<p:=by omega
theorem middle_factor_hits (p n L r i:ℕ) (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:r+2*i≤n) (hm:L<r+2*i) :
    ∃ j<2*i, 2*n-r-j=p:=by
  refine ⟨L-r,by omega,by omega⟩
def fallR {R:Type*} [CommRing R] (x:R) (n:ℕ):R :=
    ∏ j ∈ Finset.range n, (x-(j:R))
theorem fallR_congr {R:Type*} [CommRing R] {x y:R} (h:x=y) (n:ℕ) :
    fallR x n=fallR y n:=by rw [h]
theorem fallR_hit {R:Type*} [CommRing R] (x:R) (n j:ℕ) (hj:j<n)
    (hx:x=(j:R)):fallR x n=0:=by
  unfold fallR
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
  rw [hx,sub_self]
theorem middle_fall_zero (p n L r i:ℕ) (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:r+2*i≤n) (hm:L<r+2*i) :
    fallR ((2*n-r:ℕ):ZMod p) (2*i)=0:=by
  have hj:L-r<2*i:=by omega
  apply fallR_hit _ _ (L-r) hj
  have he:2*n-r=p+(L-r):=by omega
  rw [he,Nat.cast_add]
  simp
end N57.N21.N28
namespace N57.N21.N29
open N57.N21.N28
def signedNum (L l r:ℕ):ℤ :=
  if (l-r)%2=0 then (-1:ℤ)^l*lowerNum L r ((l-r)/2) else 0
def signedDen (l r:ℕ):ℤ :=
  if (l-r)%2=0 then lowerDen r ((l-r)/2) else 1
theorem signed_fraction (L l r:ℕ) :
    (signedNum L l r:ℚ)/(signedDen l r:ℚ) = (-1:ℚ)^l*lowerByIndex L l r:=by
  by_cases h:(l-r)%2=0
  · simp only [signedNum,signedDen,lowerByIndex,if_pos h,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [lowerTerm_integer_fraction]
    ring
  · simp [signedNum,signedDen,lowerByIndex,h]
theorem signedDen_nonzero (l r:ℕ):signedDen l r ≠ 0:=by
  by_cases h:(l-r)%2=0
  · simp only [signedDen,if_pos h]
    unfold lowerDen
    positivity
  · simp [signedDen,h]
theorem signedDen_unit (p L l r:ℕ) [Fact p.Prime] (hp:2 < p) (hL:L < p)
    (hl:l ≤ L) (hr:r ≤ l):(signedDen l r:ZMod p) ≠ 0:=by
  by_cases h:(l-r)%2=0
  · simp only [signedDen,if_pos h]
    unfold lowerDen
    push_cast
    exact lower_den_unit p L r ((l-r)/2) hp hL (by omega)
  · simp [signedDen,h]
theorem modular_weighted_odd_cancel (p L:ℕ) [Fact p.Prime] (hp:2 < p)
    (hL:L < p) (ho:L%2=1) :
    ∑ l ∈ Finset.range (L+1), ∑ r ∈ Finset.range (l+1),
      (signedNum L l r:ZMod p)/(signedDen l r:ZMod p)=0:=by
  have hQ:(∑ l ∈ Finset.range (L+1), ∑ r ∈ Finset.range (l+1),
      (signedNum L l r:ℚ)/(signedDen l r:ℚ))=0:=by
    calc
      _ = ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l * (∑ r ∈ Finset.range (l+1),lowerByIndex L l r):=by
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        exact signed_fraction L l r
      _ = 0:=weighted_factorial_odd_cancel L ho
  have h:=nested_zero_transfer (signedNum L) signedDen
    (fun l r => ((signedDen l r:ZMod p))⁻¹) (fun l => l+1) (L+1)
    (fun l hl r hr => signedDen_nonzero l r)
    (fun l hl r hr => mul_inv_cancel₀ (signedDen_unit p L l r hp hL (by omega) (by omega))) hQ
  simpa only [div_eq_mul_inv] using h
theorem fallR_succ' {R:Type*} [CommRing R] (x:R) (m:ℕ) :
    fallR x (m+1)=fallR x m*(x-(m:R)):=by
  simp only [fallR,Finset.prod_range_succ]
theorem step2Fall_mod (p L n m:ℕ) [Fact p.Prime] (hL:2*n=p+L) :
    (step2Fall L m:ZMod p) = 2^m * fallR (n:ZMod p) m:=by
  have hx:(L:ZMod p)=2*(n:ZMod p):=by
    have h:=congrArg (fun x:ℕ => (x:ZMod p)) hL
    push_cast at h
    simpa using h.symm
  induction m with
  | zero => simp [step2Fall,fallR]
  | succ m ih =>
    have hstep:step2Fall L (m+1) = step2Fall L m*((L:ℤ)-2*(m:ℤ)):=by
      simp only [step2Fall,Finset.prod_range_succ]
    rw [hstep,Int.cast_mul,ih,fallR_succ',pow_succ]
    push_cast
    rw [hx]
    ring
theorem ordinaryFall_mod (p L n r m:ℕ) [Fact p.Prime]
    (hL:2*n=p+L) (hr:r ≤ 2*n) :
    (ordinaryFall L r m:ZMod p)=fallR ((2*n-r:ℕ):ZMod p) m:=by
  have hx:((2*n-r:ℕ):ZMod p)=(L:ZMod p)-(r:ZMod p):=by
    rw [Nat.cast_sub hr,hL,Nat.cast_add]
    simp
  unfold ordinaryFall fallR
  push_cast
  rw [hx]
def orientedTerm (p n r i:ℕ) [Fact p.Prime]:ZMod p :=
  4^r * fallR (n:ZMod p) (r+i)^2 * fallR ((2*n-r:ℕ):ZMod p) (2*i) /
    ((r.factorial:ZMod p)*((r+2*i).factorial:ZMod p)*(i.factorial:ZMod p)^2)
theorem oriented_lower_compare (p L n r i:ℕ) [Fact p.Prime] (hp:2 < p)
    (hn:n < p) (hL:2*n=p+L) (hl:r+2*i ≤ L) :
    (lowerNum L r i:ZMod p)/(lowerDen r i:ZMod p)=orientedTerm p n r i:=by
  have hLp:L < p:=by omega
  have hr:r ≤ 2*n:=by omega
  have hf:=factorial_unit p r (by omega)
  have hg:=factorial_unit p (r+2*i) (by omega)
  have hi:=factorial_unit p i (by omega)
  have h4:=pow_ne_zero i (four_unit p hp)
  have h2 (m:ℕ):((2:ZMod p)^m)^2 = 4^m:=by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    have he:(2:ZMod p)^2=4:=by ring
    rw [he]
  unfold lowerNum lowerDen orientedTerm
  push_cast
  rw [step2Fall_mod p L n (r+i) hL,ordinaryFall_mod p L n r (2*i) hL hr,mul_pow,h2,pow_add]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hf) hg) (pow_ne_zero _ hi))
    (mul_ne_zero (mul_ne_zero hf hg) (pow_ne_zero _ hi))).2
  ring
theorem oriented_middle_zero (p L n r i:ℕ) [Fact p.Prime] (hn:n < p)
    (hL:2*n=p+L) (hr:r ≤ L) (hi:r+2*i ≤ n) (hm:L < r+2*i) :
    orientedTerm p n r i=0:=by
  unfold orientedTerm
  rw [middle_fall_zero p n L r i hn hL hr hi hm,mul_zero,zero_div]
end N57.N21.N29
open scoped BigOperators
namespace N57.N21.N29
theorem symmetric_endpoints {R:Type*} [CommRing R] (k:ℕ) (f:ℕ → R) (P:ℕ → Prop)
    [DecidablePred P] (hs:∀ i ≤ k, f (k-i)=f i)
    (hd:∀ i ≤ k, ¬(P i ∧ P (k-i)))
    (hz:∀ i ≤ k, ¬P i → ¬P (k-i) → f i=0) :
    (∑ i ∈ Finset.range (k+1), f i) = 2*∑ i ∈ Finset.range (k+1), if P i then f i else 0:=by
  let g:ℕ → R:=fun i => if P i then f i else 0
  have hterm (i:ℕ) (hi:i ∈ Finset.range (k+1)):f i = g i + g (k-i):=by
    have hle:i ≤ k:=by have:=Finset.mem_range.mp hi; omega
    by_cases hp:P i
    · have hn:¬P (k-i):=fun h => hd i hle ⟨hp,h⟩
      simp [g,hp,hn]
    · by_cases hq:P (k-i)
      · simp [g,hp,hq,hs i hle]
      · simp [g,hp,hq,hz i hle hp hq]
  have href:(∑ i ∈ Finset.range (k+1), g (k-i)) = ∑ i ∈ Finset.range (k+1), g i:=by
    simpa [Nat.add_sub_cancel] using (Finset.sum_range_reflect g (k+1))
  change _ = 2*∑ i ∈ Finset.range (k+1), g i
  rw [show (∑ i ∈ Finset.range (k+1), f i) = ∑ i ∈ Finset.range (k+1), (g i+g (k-i)) from Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib,href]
  ring
theorem orient_middle {R:Type*} [CommRing R] (k:ℕ) (f:ℕ → R) (P:ℕ → Prop)
    (hs:∀ i ≤ k, f (k-i)=f i)
    (hz:∀ i ≤ k, i ≤ k-i → ¬P i → f i=0) :
    ∀ i ≤ k, ¬P i → ¬P (k-i) → f i=0:=by
  intro i hi hp hq
  by_cases hh:i ≤ k-i
  · exact hz i hi hh hp
  · have hle:k-i ≤ k:=by omega
    have he:k-(k-i)=i:=by omega
    have ho:k-i ≤ k-(k-i):=by omega
    rw [← hs i hi]
    exact hz (k-i) hle ho hq
end N57.N21.N29
open scoped BigOperators
namespace N57.N21.N30
theorem triangle_diag_ring {R:Type*} [CommRing R] (f:ℕ → ℕ → R) (n:ℕ) :
    (∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-r+1), f r j) =
      ∑ t ∈ Finset.range (n+1), ∑ r ∈ Finset.range (t+1), f r (t-r):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow:(∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1-r+1), f r j) =
        (∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-r+1), f r j) +
          ∑ r ∈ Finset.range (n+1), f r (n+1-r):=by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hle:r ≤ n:=by have:=Finset.mem_range.mp hr; omega
      rw [show n+1-r+1=(n-r+1)+1 by omega, Finset.sum_range_succ,
        show n-r+1=n+1-r by omega]
    change (∑ r ∈ Finset.range ((n+1)+1), ∑ j ∈ Finset.range (n+1-r+1), f r j) =
      ∑ t ∈ Finset.range ((n+1)+1), ∑ r ∈ Finset.range (t+1), f r (t-r)
    rw [Finset.sum_range_succ
      (f:=fun r => ∑ j ∈ Finset.range (n+1-r+1), f r j) (n+1)]
    rw [Finset.sum_range_succ
      (f:=fun t => ∑ r ∈ Finset.range (t+1), f r (t-r)) (n+1)]
    rw [hrow, ih]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one]
    rw [Finset.sum_range_succ (f:=fun r => f r (n+1-r)) (n+1)]
    simp only [Nat.sub_self]
    ring
theorem padded_even_sum {R:Type*} [AddCommMonoid R] (f:ℕ → R) (m:ℕ) :
    (∑ j ∈ Finset.range (m+1), if j%2=0 then f (j/2) else 0) =
      ∑ i ∈ Finset.range (m/2+1), f i:=by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f:=fun j => if j%2=0 then f (j/2) else 0) (m+1), ih]
    by_cases h:(m+1)%2=0
    · have hs:(m+1)/2=m/2+1:=by omega
      rw [if_pos h, hs, Finset.sum_range_succ (f:=f) (m/2+1)]
    · have hs:(m+1)/2=m/2:=by omega
      rw [if_neg h, hs, add_zero]
theorem extend_cutoff {R:Type*} [AddCommMonoid R] (f:ℕ → R) (a b:ℕ) (hab:a≤b) :
    (∑ i ∈ Finset.range (b+1), if i≤a then f i else 0) =
      ∑ i ∈ Finset.range (a+1), f i:=by
  calc
    _ = ∑ i ∈ Finset.range (a+1), if i≤a then f i else 0:=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro i hi hnot
        have hn:¬i≤a:=by
          intro h
          exact hnot (Finset.mem_range.mpr (by omega))
        rw [if_neg hn]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (by have:=Finset.mem_range.mp hi; omega)]
theorem padded_row {R:Type*} [AddCommMonoid R] (f:ℕ → R) (L n r:ℕ)
    (hr:r≤L) (hLn:L≤n) :
    (∑ j ∈ Finset.range (L-r+1), if j%2=0 then f (j/2) else 0) =
      ∑ i ∈ Finset.range (n-r+1), if r+2*i≤L then f i else 0:=by
  rw [padded_even_sum]
  calc
    _ = ∑ i ∈ Finset.range (n-r+1), if i≤(L-r)/2 then f i else 0 :=
      (extend_cutoff f ((L-r)/2) (n-r) (by omega)).symm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro i hi
      have he:(i≤(L-r)/2) ↔ r+2*i≤L:=by omega
      simp only [he]
end N57.N21.N30
open scoped BigOperators
namespace N57.N21.N30
def fallProd {R:Type*} [CommRing R] (x:R) (m:ℕ):R :=
  ∏ j ∈ Finset.range m, (x-(j:R))
theorem fallProd_factorial (n m:ℕ) (hm:m≤n) :
    fallProd (n:ℚ) m * ((n-m).factorial:ℚ) = (n.factorial:ℚ):=by
  induction m with
  | zero => simp [fallProd]
  | succ m ih =>
    have he:n-m=(n-(m+1))+1:=by omega
    have h:=ih (by omega)
    rw [he, Nat.factorial_succ, Nat.cast_mul] at h
    have hc:((n-(m+1):ℕ):ℚ)+1=(n:ℚ)-(m:ℚ):=by
      rw [Nat.cast_sub (by omega:m+1≤n)]
      push_cast
      ring
    simp only [Nat.cast_add,Nat.cast_one] at h
    rw [hc] at h
    unfold fallProd at *
    rw [Finset.prod_range_succ]
    linear_combination h
theorem fallProd_factorial_div (n m:ℕ) (hm:m≤n) :
    fallProd (n:ℚ) m = (n.factorial:ℚ)/((n-m).factorial:ℚ):=by
  have hf:((n-m).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (n-m)
  exact (eq_div_iff hf).2 (fallProd_factorial n m hm)
def originalQ (n r i:ℕ):ℚ :=
  4^r * (n.factorial:ℚ)^2 * ((2*n-r).factorial:ℚ) /
    ((r.factorial:ℚ)*((2*n-r-2*i).factorial:ℚ)*((r+2*i).factorial:ℚ)*
      (i.factorial:ℚ)^2*((n-r-i).factorial:ℚ)^2)
def orientedQ (n r i:ℕ):ℚ :=
  4^r * fallProd (n:ℚ) (r+i)^2 * fallProd ((2*n-r:ℕ):ℚ) (2*i) /
    ((r.factorial:ℚ)*((r+2*i).factorial:ℚ)*(i.factorial:ℚ)^2)
theorem originalQ_reflect (n r i:ℕ) (hr:r≤n) (hi:i≤n-r) :
    originalQ n r (n-r-i)=originalQ n r i:=by
  unfold originalQ
  rw [show 2*n-r-2*(n-r-i)=r+2*i by omega,
      show r+2*(n-r-i)=2*n-r-2*i by omega,
      show n-r-(n-r-i)=i by omega]
  have hfac (k:ℕ):(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac] <;> ring
theorem originalQ_eq_oriented (n r i:ℕ) (hr:r≤n) (hi:i≤n-r) :
    originalQ n r i=orientedQ n r i:=by
  unfold originalQ orientedQ
  rw [fallProd_factorial_div n (r+i) (by omega),
      fallProd_factorial_div (2*n-r) (2*i) (by omega),
      show n-(r+i)=n-r-i by omega]
  have hfac (k:ℕ):(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac] <;> ring
def halfIndex (n r i:ℕ):ℕ:=min i (n-r-i)
theorem halfIndex_reflect (n r i:ℕ) (hi:i≤n-r) :
    halfIndex n r (n-r-i)=halfIndex n r i:=by
  unfold halfIndex
  rw [show n-r-(n-r-i)=i by omega, min_comm]
theorem halfIndex_bound (n r i:ℕ) (hr:r≤n) (hi:i≤n-r) :
    r+2*halfIndex n r i≤n:=by
  have h1:=min_le_left i (n-r-i)
  have h2:=min_le_right i (n-r-i)
  unfold halfIndex
  omega
theorem originalQ_half (n r i:ℕ) (hr:r≤n) (hi:i≤n-r) :
    originalQ n r i=orientedQ n r (halfIndex n r i):=by
  unfold halfIndex
  by_cases h:i≤n-r-i
  · rw [min_eq_left h]
    exact originalQ_eq_oriented n r i hr hi
  · have h' : n - r - i ≤ i:=by omega
    rw [min_eq_right h', ← originalQ_reflect n r i hr hi]
    exact originalQ_eq_oriented n r (n-r-i) hr (by omega)
end N57.N21.N30
namespace N57.N21.N30
open N57.N21.N29 N57.N21.N28
theorem signed_slot (p L r j:ℕ) [Fact p.Prime] :
    (signedNum L (r+j) r:ZMod p)/(signedDen (r+j) r:ZMod p) =
      if j%2=0 then (-1:ZMod p)^r *
        ((lowerNum L r (j/2):ZMod p)/(lowerDen r (j/2):ZMod p)) else 0:=by
  unfold signedNum signedDen
  rw [show r+j-r=j by omega]
  by_cases h:j%2=0
  · simp only [if_pos h]
    have hj:j=2*(j/2):=by omega
    have hs:(-1:ZMod p)^(r+j)=(-1:ZMod p)^r:=by
      calc
        _ = (-1:ZMod p)^r * (-1:ZMod p)^j:=by rw [pow_add]
        _ = _:=by
          have he:(-1:ZMod p)^j=1:=by
            calc
              _ = (-1:ZMod p)^(2*(j/2)):=congrArg (fun k:ℕ => (-1:ZMod p)^k) hj
              _ = 1:=by rw [pow_mul] <;> norm_num
          rw [he,mul_one]
    push_cast
    rw [hs, mul_div_assoc]
  · simp [h]
theorem lower_endpoints_zero (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1) :
    (∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1),
      if r+2*i≤L then (-1:ZMod p)^r*orientedTerm p n r i else 0)=0:=by
  have hLp:L<p:=by omega
  have hLn:L≤n:=by omega
  let f:ℕ → ℕ → ZMod p:=fun r j =>
    (signedNum L (r+j) r:ZMod p)/(signedDen (r+j) r:ZMod p)
  have hz:(∑ r ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L-r+1), f r j)=0:=by
    rw [triangle_diag_ring f L]
    calc
      _ = ∑ l ∈ Finset.range (L+1), ∑ r ∈ Finset.range (l+1),
          (signedNum L l r:ZMod p)/(signedDen l r:ZMod p):=by
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro r hr
        have he:r+(l-r)=l:=by have:=Finset.mem_range.mp hr; omega
        simp only [f, he]
      _ = 0:=modular_weighted_odd_cancel p L hp hLp ho
  calc
    _ = ∑ r ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L-r+1), f r j:=by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r≤L:=by have:=Finset.mem_range.mp hr; omega
      let g:ℕ → ZMod p:=fun i => (-1:ZMod p)^r *
        ((lowerNum L r i:ZMod p)/(lowerDen r i:ZMod p))
      calc
        _ = ∑ i ∈ Finset.range (n-r+1), if r+2*i≤L then g i else 0:=by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h:r+2*i≤L
          · simp only [if_pos h]
            dsimp [g]
            rw [oriented_lower_compare p L n r i hp hn hL h]
          · simp only [if_neg h]
        _ = ∑ j ∈ Finset.range (L-r+1), if j%2=0 then g (j/2) else 0 :=
          (padded_row g L n r hr' hLn).symm
        _ = _:=by
          apply Finset.sum_congr rfl
          intro j hj
          exact (signed_slot p L r j).symm
    _ = 0:=hz
def tailRowTerm (p n r i:ℕ) [Fact p.Prime]:ZMod p :=
  (-1:ZMod p)^r * orientedTerm p n r (halfIndex n r i)
theorem tailRow_reflect (p n r i:ℕ) [Fact p.Prime] (hi:i≤n-r) :
    tailRowTerm p n r (n-r-i)=tailRowTerm p n r i:=by
  unfold tailRowTerm
  rw [halfIndex_reflect n r i hi]
theorem tailRow_lower (p L n r i:ℕ) [Fact p.Prime] (hn:n<p) (hL:2*n=p+L)
    (h:r+2*i≤L):tailRowTerm p n r i=(-1:ZMod p)^r*orientedTerm p n r i:=by
  unfold tailRowTerm halfIndex
  rw [min_eq_left (by omega:i≤n-r-i)]
theorem tailRow_middle (p L n r i:ℕ) [Fact p.Prime] (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:i≤n-r) (hor:i≤n-r-i) (hm:¬r+2*i≤L):tailRowTerm p n r i=0:=by
  unfold tailRowTerm halfIndex
  rw [min_eq_left hor, oriented_middle_zero p L n r i hn hL hr (by omega) (by omega),mul_zero]
theorem tailRow_sum (p L n r:ℕ) [Fact p.Prime] (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) :
    (∑ i ∈ Finset.range (n-r+1), tailRowTerm p n r i) =
      2*∑ i ∈ Finset.range (n-r+1), if r+2*i≤L then (-1:ZMod p)^r*orientedTerm p n r i else 0:=by
  let P:ℕ → Prop:=fun i => r+2*i≤L
  have hs:∀ i≤n-r, tailRowTerm p n r (n-r-i)=tailRowTerm p n r i :=
    fun i hi => tailRow_reflect p n r i hi
  have hd:∀ i≤n-r, ¬(P i ∧ P (n-r-i)) :=
    fun i hi => tail_disjoint p n L r i hn hL hr hi
  have hm:∀ i≤n-r, i≤n-r-i → ¬P i → tailRowTerm p n r i=0 :=
    fun i hi hor hz => tailRow_middle p L n r i hn hL hr hi hor hz
  have hz:=orient_middle (n-r) (fun i:ℕ => (tailRowTerm p n r i:ZMod p)) P hs hm
  classical
  rw [symmetric_endpoints (n-r) (fun i:ℕ => (tailRowTerm p n r i:ZMod p)) P hs hd hz]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [P]
  by_cases h:r+2*i≤L
  · simp only [if_pos h,tailRow_lower p L n r i hn hL h]
  · simp only [if_neg h]
theorem reflected_tail_zero (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1) :
    (∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1), tailRowTerm p n r i)=0:=by
  calc
    _ = ∑ r ∈ Finset.range (L+1), 2*∑ i ∈ Finset.range (n-r+1),
          if r+2*i≤L then (-1:ZMod p)^r*orientedTerm p n r i else 0:=by
      apply Finset.sum_congr rfl
      intro r hr
      exact tailRow_sum p L n r hn hL (by have:=Finset.mem_range.mp hr; omega)
    _ = 0:=by rw [← Finset.mul_sum, lower_endpoints_zero p L n hp hn hL ho, mul_zero]
theorem original_sign {R:Type*} [CommRing R] (n r:ℕ) (hr:r≤n) :
    (-1:R)^(n-r)=(-1:R)^n*(-1:R)^r:=by
  rw [← pow_add, show n+r=(n-r)+2*r by omega, pow_add, pow_mul] <;> norm_num
def originalTailTerm (p n r i:ℕ) [Fact p.Prime]:ZMod p :=
  (-1:ZMod p)^(n-r)*orientedTerm p n r (halfIndex n r i)
theorem original_tail_zero (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1) :
    (∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1), originalTailTerm p n r i)=0:=by
  calc
    _ = ∑ r ∈ Finset.range (L+1), (-1:ZMod p)^n *
          ∑ i ∈ Finset.range (n-r+1), tailRowTerm p n r i:=by
      apply Finset.sum_congr rfl
      intro r hr
      have h:r≤n:=by have:=Finset.mem_range.mp hr; omega
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      unfold originalTailTerm tailRowTerm
      rw [original_sign n r h, mul_assoc]
    _ = 0:=by rw [← Finset.mul_sum, reflected_tail_zero p L n hp hn hL ho, mul_zero]
end N57.N21.N30
open scoped BigOperators
namespace N57.N21.N31
def reduceP (p:ℕ):ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right p p) (ZMod p)
theorem p_square_zero (p:ℕ):(p:ZMod (p^2))^2=0:=by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _
theorem kernel_annihilate (p:ℕ) [Fact p.Prime] (x:ZMod (p^2))
    (hx:reduceP p x=0):(p:ZMod (p^2))*x=0:=by
  have hp:p.Prime:=Fact.out
  letI:NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
  have hv:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have hz:(x.val:ZMod p)=0:=by
    calc
      _ = reduceP p (x.val:ZMod (p^2)):=(map_natCast (reduceP p) _).symm
      _ = 0:=by rw [hv,hx]
  obtain ⟨k,hk⟩:=(ZMod.natCast_eq_zero_iff x.val p).mp hz
  calc
    _ = (p:ZMod (p^2))*(x.val:ZMod (p^2)):=by rw [hv]
    _ = (p:ZMod (p^2))^2*(k:ZMod (p^2)):=by rw [hk,Nat.cast_mul]; ring
    _ = 0:=by rw [p_square_zero,zero_mul]
theorem small_square_unit (p a:ℕ) [Fact p.Prime] (ha:a<p) (hpos:0<a) :
    IsUnit (a:ZMod (p^2)):=by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).2
  intro h
  have:=Nat.le_of_dvd hpos h
  omega
theorem factorial_square_unit (p a:ℕ) [Fact p.Prime] (ha:a<p) :
    IsUnit (a.factorial:ZMod (p^2)):=by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact (small_square_unit p (a+1) ha (by omega)).mul (ih (by omega))
theorem reduce_inv (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)) (hu:IsUnit x) :
    reduceP p x⁻¹=(reduceP p x)⁻¹:=by
  have h:=congrArg (reduceP p) (ZMod.mul_inv_of_unit x hu)
  simp only [map_mul,map_one] at h
  have hn:reduceP p x ≠ 0:=by
    intro hz
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  calc
    _ = (reduceP p x)⁻¹ * ((reduceP p x)*(reduceP p x⁻¹)):=by
      rw [← mul_assoc, inv_mul_cancel₀ hn,one_mul]
    _ = _:=by rw [h,mul_one]
theorem reduce_div (p:ℕ) [Fact p.Prime] (x y:ZMod (p^2)) (hu:IsUnit y) :
    reduceP p (x*y⁻¹) = reduceP p x / reduceP p y:=by
  simp only [div_eq_mul_inv,map_mul,reduce_inv p y hu]
end N57.N21.N31
open scoped BigOperators
namespace N57.N21.N31
theorem factorial_mod_nonzero (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    (n.factorial:ZMod p) ≠ 0:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro h
    have hd:=(ZMod.natCast_eq_zero_iff (n+1) p).mp h
    have:=Nat.le_of_dvd (by omega:0<n+1) hd
    omega
theorem central_choose_dvd (p n:ℕ) [Fact p.Prime] (hn:n<p) (hpn:p≤2*n) :
    p ∣ (2*n).choose n:=by
  have hp:p.Prime:=Fact.out
  have hd:p ∣ (2*n).factorial:=by
    exact Nat.dvd_factorial hp.pos hpn
  have hfac:((2*n).choose n)*n.factorial*n.factorial=(2*n).factorial:=by
    have h:=Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
    rwa [show 2*n-n=n by omega] at h
  have hz:((2*n).factorial:ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ _).2 hd
  have h:=congrArg (fun a:ℕ => (a:ZMod p)) hfac
  push_cast at h
  rw [hz] at h
  have hf:=factorial_mod_nonzero p n hn
  have h0:((2*n).choose n:ZMod p)=0:=by
    rcases mul_eq_zero.mp h with h1|h1
    · exact (mul_eq_zero.mp h1).resolve_right hf
    · exact (hf h1).elim
  exact (ZMod.natCast_eq_zero_iff _ _).1 h0
end N57.N21.N31
namespace N57.N21.N31
open N57.N21.N28 N57.N21.N29 N57.N21.N30
def orientedSquare (p n r i:ℕ):ZMod (p^2) :=
  4^r * fallR (n:ZMod (p^2)) (r+i)^2 * fallR ((2*n-r:ℕ):ZMod (p^2)) (2*i) *
    ((r.factorial:ZMod (p^2))*((r+2*i).factorial:ZMod (p^2))*(i.factorial:ZMod (p^2))^2)⁻¹
theorem reduce_fall (p m k:ℕ) :
    reduceP p (fallR (m:ZMod (p^2)) k)=fallR (m:ZMod p) k:=by
  unfold fallR
  simp only [map_prod,map_sub,map_natCast]
theorem oriented_square_reduce (p n r i:ℕ) [Fact p.Prime] (hn:n<p)
    (hi:r+2*i≤n):reduceP p (orientedSquare p n r i)=orientedTerm p n r i:=by
  have hu:IsUnit ((r.factorial:ZMod (p^2))*((r+2*i).factorial:ZMod (p^2))*(i.factorial:ZMod (p^2))^2) :=
    ((factorial_square_unit p r (by omega)).mul (factorial_square_unit p (r+2*i) (by omega))).mul
      ((factorial_square_unit p i (by omega)).pow 2)
  unfold orientedSquare orientedTerm
  rw [reduce_div p _ _ hu]
  simp only [map_mul,map_pow,map_natCast,map_ofNat,reduce_fall]
def squareTailTerm (p n r i:ℕ):ZMod (p^2) :=
  (-1:ZMod (p^2))^(n-r)*orientedSquare p n r (halfIndex n r i)
def squareTail (p L n:ℕ):ZMod (p^2) :=
  ∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i
theorem square_tail_reduce (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1):reduceP p (squareTail p L n)=0:=by
  unfold squareTail
  simp only [map_sum]
  calc
    _ = ∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1), originalTailTerm p n r i:=by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r≤n:=by have:=Finset.mem_range.mp hr; omega
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i≤n-r:=by have:=Finset.mem_range.mp hi; omega
      unfold squareTailTerm originalTailTerm
      rw [map_mul,oriented_square_reduce p n r (halfIndex n r i) hn (halfIndex_bound n r i hr' hi')] <;>
        simp only [map_pow,map_neg,map_one]
    _ = 0:=original_tail_zero p L n hp hn hL ho
theorem central_times_square_tail (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1) :
    ((2*n).choose n:ZMod (p^2))*squareTail p L n=0:=by
  have h:=kernel_annihilate p (squareTail p L n) (square_tail_reduce p L n hp hn hL ho)
  obtain ⟨k,hk⟩:=central_choose_dvd p n hn (by omega)
  rw [hk,Nat.cast_mul]
  calc
    _ = (k:ZMod (p^2))*((p:ZMod (p^2))*squareTail p L n):=by ring
    _ = 0:=by rw [h,mul_zero]
end N57.N21.N31
open scoped BigOperators
open Polynomial
namespace N57.N21.N28
noncomputable section
def P:Polynomial ℚ:=X+1
def Q:Polynomial ℚ:=X-1
def altCentral (a b:ℕ):ℚ:=(P^(2*a)*Q^(2*b)).coeff (a+b)
theorem middle_deriv_succ (F:Polynomial ℚ) (n:ℕ) :
    (X * F.derivative).coeff (n+1) = ((n:ℚ)+1)*F.coeff (n+1):=by
  rw [mul_comm X F.derivative, Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
  push_cast <;> ring
theorem derivative_P (n:ℕ):(P^(n+1)).derivative = C ((n:ℚ)+1)*P^n:=by
  rw [Polynomial.derivative_pow_succ]
  have hp:P.derivative = 1:=by simp [P]
  rw [hp,mul_one]
theorem derivative_Q (n:ℕ):(Q^(n+1)).derivative = C ((n:ℚ)+1)*Q^n:=by
  rw [Polynomial.derivative_pow_succ]
  have hq:Q.derivative = 1:=by simp [Q]
  rw [hq,mul_one]
theorem central_poly_relation (a b:ℕ) :
    C (2:ℚ)*X*(P^(2*a+1)*Q^(2*b+1)).derivative -
      C (2*((a:ℚ)+b+1))*(P^(2*a+1)*Q^(2*b+1)) =
    C (2*(a:ℚ)+1)*(P^(2*a)*Q^(2*(b+1))) +
      C (2*(b:ℚ)+1)*(P^(2*(a+1))*Q^(2*b)):=by
  rw [Polynomial.derivative_mul, derivative_P, derivative_Q]
  rw [show 2*(b+1)=2*b+2 by omega, show 2*(a+1)=2*a+2 by omega]
  simp only [pow_add, pow_one, Nat.cast_mul, Nat.cast_ofNat, map_add, map_mul, map_one]
  unfold P Q
  have hC:C (2:ℚ) = (2:Polynomial ℚ):=by
    first
    | exact map_natCast (Polynomial.C:ℚ →+* Polynomial ℚ) 2
    | simpa using (map_natCast (Polynomial.C:ℚ →+* Polynomial ℚ) 2)
    | rw [show (2:ℚ) = 1+1 by norm_num, map_add, map_one] <;> norm_num
  rw [hC]
  ring
theorem altCentral_step (a b:ℕ) :
    (2*(a:ℚ)+1)*altCentral a (b+1)+(2*(b:ℚ)+1)*altCentral (a+1) b = 0:=by
  have h:=congrArg (fun F:Polynomial ℚ => F.coeff (a+b+1)) (central_poly_relation a b)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul] at h
  rw [mul_assoc, Polynomial.coeff_C_mul, middle_deriv_succ] at h
  have hi:a+(b+1) = a+b+1:=by omega
  have hj:a+1+b = a+b+1:=by omega
  unfold altCentral
  rw [hi,hj]
  push_cast at h
  linear_combination -h
theorem altCentral_base (b:ℕ):altCentral 0 b = (-1:ℚ)^b*((2*b).choose b:ℚ):=by
  unfold altCentral P Q
  simp only [mul_zero, pow_zero, one_mul, zero_add]
  rw [show (X:Polynomial ℚ)-1=X+C (-1:ℚ) by simp [sub_eq_add_neg],
    Polynomial.coeff_X_add_C_pow, show 2*b-b=b by omega]
theorem altCentral_closed (a b:ℕ) :
    altCentral a b * (a.factorial:ℚ)*(b.factorial:ℚ)*((a+b).factorial:ℚ) =
      (-1:ℚ)^b*((2*a).factorial:ℚ)*((2*b).factorial:ℚ):=by
  induction a generalizing b with
  | zero =>
    rw [altCentral_base]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, one_mul, zero_mul]
    have h:=Nat.choose_mul_factorial_mul_factorial (n:=2*b) (k:=b) (by omega)
    rw [show 2*b-b=b by omega] at h
    have hq:((2*b).choose b:ℚ)*(b.factorial:ℚ)*(b.factorial:ℚ)=((2*b).factorial:ℚ):=by exact_mod_cast h
    linear_combination (-1:ℚ)^b*hq
  | succ a ih =>
    have h:=altCentral_step a b
    have h0:=ih (b+1)
    rw [Nat.factorial_succ b, show 2*(b+1)=2*b+2 by omega,
      Nat.factorial_succ (2*b+1), Nat.factorial_succ (2*b), pow_succ] at h0
    rw [Nat.factorial_succ a, show 2*(a+1)=2*a+2 by omega,
      Nat.factorial_succ (2*a+1), Nat.factorial_succ (2*a),
      show a+1+b=a+(b+1) by omega]
    push_cast at h0 ⊢
    have hb:(b:ℚ)+1 ≠ 0:=by positivity
    have hb' : 2*(b:ℚ)+1 ≠ 0:=by positivity
    apply (mul_left_cancel₀ (mul_ne_zero hb hb'))
    linear_combination ((a:ℚ)+1)*((b:ℚ)+1)*(a.factorial:ℚ)*(b.factorial:ℚ)*((a+(b+1)).factorial:ℚ)*h - ((a:ℚ)+1)*(2*(a:ℚ)+1)*h0
end
end N57.N21.N28
namespace N57.N21.N32
open Polynomial N57.N21.N28
noncomputable section
def shiftedAlt (n s:ℕ):ℚ :=
  ∑ l ∈ Finset.range (2*n+1), (-1:ℚ)^l*((2*n).choose l:ℚ)*
    (if 2*s ≤ l ∧ l ≤ 2*n-2*s then ((2*n-4*s).choose (l-2*s):ℚ) else 0)
theorem neg_power_reflect (n l:ℕ) (hl:l ≤ 2*n) :
    (-1:ℚ)^(2*n-l)=(-1:ℚ)^l:=by
  have h:(-1:ℚ)^(2*n-l)*(-1:ℚ)^l=1:=by
    rw [←pow_add, Nat.sub_add_cancel hl, pow_mul]
    norm_num
  have h2:((-1:ℚ)^l)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  calc
    _ = ((-1:ℚ)^(2*n-l)*(-1:ℚ)^l)*(-1:ℚ)^l:=by rw [mul_assoc,←pow_two,h2,mul_one]
    _ = _:=by rw [h,one_mul]
theorem shiftedAlt_eq (n s:ℕ) (hs:2*s ≤ n):shiftedAlt n s=altCentral (n-2*s) n:=by
  let m:=2*n-2*s
  have hm:n-2*s+n=m:=by dsimp [m]; omega
  have ha:2*(n-2*s)=2*n-4*s:=by omega
  unfold altCentral
  rw [hm, mul_comm, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => (Q^(2*n)).coeff ij.1 * (P^(2*(n-2*s))).coeff ij.2) m]
  have hterm (l:ℕ) (hl:l ≤ m) :
      (Q^(2*n)).coeff l * (P^(2*(n-2*s))).coeff (m-l) =
      (-1:ℚ)^l*((2*n).choose l:ℚ)*
      (if 2*s ≤ l ∧ l ≤ 2*n-2*s then ((2*n-4*s).choose (l-2*s):ℚ) else 0):=by
    have hq:Q=X+C (-1:ℚ):=by simp [Q,sub_eq_add_neg]
    have hp:P=X+C (1:ℚ):=by simp [P]
    rw [hq,hp,Polynomial.coeff_X_add_C_pow,Polynomial.coeff_X_add_C_pow,
      neg_power_reflect n l (by dsimp [m] at hl; omega),one_pow,ha]
    by_cases h:2*s ≤ l
    · rw [if_pos ⟨h,by simpa [m] using hl⟩]
      have hidx:m-l=(2*n-4*s)-(l-2*s):=by dsimp [m]; omega
      rw [hidx]
      have hc:(2*n-4*s).choose (2*n-4*s-(l-2*s))=(2*n-4*s).choose (l-2*s):=by
        first | exact Nat.choose_symm (by dsimp [m] at hl; omega) | exact (Nat.choose_symm (by dsimp [m] at hl; omega)).symm
      rw [hc]
      ring
    · have hz:2*n-4*s < m-l:=by omega
      rw [if_neg (fun hh => h hh.1),Nat.choose_eq_zero_of_lt hz,Nat.cast_zero] <;> ring
  unfold shiftedAlt
  calc
    _ = ∑ l ∈ Finset.range (m+1), (-1:ℚ)^l*((2*n).choose l:ℚ)*
        (if 2*s ≤ l ∧ l ≤ 2*n-2*s then ((2*n-4*s).choose (l-2*s):ℚ) else 0):=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by dsimp [m]; omega)
      · intro l hl hnot
        have h:¬l ≤ 2*n-2*s:=by
          intro hh
          exact hnot (Finset.mem_range.mpr (by dsimp [m]; omega))
        simp [h]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro l hl
      exact (hterm l (by have:=Finset.mem_range.mp hl; omega)).symm
theorem shiftedAlt_closed (n s:ℕ) (hs:2*s ≤ n) :
    shiftedAlt n s=(-1:ℚ)^n*((2*n).factorial:ℚ)*((2*n-4*s).factorial:ℚ)/
      ((n.factorial:ℚ)*((n-2*s).factorial:ℚ)*((2*n-2*s).factorial:ℚ)):=by
  rw [shiftedAlt_eq n s hs]
  have h:=altCentral_closed (n-2*s) n
  rw [show 2*(n-2*s)=2*n-4*s by omega, show n-2*s+n=2*n-2*s by omega] at h
  have hf (k:ℕ):(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (hf n) (hf (n-2*s))) (hf (2*n-2*s)))).2
  linear_combination h
end
end N57.N21.N32
namespace N57.N21.N32
open N57.N21.N23 N57.N21.N24 N57.N21.N25 N57.N21.N26 N57.N21.N27 N57.N21.N30
noncomputable section
theorem fall_pair (x:ℚ) (s:ℕ) :
    fall (2*x) (2*s)=4^s*fall x s*fall (x-1/2) s:=by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1)=2*s+1+1 by omega,fall_succ (2*x) (2*s+1),fall_succ (2*x) (2*s),ih,
      pow_succ,fall_succ x s,fall_succ (x-1/2) s]
    push_cast
    ring
theorem rising_neg_fall (x:ℚ) (s:ℕ):rising (-x) s=(-1:ℚ)^s*fall x s:=by
  induction s with
  | zero => simp [rising]
  | succ s ih => rw [rising_succ,ih,pow_succ,fall_succ]; ring
theorem fall_nat_factorial (n s:ℕ) (hs:s ≤ n) :
    fall (n:ℚ) s=(n.factorial:ℚ)/((n-s).factorial:ℚ) :=
  fallProd_factorial_div n s hs
theorem half_fall_factorial (n s:ℕ) (hs:s ≤ n) :
    fall ((n:ℚ)-1/2) s=((2*n).factorial:ℚ)*((n-s).factorial:ℚ)/
      (4^s*((2*n-2*s).factorial:ℚ)*(n.factorial:ℚ)):=by
  have h:=fall_pair (n:ℚ) s
  rw [show 2*(n:ℚ)=((2*n:ℕ):ℚ) by push_cast; ring,
    fall_nat_factorial (2*n) (2*s) (by omega), fall_nat_factorial n s hs] at h
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have hp:(4:ℚ)^s≠0:=pow_ne_zero _ (by norm_num)
  field_simp [hf,hp] at h ⊢
  linear_combination -h
theorem coeffD_factorial (n s:ℕ) (hs:2*s ≤ n) :
    coeffD (2*n) s=(n.factorial:ℚ)^2*((2*n-2*s).factorial:ℚ)^2 /
      ((s.factorial:ℚ)^2*((2*n-4*s).factorial:ℚ)*((n-s).factorial:ℚ)^2*((2*n).factorial:ℚ)):=by
  unfold coeffD
  rw [show ((2*n:ℕ):ℚ)/2=(n:ℚ) by push_cast; ring,fall_nat_factorial n (2*s) hs]
  rw [show 1/2-(n:ℚ)+(s:ℚ) = -(((n-s:ℕ):ℚ)-1/2) by rw [Nat.cast_sub (show s ≤ n by omega)]; ring,
    show 1/2-(n:ℚ) = -((n:ℚ)-1/2) by ring,
    rising_neg_fall, rising_neg_fall,
    half_fall_factorial (n-s) s (by omega), half_fall_factorial n s (by omega)]
  rw [show 2*(n-s)=2*n-2*s by omega,show 2*n-2*s-2*s=2*n-4*s by omega,
    show n-s-s=n-2*s by omega]
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have hp:(4:ℚ)^s≠0:=pow_ne_zero _ (by norm_num)
  have hn:(-1:ℚ)^s≠0:=pow_ne_zero _ (by norm_num)
  field_simp [hf,hp,hn] <;> ring
theorem choose_factorialQ (n k:ℕ) (hk:k ≤ n) :
    (n.choose k:ℚ)=(n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)):=by
  have h:(n.choose k:ℚ)*(k.factorial:ℚ)*((n-k).factorial:ℚ)=(n.factorial:ℚ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  apply (eq_div_iff (mul_ne_zero (hf k) (hf (n-k)))).2
  linear_combination h
def franelGammaTerm (n s:ℕ):ℚ :=
  (n.choose (2*s):ℚ)*((2*s).choose s:ℚ)*((2*n-2*s).choose (n-s):ℚ)
theorem even_basis_term (n s:ℕ) (hs:2*s ≤ n) :
    (-1:ℚ)^n*directCoeff (2*n) (2*s)*shiftedAlt n s=franelGammaTerm n s:=by
  rw [directCoeff_even (2*n) s (by omega),coeffD_factorial n s hs,shiftedAlt_closed n s hs]
  have hsign:((-1:ℚ)^n)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  calc
    _ = ((-1:ℚ)^n)^2 * franelGammaTerm n s:=by
      unfold franelGammaTerm
      rw [choose_factorialQ n (2*s) hs,choose_factorialQ (2*s) s (by omega),
        choose_factorialQ (2*n-2*s) (n-s) (by omega),show 2*s-s=s by omega,
        show 2*n-2*s-(n-s)=n-s by omega]
      field_simp [hf] <;> ring
    _ = _:=by rw [hsign,one_mul]
theorem even_W_gamma (n:ℕ) :
    (-1:ℚ)^n * (∑ l ∈ Finset.range (2*n+1), (-1:ℚ)^l*((2*n).choose l:ℚ)*W (2*n) l) =
      ∑ s ∈ Finset.range (n/2+1),franelGammaTerm n s:=by
  let H:ℕ → ℕ → ℚ:=fun j l => (-1:ℚ)^n * directCoeff (2*n) j *
    ((-1:ℚ)^l*((2*n).choose l:ℚ)*basis (2*n) j l)
  calc
    _ = ∑ l ∈ Finset.range (2*n+1), ∑ j ∈ Finset.range (2*n+1), H j l:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [W_basis (2*n) l (by have:=Finset.mem_range.mp hl; omega)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [H]
      ring
    _ = ∑ j ∈ Finset.range (2*n+1), ∑ l ∈ Finset.range (2*n+1), H j l:=Finset.sum_comm
    _ = ∑ j ∈ Finset.range (2*n+1), if j%2=0 then
          (if j/2 ≤ n/2 then franelGammaTerm n (j/2) else 0) else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ 2*n:=by have:=Finset.mem_range.mp hj; omega
      by_cases he:j%2=0
      · rw [if_pos he]
        by_cases hc:j/2 ≤ n/2
        · rw [if_pos hc]
          have h:2*(j/2) ≤ n:=by omega
          have hj2:2*(j/2)=j:=by omega
          calc
            _ = (-1:ℚ)^n * directCoeff (2*n) (2*(j/2)) * shiftedAlt n (j/2):=by
              unfold shiftedAlt
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l hl
              dsimp [H]
              rw [hj2]
              unfold basis
              rw [show 2*n-2*j=2*n-4*(j/2) by omega]
            _ = _:=even_basis_term n (j/2) h
        · rw [if_neg hc]
          apply Finset.sum_eq_zero
          intro l hl
          dsimp [H]
          rw [directCoeff_cutoff (2*n) j hj' (by omega),mul_zero,zero_mul]
      · rw [if_neg he]
        have hj2:2*(j/2)+1=j:=by omega
        have hz:=directCoeff_odd (2*n) (j/2) (by omega)
        rw [hj2] at hz
        apply Finset.sum_eq_zero
        intro l hl
        simp [H,hz]
    _ = ∑ s ∈ Finset.range (n+1), if s ≤ n/2 then franelGammaTerm n s else 0:=by
      rw [padded_even_sum (fun s:ℕ => if s ≤ n/2 then franelGammaTerm n s else 0) (2*n)]
      rw [show 2*n/2=n by omega]
    _ = _:=extend_cutoff (franelGammaTerm n) (n/2) n (by omega)
end
end N57.N21.N32
open scoped BigOperators
open scoped BigOperators
open Polynomial
namespace N57.N21.N33
noncomputable section
theorem vandermondeQ (a b m:ℕ) :
    (∑ j ∈ Finset.range (m+1), (a.choose j:ℚ)*(b.choose (m-j):ℚ)) = ((a+b).choose m:ℚ):=by
  have h:=congrArg (fun P:Polynomial ℚ => P.coeff m)
    (pow_add (X+C (1:ℚ)) a b).symm
  rw [Polynomial.coeff_mul] at h
  have hanti:=Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij:ℕ × ℕ => ((X+C (1:ℚ))^a).coeff ij.1 * ((X+C (1:ℚ))^b).coeff ij.2) m
  have h' : (∑ j ∈ Finset.range (m+1), ((X+C (1:ℚ))^a).coeff j * ((X+C (1:ℚ))^b).coeff (m-j)) =
      ((X+C (1:ℚ))^(a+b)).coeff m:=hanti.symm.trans h
  simpa only [Polynomial.coeff_X_add_C_pow, one_pow, mul_one, one_mul, mul_comm] using h'
theorem choose_fact (n k:ℕ) (hk:k ≤ n) :
    (n.choose k:ℚ)=(n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)):=by
  have h:(n.choose k:ℚ)*(k.factorial:ℚ)*((n-k).factorial:ℚ)=(n.factorial:ℚ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hf (j:ℕ):(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
  apply (eq_div_iff (mul_ne_zero (hf k) (hf (n-k)))).2
  linear_combination h
def gammaWeight (n s:ℕ):ℚ:=(n.choose (2*s):ℚ)*((2*s).choose s:ℚ)
def shiftedChoose (n s k:ℕ):ℚ:=if s ≤ k then ((n-2*s).choose (k-s):ℚ) else 0
theorem pair_term (n k s:ℕ) (hk:k ≤ n) (hs:s ≤ k) :
    (n.choose k:ℚ)*((n-k).choose s:ℚ)*(k.choose (k-s):ℚ) = gammaWeight n s * shiftedChoose n s k:=by
  unfold gammaWeight shiftedChoose
  rw [if_pos hs]
  by_cases ht:s ≤ n-k
  · have h2:2*s ≤ n:=by omega
    have h3:k-s ≤ n-2*s:=by omega
    rw [choose_fact n k hk, choose_fact (n-k) s ht, choose_fact k (k-s) (by omega),
      choose_fact n (2*s) h2, choose_fact (2*s) s (by omega), choose_fact (n-2*s) (k-s) h3,
      show k-(k-s)=s by omega, show 2*s-s=s by omega, show n-2*s-(k-s)=n-k-s by omega]
    have hf (j:ℕ):(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
    field_simp [hf] <;> ring
  · rw [Nat.choose_eq_zero_of_lt (show n-k < s by omega), Nat.cast_zero, mul_zero, zero_mul]
    by_cases h2:2*s ≤ n
    · rw [Nat.choose_eq_zero_of_lt (show n-2*s < k-s by omega),Nat.cast_zero,mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show n < 2*s by omega),Nat.cast_zero,zero_mul,zero_mul]
theorem pair_square (n k:ℕ) (hk:k ≤ n) :
    (n.choose k:ℚ)^2 = ∑ s ∈ Finset.range (n+1), gammaWeight n s * shiftedChoose n s k:=by
  have h:=vandermondeQ (n-k) k k
  rw [show n-k+k=n by omega] at h
  calc
    _ = (n.choose k:ℚ) * ∑ s ∈ Finset.range (k+1), ((n-k).choose s:ℚ)*(k.choose (k-s):ℚ):=by rw [h,pow_two]
    _ = ∑ s ∈ Finset.range (k+1), gammaWeight n s * shiftedChoose n s k:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← mul_assoc]
      exact pair_term n k s hk (by have:=Finset.mem_range.mp hs; omega)
    _ = _:=by
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro s hsn hnot
        have hs:¬s ≤ k:=by intro hh; exact hnot (Finset.mem_range.mpr (by omega))
        simp [shiftedChoose,hs]
theorem shifted_vandermonde (n s:ℕ) (hs:2*s ≤ n) :
    (∑ k ∈ Finset.range (n+1), (n.choose k:ℚ)*shiftedChoose n s k) = ((2*n-2*s).choose (n-s):ℚ):=by
  let f:ℕ → ℚ:=fun k => (n.choose k:ℚ)*shiftedChoose n s k
  have href:(∑ k ∈ Finset.range (n+1), f (n-k)) = ∑ k ∈ Finset.range (n+1), f k:=by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect f (n+1)
  change (∑ k ∈ Finset.range (n+1), f k) = _
  rw [← href]
  calc
    _ = ∑ k ∈ Finset.range (n-s+1), f (n-k):=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro k hk hnot
        have hk' : k ≤ n:=by have:=Finset.mem_range.mp hk; omega
        have hh:¬s ≤ n-k:=by intro h; exact hnot (Finset.mem_range.mpr (by omega))
        simp [f,shiftedChoose,hh]
    _ = ∑ k ∈ Finset.range (n-s+1), (n.choose k:ℚ)*((n-2*s).choose (n-s-k):ℚ):=by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n-s:=by have:=Finset.mem_range.mp hk; omega
      have hc:n.choose (n-k)=n.choose k:=by
        first | exact Nat.choose_symm (by omega) | exact (Nat.choose_symm (by omega)).symm
      simp only [f,shiftedChoose,if_pos (show s ≤ n-k by omega),hc,show n-k-s=n-s-k by omega]
    _ = _:=by
      rw [vandermondeQ, show n+(n-2*s)=2*n-2*s by omega]
theorem franel_gamma (n:ℕ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k:ℚ)^3) =
      ∑ s ∈ Finset.range (n/2+1), gammaWeight n s * ((2*n-2*s).choose (n-s):ℚ):=by
  calc
    _ = ∑ k ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1),
        gammaWeight n s * ((n.choose k:ℚ)*shiftedChoose n s k):=by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n:=by have:=Finset.mem_range.mp hk; omega
      rw [pow_succ, pair_square n k hk', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hss
      ring
    _ = ∑ s ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1),
        gammaWeight n s * ((n.choose k:ℚ)*shiftedChoose n s k):=Finset.sum_comm
    _ = ∑ s ∈ Finset.range (n+1), gammaWeight n s * ((2*n-2*s).choose (n-s):ℚ):=by
      apply Finset.sum_congr rfl
      intro s hss
      rw [← Finset.mul_sum]
      by_cases hs:2*s ≤ n
      · rw [shifted_vandermonde n s hs]
      · simp [gammaWeight,Nat.choose_eq_zero_of_lt (show n < 2*s by omega)]
    _ = _:=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro s hss hnot
        have hs:n < 2*s:=by
          by_contra hh
          exact hnot (Finset.mem_range.mpr (by omega))
        simp [gammaWeight,Nat.choose_eq_zero_of_lt hs]
end
end N57.N21.N33
namespace N57.N21.N33
open N57.N21.N23 N57.N21.N27 N57.N21.N28 N57.N21.N30
noncomputable section
theorem lower_even_original (n r i:ℕ) (hr:r ≤ n) (hi:i ≤ n-r) :
    lowerTerm (2*n) r i = originalQ n r i:=by
  rw [originalQ_eq_oriented n r i hr hi]
  unfold lowerTerm orientedQ
  rw [show ((2*n:ℕ):ℚ)/2=(n:ℚ) by push_cast; ring,
    ← Nat.cast_sub (show r ≤ 2*n by omega)] <;> rfl
theorem lower_even_zero (n r i:ℕ) (h:n < r+i):lowerTerm (2*n) r i = 0:=by
  unfold lowerTerm
  rw [show ((2*n:ℕ):ℚ)/2=(n:ℚ) by push_cast; ring]
  have hz:fall (n:ℚ) (r+i)=0:=by
    unfold fall
    exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (n:ℚ))
  simp [hz]
def evenSlot (n r j:ℕ):ℚ:=(-1:ℚ)^(r+j)*lowerByIndex (2*n) (r+j) r
theorem even_slot (n r j:ℕ) :
    evenSlot n r j = if j%2=0 then (-1:ℚ)^r*lowerTerm (2*n) r (j/2) else 0:=by
  unfold evenSlot lowerByIndex
  rw [show r+j-r=j by omega]
  by_cases h:j%2=0
  · simp only [if_pos h]
    have hj:j=2*(j/2):=by omega
    have hs:(-1:ℚ)^(r+j)=(-1:ℚ)^r:=by
      rw [pow_add]
      have he:(-1:ℚ)^j=1:=by
        calc
          _ = (-1:ℚ)^(2*(j/2)):=congrArg (fun k:ℕ => (-1:ℚ)^k) hj
          _ = 1:=by rw [pow_mul] <;> norm_num
      rw [he,mul_one]
    rw [hs]
  · simp [h]
theorem even_row (n r:ℕ) (hr:r ≤ 2*n) :
    (∑ j ∈ Finset.range (2*n-r+1), evenSlot n r j) =
      if r ≤ n then ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*originalQ n r i else 0:=by
  simp_rw [even_slot]
  rw [padded_even_sum (fun i:ℕ => (-1:ℚ)^r*lowerTerm (2*n) r i) (2*n-r)]
  by_cases h:r ≤ n
  · rw [if_pos h]
    calc
      _ = ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*lowerTerm (2*n) r i:=by
        symm
        apply Finset.sum_subset
        · exact Finset.range_mono (by omega)
        · intro i hi hnot
          have hz:n < r+i:=by
            by_contra hh
            exact hnot (Finset.mem_range.mpr (by omega))
          rw [lower_even_zero n r i hz,mul_zero]
      _ = _:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [lower_even_original n r i h (by have:=Finset.mem_range.mp hi; omega)]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [lower_even_zero n r i (by omega),mul_zero]
theorem even_W_original_rows (n:ℕ) :
    (-1:ℚ)^n * (∑ l ∈ Finset.range (2*n+1), (-1:ℚ)^l*((2*n).choose l:ℚ)*W (2*n) l) =
      ∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^(n-r)*originalQ n r i:=by
  calc
    _ = (-1:ℚ)^n * (∑ l ∈ Finset.range (2*n+1), ∑ r ∈ Finset.range (l+1), evenSlot n r (l-r)):=by
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      rw [mul_assoc,weighted_W_factorial (2*n) l (by have:=Finset.mem_range.mp hl; omega),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have he:r+(l-r)=l:=by have:=Finset.mem_range.mp hr; omega
      simp only [evenSlot,he]
    _ = (-1:ℚ)^n * (∑ r ∈ Finset.range (2*n+1), ∑ j ∈ Finset.range (2*n-r+1), evenSlot n r j):=by
      rw [triangle_diag_ring (evenSlot n) (2*n)]
    _ = (-1:ℚ)^n * (∑ r ∈ Finset.range (2*n+1), if r ≤ n then
        ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*originalQ n r i else 0):=by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      exact even_row n r (by have:=Finset.mem_range.mp hr; omega)
    _ = (-1:ℚ)^n * (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*originalQ n r i):=by
      rw [extend_cutoff (fun r => ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*originalQ n r i) n (2*n) (by omega)]
    _ = _:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [original_sign n r (by have:=Finset.mem_range.mp hr; omega),mul_assoc]
end
end N57.N21.N33
namespace N57.N21.N33
open N57.N21.N30 N57.N21.N32
theorem original_rows_franel (n:ℕ) :
    (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^(n-r)*originalQ n r i) =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℚ)^3:=by
  rw [← even_W_original_rows n, even_W_gamma n, franel_gamma n] <;> rfl
end N57.N21.N33
namespace N57.N21.N33
open Polynomial N57.N21.N30
noncomputable section
def trinomialZ (m:ℕ):ℤ:=((X^2+X+1:Polynomial ℤ)^m).coeff m
theorem evenBinCoeff (m j:ℕ):((X^2+1:Polynomial ℤ)^m).coeff j =
    if j%2=0 then (m.choose (j/2):ℤ) else 0:=by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have ht (i:ℕ):(((X^2:Polynomial ℤ)^i * 1^(m-i)) * (m.choose i:Polynomial ℤ)).coeff j =
      if 2*i=j then (m.choose i:ℤ) else 0:=by
    rw [one_pow,mul_one,←pow_mul,←Polynomial.C_eq_natCast,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow]
    by_cases h:2*i=j
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [ht]
  by_cases he:j%2=0
  · rw [if_pos he]
    by_cases hj:j/2 ≤ m
    · rw [Finset.sum_eq_single (j/2)]
      · rw [if_pos (show 2*(j/2)=j by omega)]
      · intro i hi hne
        rw [if_neg (show 2*i≠j by omega)]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [Nat.choose_eq_zero_of_lt (show m < j/2 by omega),Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [if_neg (show 2*i≠j by omega)]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (show 2*i≠j by omega)]
theorem trinomial_expansion (m:ℕ):trinomialZ m =
    ∑ i ∈ Finset.range (m/2+1), (m.choose (2*i):ℤ)*((2*i).choose i:ℤ):=by
  unfold trinomialZ
  rw [show (X^2+X+1:Polynomial ℤ) = (X^2+1)+X by ring,add_pow,Polynomial.finsetSum_coeff]
  have ht (j:ℕ) (hj:j ≤ m) :
      ((((X^2+1:Polynomial ℤ)^j)*X^(m-j))*(m.choose j:Polynomial ℤ)).coeff m =
        if j%2=0 then (m.choose (2*(j/2)):ℤ)*((2*(j/2)).choose (j/2):ℤ) else 0:=by
    rw [←Polynomial.C_eq_natCast,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X_pow',
      if_pos (show m-j ≤ m by omega),show m-(m-j)=j by omega,evenBinCoeff]
    by_cases he:j%2=0
    · simp only [if_pos he]
      rw [show 2*(j/2)=j by omega] <;> ring
    · simp [he]
  calc
    _ = ∑ j ∈ Finset.range (m+1), if j%2=0 then
          (m.choose (2*(j/2)):ℤ)*((2*(j/2)).choose (j/2):ℤ) else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      exact ht j (by have:=Finset.mem_range.mp hj; omega)
    _ = _:=padded_even_sum (fun i:ℕ => (m.choose (2*i):ℤ)*((2*i).choose i:ℤ)) m
theorem choose_chainQ (m l u:ℕ) (hl:l ≤ m) (hu:u ≤ l) :
    (m.choose l:ℚ)*(l.choose u:ℚ) = (m.choose u:ℚ)*((m-u).choose (l-u):ℚ):=by
  have hfact (n k:ℕ) (hk:k ≤ n):(n.choose k:ℚ)=
      (n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)):=by
    have h:(n.choose k:ℚ)*(k.factorial:ℚ)*((n-k).factorial:ℚ)=(n.factorial:ℚ):=by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
    apply (eq_div_iff (mul_ne_zero (hf k) (hf (n-k)))).2
    linear_combination h
  rw [hfact m l hl,hfact l u hu,hfact m u (by omega),hfact (m-u) (l-u) (by omega),
    show m-u-(l-u)=m-l by omega]
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hf] <;> ring
def BQ (m i:ℕ):ℚ:=(m.choose (2*i):ℚ)*((2*i).choose i:ℚ)
theorem convolution_term (m l i j:ℕ) (hl:l ≤ m) (hi:2*i ≤ l) (hj:2*j ≤ m-l) :
    (m.choose l:ℚ)^2 * BQ l i * BQ (m-l) j =
      BQ m i * BQ m j * ((m-2*i).choose (l-2*i):ℚ)*((m-2*j).choose (m-l-2*j):ℚ):=by
  have hsym:m.choose (m-l)=m.choose l:=by
    first | exact Nat.choose_symm hl | exact (Nat.choose_symm hl).symm
  have h1:=choose_chainQ m l (2*i) hl hi
  have h2:=choose_chainQ m (m-l) (2*j) (by omega) hj
  rw [hsym] at h2
  unfold BQ
  calc
    _ = ((m.choose l:ℚ)*(l.choose (2*i):ℚ))*((m.choose l:ℚ)*((m-l).choose (2*j):ℚ))*
      ((2*i).choose i:ℚ)*((2*j).choose j:ℚ):=by ring
    _ = _:=by rw [h1,h2]; ring
end
end N57.N21.N33
namespace N57.N21.N34
open N57.N21.N30 N57.N21.N33
noncomputable section
theorem convolution_row_factor (n r i:ℕ) (hr:r ≤ n) (hi:i ≤ n-r) :
    (4:ℚ)^r * ((2*n).choose (2*n-r):ℚ) * BQ (2*n-r) i * BQ (2*n-r) (n-r-i) =
      ((2*n).choose n:ℚ) * originalQ n r i:=by
  unfold BQ originalQ
  rw [choose_fact (2*n) (2*n-r) (by omega), choose_fact (2*n-r) (2*i) (by omega),
    choose_fact (2*i) i (by omega), choose_fact (2*n-r) (2*(n-r-i)) (by omega),
    choose_fact (2*(n-r-i)) (n-r-i) (by omega), choose_fact (2*n) n (by omega)]
  rw [show 2*n-(2*n-r)=r by omega, show 2*i-i=i by omega,
    show 2*(n-r-i)-(n-r-i)=n-r-i by omega,
    show 2*n-r-2*(n-r-i)=r+2*i by omega, show 2*n-n=n by omega]
  have hf (k:ℕ):(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hf] <;> ring
theorem convolution_row_weight (n r i:ℕ) (hr:r ≤ n) (hi:i ≤ n-r) :
    ((2*n).choose (2*n-r):ℚ) * BQ (2*n-r) i * BQ (2*n-r) (n-r-i) / (-4:ℚ)^(2*n-r) =
      ((2*n).choose n:ℚ) / (-16:ℚ)^n * ((-1:ℚ)^(n-r)*originalQ n r i):=by
  have h:=convolution_row_factor n r i hr hi
  have hsign:(-1:ℚ)^(n-r)*(-4:ℚ)^(2*n-r)*(4:ℚ)^r = (-16:ℚ)^n:=by
    rw [show 2*n-r=n+(n-r) by omega, pow_add]
    have ha:(-1:ℚ)^(n-r)*(-4:ℚ)^(n-r)=4^(n-r):=by rw [← mul_pow]; norm_num
    calc
      _ = (-4:ℚ)^n*((-1:ℚ)^(n-r)*(-4:ℚ)^(n-r))*(4:ℚ)^r:=by ring
      _ = _:=by rw [ha, mul_assoc, ←pow_add, show n-r+r=n by omega, ←mul_pow]; norm_num
  have h4:(4:ℚ)^r ≠ 0:=pow_ne_zero _ (by norm_num)
  have h16:(-16:ℚ)^n ≠ 0:=pow_ne_zero _ (by norm_num)
  have hneg:(-4:ℚ)^(2*n-r) ≠ 0:=pow_ne_zero _ (by norm_num)
  field_simp [h4,h16,hneg]
  calc
    _ = ((2*n).choose (2*n-r):ℚ)*BQ (2*n-r) i*BQ (2*n-r) (n-r-i)*
        ((-1:ℚ)^(n-r)*(-4:ℚ)^(2*n-r)*(4:ℚ)^r):=by rw [hsign] <;> ring
    _ = _:=by
      calc
        _ = ((4:ℚ)^r*((2*n).choose (2*n-r):ℚ)*BQ (2*n-r) i*BQ (2*n-r) (n-r-i))*
            ((-1:ℚ)^(n-r)*(-4:ℚ)^(2*n-r)):=by ring
        _ = _:=by rw [h]; ring
end
end N57.N21.N34
namespace N57.N21.N35
open N57.N21.N28 N57.N21.N29 N57.N21.N30 N57.N21.N31 N57.N21.N33
noncomputable section
theorem nested_integer_transfer {R:Type*} [CommRing R] (a d:ℕ → ℕ → ℤ)
    (v:ℕ → ℕ → R) (m:ℕ → ℕ) (n:ℕ) (b:ℤ)
    (hd:∀ i < n, ∀ j < m i, d i j ≠ 0)
    (hv:∀ i < n, ∀ j < m i, (d i j:R)*v i j=1)
    (hQ:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ))=(b:ℚ)) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:R)*v i j)=(b:R):=by
  let A:ℕ → ℕ → ℤ:=fun i j => if i=n then -b else a i j
  let D:ℕ → ℕ → ℤ:=fun i j => if i=n then 1 else d i j
  let V:ℕ → ℕ → R:=fun i j => if i=n then 1 else v i j
  let M:ℕ → ℕ:=fun i => if i=n then 1 else m i
  have hD (i:ℕ) (hi:i<n+1) (j:ℕ) (hj:j<M i):D i j≠0:=by
    by_cases h:i=n
    · simp [D,h]
    · simp only [M,if_neg h] at hj
      simpa [D,h] using hd i (by omega) j hj
  have hV (i:ℕ) (hi:i<n+1) (j:ℕ) (hj:j<M i):(D i j:R)*V i j=1:=by
    by_cases h:i=n
    · simp [D,V,h]
    · simp only [M,if_neg h] at hj
      simpa [D,V,h] using hv i (by omega) j hj
  have hqrow:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (M i), (A i j:ℚ)/(D i j:ℚ)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ):=by
    apply Finset.sum_congr rfl
    intro i hi
    have h:i≠n:=by have:=Finset.mem_range.mp hi; omega
    simp [A,D,M,h]
  have hzero:(∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (M i), (A i j:ℚ)/(D i j:ℚ))=0:=by
    rw [Finset.sum_range_succ,hqrow,hQ]
    simp [A,D,M]
  have hz:=nested_zero_transfer A D V M (n+1) hD hV hzero
  have hrrow:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (M i), (A i j:R)*V i j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:R)*v i j:=by
    apply Finset.sum_congr rfl
    intro i hi
    have h:i≠n:=by have:=Finset.mem_range.mp hi; omega
    simp [A,V,M,h]
  rw [Finset.sum_range_succ,hrrow] at hz
  simp [A,V,M] at hz
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz)
theorem fraction_transfer {R:Type*} [CommRing R] (a b d e:ℤ) (v w:R)
    (hd:d≠0) (he:e≠0) (hv:(d:R)*v=1) (hw:(e:R)*w=1)
    (h:(a:ℚ)/(d:ℚ)=(b:ℚ)/(e:ℚ)):(a:R)*v=(b:R)*w:=by
  have hq:(a:ℚ)*(e:ℚ)=(b:ℚ)*(d:ℚ):=(div_eq_div_iff (by exact_mod_cast hd) (by exact_mod_cast he)).mp h
  have hz:a*e=b*d:=by exact_mod_cast hq
  have hr:(a:R)*(e:R)=(b:R)*(d:R):=by
    simpa only [Int.cast_mul] using congrArg (fun z:ℤ => (z:R)) hz
  calc
    _ = ((a:R)*(e:R))*v*w:=by calc
      _ = (a:R)*v*((e:R)*w):=by rw [hw,mul_one]
      _ = _:=by ring
    _ = _:=by rw [hr]; calc
      _ = (b:R)*w*((d:R)*v):=by ring
      _ = _:=by rw [hv,mul_one]
def rowNum (n r i:ℕ):ℤ :=
  let j:=halfIndex n r i
  (-1:ℤ)^(n-r)*4^r*fallR (n:ℤ) (r+j)^2*fallR ((2*n-r:ℕ):ℤ) (2*j)
def rowDen (n r i:ℕ):ℤ :=
  let j:=halfIndex n r i
  (r.factorial:ℤ)*((r+2*j).factorial:ℤ)*(j.factorial:ℤ)^2
theorem rowDen_ne (n r i:ℕ):rowDen n r i≠0:=by
  unfold rowDen
  positivity
theorem rowDen_square_unit (p n r i:ℕ) [Fact p.Prime] (hn:n<p) (hr:r ≤ n) (hi:i ≤ n-r) :
    IsUnit (rowDen n r i:ZMod (p^2)):=by
  have hb:=halfIndex_bound n r i hr hi
  unfold rowDen
  push_cast
  exact ((factorial_square_unit p r (by omega)).mul
    (factorial_square_unit p (r+2*halfIndex n r i) (by omega))).mul
      ((factorial_square_unit p (halfIndex n r i) (by omega)).pow 2)
theorem rowQ_fraction (n r i:ℕ) (hr:r ≤ n) (hi:i ≤ n-r) :
    (-1:ℚ)^(n-r)*originalQ n r i=(rowNum n r i:ℚ)/(rowDen n r i:ℚ):=by
  rw [originalQ_half n r i hr hi]
  unfold rowNum rowDen orientedQ fallProd fallR
  push_cast <;> ring
theorem rowSquare_fraction (p n r i:ℕ):squareTailTerm p n r i =
    (rowNum n r i:ZMod (p^2))*(rowDen n r i:ZMod (p^2))⁻¹:=by
  unfold rowNum rowDen squareTailTerm orientedSquare fallR
  push_cast <;> ring
def franelZ (n:ℕ):ℤ := ∑ k ∈ Finset.range (n+1), (n.choose k:ℤ)^3
theorem full_square_rows (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i) =
      (franelZ n:ZMod (p^2)):=by
  have hQ:(∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
      (rowNum n r i:ℚ)/(rowDen n r i:ℚ))=(franelZ n:ℚ):=by
    calc
      _ = ∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^(n-r)*originalQ n r i:=by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_range.mp hr
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact (rowQ_fraction n r i (by omega) (by omega)).symm
      _ = _:=by rw [original_rows_franel]; simp [franelZ]
  have h:=nested_integer_transfer (R:=ZMod (p^2)) (rowNum n) (rowDen n)
    (fun r i => (rowDen n r i:ZMod (p^2))⁻¹) (fun r => n-r+1) (n+1) (franelZ n)
    (fun r hr i hi => rowDen_ne n r i)
    (fun r hr i hi => ZMod.mul_inv_of_unit _ (rowDen_square_unit p n r i hn (by omega) (by omega))) hQ
  simpa only [←rowSquare_fraction] using h
theorem truncated_square_rows (p n:ℕ) [Fact p.Prime] (hp:2<p) (hodd:p%2=1) (hn:n<p) :
    ((2*n).choose n:ZMod (p^2)) * (∑ r ∈ Finset.range (n+1),
      if 2*n-r<p then ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i else 0) =
    ((2*n).choose n:ZMod (p^2))*(franelZ n:ZMod (p^2)):=by
  let f:ℕ → ZMod (p^2):=fun r => ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i
  have hfull:(∑ r ∈ Finset.range (n+1), f r)=(franelZ n:ZMod (p^2)):=full_square_rows p n hn
  by_cases h:2*n<p
  · have hh (r:ℕ):2*n-r<p:=by omega
    simp only [if_pos (hh _)]
    rw [full_square_rows p n hn]
  · let L:=2*n-p
    have hL:2*n=p+L:=by dsimp [L]; omega
    have hLn:L ≤ n:=by omega
    have ho:L%2=1:=by omega
    have hc:=central_times_square_tail p L n hp hn hL ho
    have hsplit:(∑ r ∈ Finset.range (n+1), f r) =
        (∑ r ∈ Finset.range (n+1), if 2*n-r<p then f r else 0) +
        (∑ r ∈ Finset.range (n+1), if r ≤ L then f r else 0):=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hh:r ≤ L
      · rw [if_pos hh,if_neg (show ¬2*n-r<p by omega),zero_add]
      · rw [if_neg hh,if_pos (show 2*n-r<p by omega),add_zero]
    rw [extend_cutoff f L n hLn] at hsplit
    change (∑ r ∈ Finset.range (n+1), f r) = _ + squareTail p L n at hsplit
    rw [←hfull,hsplit,mul_add,hc,add_zero]
end
end N57.N21.N35
namespace N57.N21.N35
open N57.N21.N30 N57.N21.N31 N57.N21.N33 N57.N21.N34
noncomputable section
def BZ (m i:ℕ):ℤ:=(m.choose (2*i):ℤ)*((2*i).choose i:ℤ)
theorem weighted_term_square (p n r i:ℕ) [Fact p.Prime] (hp:4<p) (hn:n<p)
    (hr:r ≤ n) (hi:i ≤ n-r) :
    ((2*n).choose (2*n-r):ZMod (p^2))*(BZ (2*n-r) i:ZMod (p^2))*(BZ (2*n-r) (n-r-i):ZMod (p^2))*
      ((-4:ZMod (p^2))^(2*n-r))⁻¹ =
    ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*squareTailTerm p n r i:=by
  let a:ℤ:=((2*n).choose (2*n-r):ℤ)*BZ (2*n-r) i*BZ (2*n-r) (n-r-i)
  let d:ℤ:=(-4:ℤ)^(2*n-r)
  let b:ℤ:=((2*n).choose n:ℤ)*rowNum n r i
  let e:ℤ:=(-16:ℤ)^n*rowDen n r i
  have hd:d≠0:=by dsimp [d]; exact pow_ne_zero _ (by norm_num)
  have he:e≠0:=by dsimp [e]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (rowDen_ne n r i)
  have h4:IsUnit (4:ZMod (p^2)):=by simpa using small_square_unit p 4 hp (by decide)
  have hneg4:IsUnit (-4:ZMod (p^2)):=by simpa using h4.neg
  have hneg16:IsUnit (-16:ZMod (p^2)):=by
    convert (h4.pow 2).neg using 1 <;> ring
  have h1:=ZMod.mul_inv_of_unit ((-4:ZMod (p^2))^(2*n-r)) (hneg4.pow _)
  have h2:=ZMod.mul_inv_of_unit ((-16:ZMod (p^2))^n) (hneg16.pow _)
  have h3:=ZMod.mul_inv_of_unit (rowDen n r i:ZMod (p^2)) (rowDen_square_unit p n r i hn hr hi)
  have hq:(a:ℚ)/(d:ℚ)=(b:ℚ)/(e:ℚ):=by
    dsimp [a,b,d,e,BZ]
    push_cast
    change ((2*n).choose (2*n-r):ℚ)*BQ (2*n-r) i*BQ (2*n-r) (n-r-i)/(-4:ℚ)^(2*n-r)=_
    rw [convolution_row_weight n r i hr hi,rowQ_fraction n r i hr hi]
    ring
  have hv:(d:ZMod (p^2))*((-4:ZMod (p^2))^(2*n-r))⁻¹=1:=by
    simpa [d] using h1
  have hw:(e:ZMod (p^2))*(((-16:ZMod (p^2))^n)⁻¹*(rowDen n r i:ZMod (p^2))⁻¹)=1:=by
    dsimp [e]
    push_cast
    calc
      _ = (((-16:ZMod (p^2))^n)*((-16:ZMod (p^2))^n)⁻¹)*((rowDen n r i:ZMod (p^2))*(rowDen n r i:ZMod (p^2))⁻¹):=by ring
      _ = 1:=by rw [h2,h3,one_mul]
  have h:=fraction_transfer a b d e _ _ hd he hv hw hq
  rw [rowSquare_fraction]
  simpa [a,b,mul_assoc,mul_left_comm,mul_comm] using h
end
end N57.N21.N35
namespace N57.N21.N35
open N57.N21.N30 N57.N21.N33
noncomputable section
theorem range_shift_guard {R:Type*} [AddCommMonoid R] (f:ℕ → R) (a b:ℕ) :
    (∑ l ∈ Finset.range (a+b+1), if a ≤ l then f (l-a) else 0) = ∑ t ∈ Finset.range (b+1), f t:=by
  induction b with
  | zero =>
    simp only [Nat.add_zero,zero_add,Finset.sum_range_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro l hl hne
      rw [if_neg (show ¬a ≤ l by have:=Finset.mem_range.mp hl; omega)]
    · intro ha
      exact (ha (Finset.mem_range.mpr (by omega))).elim
  | succ b ih =>
    rw [show a+(b+1)+1=(a+b+1)+1 by omega,
      Finset.sum_range_succ (f:=fun l => if a ≤ l then f (l-a) else 0),ih,
      if_pos (show a ≤ a+b+1 by omega),show a+b+1-a=b+1 by omega,
      Finset.sum_range_succ (f:=f) (b+1)]
theorem BQ_zero (m i:ℕ) (h:m<2*i):BQ m i=0:=by
  unfold BQ
  rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
theorem trinomial_padded (m l:ℕ) (hl:l ≤ m) :
    (trinomialZ l:ℚ)=∑ i ∈ Finset.range (m+1), BQ l i:=by
  rw [trinomial_expansion]
  push_cast
  change (∑ i ∈ Finset.range (l/2+1), BQ l i)=_
  symm
  calc
    _ = ∑ i ∈ Finset.range (m+1), if i ≤ l/2 then BQ l i else 0:=by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h:i ≤ l/2
      · rw [if_pos h]
      · rw [if_neg h,BQ_zero l i (by omega)]
    _ = _:=extend_cutoff (BQ l) (l/2) m (by omega)
theorem convolution_pair_eval (m i j:ℕ) :
    (∑ l ∈ Finset.range (m+1), (m.choose l:ℚ)^2*BQ l i*BQ (m-l) j) =
      if 2*i+2*j ≤ m then BQ m i*BQ m j*((2*m-2*i-2*j).choose m:ℚ) else 0:=by
  by_cases h:2*i+2*j ≤ m
  · rw [if_pos h]
    let f:ℕ → ℚ:=fun t => if t ≤ m-2*i-2*j then
      ((m-2*i).choose t:ℚ)*((m-2*j).choose (m-2*i-2*j-t):ℚ) else 0
    calc
      _ = BQ m i*BQ m j*∑ l ∈ Finset.range (m+1), if 2*i ≤ l then f (l-2*i) else 0:=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        have hl' := Finset.mem_range.mp hl
        by_cases h1:2*i ≤ l
        · rw [if_pos h1]
          by_cases h2:2*j ≤ m-l
          · rw [convolution_term m l i j (by omega) h1 h2]
            simp only [f,if_pos (show l-2*i ≤ m-2*i-2*j by omega),show m-2*i-2*j-(l-2*i)=m-l-2*j by omega]
            ring
          · rw [BQ_zero (m-l) j (by omega)]
            simp [f,show ¬l-2*i ≤ m-2*i-2*j by omega]
        · rw [if_neg h1,BQ_zero l i (by omega)]
          ring
      _ = BQ m i*BQ m j*∑ t ∈ Finset.range (m-2*i+1), f t:=by
        have hs:=range_shift_guard f (2*i) (m-2*i)
        rw [show 2*i+(m-2*i)+1=m+1 by omega] at hs
        rw [hs]
      _ = _:=by
        have hv:=extend_cutoff (fun t => ((m-2*i).choose t:ℚ)*((m-2*j).choose (m-2*i-2*j-t):ℚ)) (m-2*i-2*j) (m-2*i) (by omega)
        change (∑ t ∈ Finset.range (m-2*i+1), f t)=_ at hv
        rw [hv,vandermondeQ]
        have ht:m-2*i+(m-2*j)=2*m-2*i-2*j:=by omega
        rw [ht]
        have hh:(2*m-2*i-2*j).choose (m-2*i-2*j)=(2*m-2*i-2*j).choose m:=by
          have hx:m-2*i-2*j ≤ 2*m-2*i-2*j:=by omega
          have hh:=Nat.choose_symm hx
          rw [show 2*m-2*i-2*j-(m-2*i-2*j)=m by omega] at hh
          first | exact hh | exact hh.symm
        rw [hh]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l hl
    have hl' := Finset.mem_range.mp hl
    by_cases h1:2*i ≤ l
    · rw [BQ_zero (m-l) j (by omega),mul_zero]
    · rw [BQ_zero l i (by omega),mul_zero,zero_mul]
def convolutionQ (m:ℕ):ℚ := ∑ l ∈ Finset.range (m+1), (m.choose l:ℚ)^2*(trinomialZ l:ℚ)*(trinomialZ (m-l):ℚ)
theorem convolution_expansion (m:ℕ):convolutionQ m =
    ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then
      ((2*m-2*k).choose m:ℚ)*∑ i ∈ Finset.range (k+1), BQ m i*BQ m (k-i) else 0:=by
  let f:ℕ → ℕ → ℕ → ℚ:=fun l i j => (m.choose l:ℚ)^2*BQ l i*BQ (m-l) j
  let g:ℕ → ℕ → ℚ:=fun i j => if 2*i+2*j ≤ m then BQ m i*BQ m j*((2*m-2*i-2*j).choose m:ℚ) else 0
  unfold convolutionQ
  calc
    _ = ∑ l ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), f l i j:=by
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := Finset.mem_range.mp hl
      rw [trinomial_padded m l (by omega),trinomial_padded m (m-l) (by omega)]
      simp only [f, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (m+1), f l i j:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), g i j:=by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact convolution_pair_eval m i j
    _ = ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m-i+1), g i j:=by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      calc
        _ = ∑ j ∈ Finset.range (m+1), if j ≤ m-i then g i j else 0:=by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases h:j ≤ m-i
          · rw [if_pos h]
          · simp [g,h,show ¬2*i+2*j ≤ m by omega]
        _ = _:=extend_cutoff (g i) (m-i) m (by omega)
    _ = _:=by
      rw [triangle_diag_ring g m]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h:2*k ≤ m
      · rw [if_pos h,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [g,if_pos (show 2*i+2*(k-i) ≤ m by omega),show 2*m-2*i-2*(k-i)=2*m-2*k by omega]
        ring
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [g,show ¬2*i+2*(k-i) ≤ m by omega]
end
end N57.N21.N35
namespace N57.N21.N35
open N57.N21.N30 N57.N21.N33
noncomputable section
theorem cutoff_reindex {R:Type*} [CommRing R] (q:ℕ) (f:ℕ → ℕ → R) :
    (∑ m ∈ Finset.range (q+1), ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then f (m-k) (m-2*k) else 0) =
      ∑ n ∈ Finset.range (q+1), ∑ r ∈ Finset.range (n+1), if 2*n-r<q+1 then f n r else 0:=by
  let g:ℕ → ℕ → R:=fun n k => if k ≤ n then f n (n-k) else 0
  calc
    _ = ∑ m ∈ Finset.range (q+1), ∑ n ∈ Finset.range (m+1), g n (m-n):=by
      apply Finset.sum_congr rfl
      intro m hm
      calc
        _ = ∑ k ∈ Finset.range (m+1), g (m-k) (m-(m-k)):=by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have h:m-(m-k)=k:=by omega
          rw [h]
          by_cases hh:2*k ≤ m
          · simp [g,hh,show k ≤ m-k by omega,show m-k-k=m-2*k by omega]
          · simp [g,hh,show ¬k ≤ m-k by omega]
        _ = _:=by simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun n:ℕ => g n (m-n)) (m+1))
    _ = ∑ n ∈ Finset.range (q+1), ∑ k ∈ Finset.range (q-n+1), g n k :=
      (triangle_diag_ring g q).symm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      calc
        _ = ∑ k ∈ Finset.range (q+1), if k ≤ q-n then g n k else 0 :=
          (extend_cutoff (g n) (q-n) q (by omega)).symm
        _ = ∑ k ∈ Finset.range (q+1), if k ≤ n then (if k ≤ q-n then f n (n-k) else 0) else 0:=by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases h:k ≤ n <;> by_cases h' : k ≤ q-n <;> simp [g,h,h']
        _ = ∑ k ∈ Finset.range (n+1), if k ≤ q-n then f n (n-k) else 0 :=
          extend_cutoff (fun k => if k ≤ q-n then f n (n-k) else 0) n q (by omega)
        _ = ∑ k ∈ Finset.range (n+1), if 2*n-(n-k)<q+1 then f n (n-k) else 0:=by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have he:(k ≤ q-n) ↔ 2*n-(n-k)<q+1:=by omega
          simp only [he]
        _ = _:=by simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun r:ℕ => if 2*n-r<q+1 then f n r else 0) (n+1))
def BInt (m i:ℕ):ℤ:=(m.choose (2*i):ℤ)*((2*i).choose i:ℤ)
def convolutionZ (m:ℕ):ℤ := ∑ l ∈ Finset.range (m+1), (m.choose l:ℤ)^2*trinomialZ l*trinomialZ (m-l)
theorem convolution_expansionZ (m:ℕ):convolutionZ m =
    ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then
      ((2*m-2*k).choose m:ℤ)*∑ i ∈ Finset.range (k+1), BInt m i*BInt m (k-i) else 0:=by
  have h:=convolution_expansion m
  unfold convolutionQ BQ at h
  have hc (k:ℕ):((if 2*k ≤ m then ((2*m-2*k).choose m:ℤ)*∑ i ∈ Finset.range (k+1), BInt m i*BInt m (k-i) else 0:ℤ):ℚ) =
      if 2*k ≤ m then ((2*m-2*k).choose m:ℚ)*∑ i ∈ Finset.range (k+1), BQ m i*BQ m (k-i) else 0:=by
    by_cases hh:2*k ≤ m <;> simp [hh,BInt,BQ]
  apply (Int.cast_injective (α:=ℚ))
  simpa only [convolutionZ,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,hc,BQ] using h
end
end N57.N21.N35
namespace N57.N21.N35
open N57.N21.N30 N57.N21.N31 N57.N21.N33
noncomputable section
theorem trinomial_franel_reduction (p:ℕ) [Fact p.Prime] (hp:4<p) (hodd:p%2=1) :
    (∑ m ∈ Finset.range p, (convolutionZ m:ZMod (p^2))*((-4:ZMod (p^2))^m)⁻¹) =
    ∑ n ∈ Finset.range p, ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*(franelZ n:ZMod (p^2)):=by
  let f:ℕ → ℕ → ZMod (p^2):=fun n r =>
    ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i
  have hcast (m:ℕ):(convolutionZ m:ZMod (p^2)) = ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then
      ((2*m-2*k).choose m:ZMod (p^2))*∑ i ∈ Finset.range (k+1), (BZ m i:ZMod (p^2))*(BZ m (k-i):ZMod (p^2)) else 0:=by
    rw [convolution_expansionZ]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h:2*k ≤ m <;> simp [h,BInt,BZ]
  calc
    _ = ∑ m ∈ Finset.range p, ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then f (m-k) (m-2*k) else 0:=by
      apply Finset.sum_congr rfl
      intro m hm
      have hm' := Finset.mem_range.mp hm
      rw [hcast m,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h:2*k ≤ m
      · rw [if_pos h,if_pos h]
        dsimp [f]
        rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
        have he:m-k-(m-2*k)=k:=by omega
        rw [he]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hh:=weighted_term_square p (m-k) (m-2*k) i hp (by omega) (by omega) (by omega)
        rw [show 2*(m-k)-(m-2*k)=m by omega,he,show 2*(m-k)=2*m-2*k by omega] at hh
        simpa only [mul_assoc,show 2*m-2*k=2*(m-k) by omega] using hh
      · simp [h]
    _ = ∑ n ∈ Finset.range p, ∑ r ∈ Finset.range (n+1), if 2*n-r<p then f n r else 0:=by
      have h:=cutoff_reindex (p-1) f
      rw [show p-1+1=p by omega] at h
      exact h
    _ = _:=by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      calc
        _ = ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*
            ∑ r ∈ Finset.range (n+1), if 2*n-r<p then ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i else 0:=by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          by_cases h:2*n-r<p <;> simp [f,h]
        _ = _:=by
          have h:=truncated_square_rows p n (by omega) hodd hn'
          linear_combination ((-16:ZMod (p^2))^n)⁻¹*h
end
end N57.N21.N35
namespace N57.N21.N37
open N57.N21.N35
noncomputable section
theorem registered_reduction (p:ℕ) [Fact p.Prime] (hp:4<p) (hodd:p%2=1) :
    OMA.S_oeis_a329475.S p =
      ∑ n ∈ Finset.range p, ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*(franelZ n:ZMod (p^2)):=by
  change (∑ m ∈ Finset.range p, (convolutionZ m:ZMod (p^2))*((-4:ZMod (p^2))^m)⁻¹)=_
  exact trinomial_franel_reduction p hp hodd
end
end N57.N21.N37
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open Polynomial
namespace N57.N36
noncomputable section
def rowSum (H:ℕ → ℕ → ℚ) (n:ℕ):ℚ := ∑ k ∈ Finset.range (n+1), H n k
def polyC (N k:ℚ):ℚ := -14*N^3+27*N^2*k+10*N^2-18*N*k^2-15*N*k+4*k^3+6*k^2
def fluxC (N k t:ℚ):ℚ:=k^3*polyC N k*t/(N^3*(N-1))
def fluxG (N k t:ℚ):ℚ := -3*(3*N-1)*k^3*t/((N+2*k)*(N+2*k-1))
theorem cube_certificate (N k t:ℚ) (hN:1 < N) (hk:0 ≤ k) :
    N^2*t-(7*N^2-7*N+2)*((N-k)^3/N^3*t)-8*(N-1)^2*((N-k)^3*(N-1-k)^3/(N^3*(N-1)^3)*t) =
      fluxC N (k+1) ((N-k)^3/(k+1)^3*t)-fluxC N k t:=by
  unfold fluxC polyC
  have hn:N ≠ 0:=by linarith
  have hn1:N-1 ≠ 0:=by linarith
  have hk1:k+1 ≠ 0:=by linarith
  field_simp [hn,hn1,hk1] <;> ring
theorem guo_certificate (N k t:ℚ) (hN:1 < N) (hk:0 ≤ k) :
    N^2*t-(7*N^2-7*N+2)*(-(N-k)/(4*(N+2*k))*t)-8*(N-1)^2*((N-k)*(N-1-k)/(16*(N+2*k)*(N-1+2*k))*t) =
      fluxG N (k+1) (-(N+2*k+2)*(N+2*k+1)*(N-k)/(4*(k+1)^3)*t)-fluxG N k t:=by
  unfold fluxG
  have h1:N+2*k ≠ 0:=by linarith
  have h2:N+2*k-1 ≠ 0:=by linarith
  have h3:N-1+2*k ≠ 0:=by linarith
  have h4:N+2*(k+1) ≠ 0:=by linarith
  have h5:N+2*(k+1)-1 ≠ 0:=by linarith
  have h6:k+1 ≠ 0:=by linarith
  field_simp [h1,h2,h3,h4,h5,h6] <;> ring
theorem padded_row_sum (H:ℕ → ℕ → ℚ) (hz:∀ n k, n < k → H n k=0) (n m:ℕ) (h:n ≤ m) :
    (∑ k ∈ Finset.range (m+1), H n k)=rowSum H n:=by
  unfold rowSum
  symm
  apply Finset.sum_subset
  · exact Finset.range_mono (by omega)
  · intro k hk hnot
    apply hz
    have hnk:¬ k<n+1:=fun h => hnot (Finset.mem_range.mpr h)
    omega
theorem recurrence_from_flux (H:ℕ → ℕ → ℚ) (hz:∀ n k, n < k → H n k=0)
    (n:ℕ) (G:ℕ → ℚ) (h0:G 0=0) (he:G (n+3)=0)
    (hpt:∀ k < n+3, ((n:ℚ)+2)^2*H (n+2) k-(7*((n:ℚ)+2)^2-7*((n:ℚ)+2)+2)*H (n+1) k-8*((n:ℚ)+1)^2*H n k=G (k+1)-G k) :
    ((n:ℚ)+2)^2*rowSum H (n+2)=(7*((n:ℚ)+2)^2-7*((n:ℚ)+2)+2)*rowSum H (n+1)+8*((n:ℚ)+1)^2*rowSum H n:=by
  have ht (m:ℕ):(∑ k ∈ Finset.range m,(G (k+1)-G k))=G m-G 0:=by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  have hs:=calc
    (∑ k ∈ Finset.range (n+3), (((n:ℚ)+2)^2*H (n+2) k-(7*((n:ℚ)+2)^2-7*((n:ℚ)+2)+2)*H (n+1) k-8*((n:ℚ)+1)^2*H n k)) =
        ∑ k ∈ Finset.range (n+3), (G (k+1)-G k):=by
      apply Finset.sum_congr rfl
      intro k hk
      exact hpt k (Finset.mem_range.mp hk)
    _ = 0:=by rw [ht,h0,he,sub_zero]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hs
  rw [padded_row_sum H hz (n+2) (n+2) (by omega),padded_row_sum H hz (n+1) (n+2) (by omega),padded_row_sum H hz n (n+2) (by omega)] at hs
  linarith
theorem recurrence_rows_eq (F G:ℕ → ℚ) (h0:F 0=G 0) (h1:F 1=G 1)
    (hf:∀ n:ℕ, ((n:ℚ)+2)^2*F (n+2)=(7*((n:ℚ)+2)^2-7*((n:ℚ)+2)+2)*F (n+1)+8*((n:ℚ)+1)^2*F n)
    (hg:∀ n:ℕ, ((n:ℚ)+2)^2*G (n+2)=(7*((n:ℚ)+2)^2-7*((n:ℚ)+2)+2)*G (n+1)+8*((n:ℚ)+1)^2*G n):∀ n, F n=G n:=by
  intro n
  suffices h:F n=G n ∧ F (n+1)=G (n+1) by exact h.1
  induction n with
  | zero => exact ⟨h0,h1⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    have h:=hf n
    rw [ih.1,ih.2,← hg n] at h
    exact (mul_left_cancel₀ (by positivity:((n:ℚ)+2)^2≠0) h)
end
end N57.N36
namespace N57.N36
noncomputable section
def cubeTerm (n k:ℕ):ℚ:=if k ≤ n then ((n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)))^3 else 0
def guoTerm (n k:ℕ):ℚ:=if k ≤ n then ((n+2*k).factorial:ℚ)/((k.factorial:ℚ)^3*((n-k).factorial:ℚ))*(-4:ℚ)^(n-k) else 0
theorem fac_ne (n:ℕ):(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
theorem fac_shift (a b:ℕ) (h:a=b+1):(a.factorial:ℚ)=(b.factorial:ℚ)*(a:ℚ):=by
  subst a
  rw [Nat.factorial_succ]
  push_cast <;> ring
theorem cube_zero (n k:ℕ) (h:n < k):cubeTerm n k=0:=by simp [cubeTerm,show ¬ k ≤ n by omega]
theorem guo_zero (n k:ℕ) (h:n < k):guoTerm n k=0:=by simp [guoTerm,show ¬ k ≤ n by omega]
theorem cube_prev (n k:ℕ):cubeTerm n k = (((n:ℚ)+1-k)^3/((n:ℚ)+1)^3)*cubeTerm (n+1) k:=by
  by_cases hk:k ≤ n
  · unfold cubeTerm
    rw [if_pos hk,if_pos (show k ≤ n+1 by omega),fac_shift (n+1) n rfl,fac_shift (n+1-k) (n-k) (by omega)]
    have h1:(n:ℚ)+1 ≠ 0:=by positivity
    have h2:(n:ℚ)+1-k ≠ 0:=by
      have h:(k:ℚ) ≤ n:=by exact_mod_cast hk
      linarith
    push_cast [Nat.cast_sub (show k ≤ n+1 by omega)]
    field_simp [fac_ne,h1,h2] <;> ring
  · rw [cube_zero n k (by omega)]
    by_cases he:k=n+1
    · subst k; push_cast; ring
    · rw [cube_zero (n+1) k (by omega),mul_zero]
theorem guo_prev (n k:ℕ):guoTerm n k = (-((n:ℚ)+1-k)/(4*((n:ℚ)+1+2*k)))*guoTerm (n+1) k:=by
  by_cases hk:k ≤ n
  · unfold guoTerm
    rw [if_pos hk,if_pos (show k ≤ n+1 by omega),fac_shift (n+1+2*k) (n+2*k) (by omega),fac_shift (n+1-k) (n-k) (by omega)]
    have hpow:(-4:ℚ)^(n+1-k)=(-4:ℚ)^(n-k)*(-4):=by rw [show n+1-k=n-k+1 by omega,pow_succ]
    rw [hpow]
    have h1:(n:ℚ)+1+2*k ≠ 0:=by positivity
    have h2:(n:ℚ)+1-k ≠ 0:=by
      have h:(k:ℚ) ≤ n:=by exact_mod_cast hk
      linarith
    push_cast [Nat.cast_sub (show k ≤ n+1 by omega)]
    field_simp [fac_ne,h1,h2] <;> ring
  · rw [guo_zero n k (by omega)]
    by_cases he:k=n+1
    · subst k; push_cast; ring
    · rw [guo_zero (n+1) k (by omega),mul_zero]
theorem cube_next (n k:ℕ) (hk:k ≤ n):cubeTerm n (k+1)=((n:ℚ)-k)^3/((k:ℚ)+1)^3*cubeTerm n k:=by
  by_cases he:k=n
  · subst k; rw [cube_zero n (n+1) (by omega)]; ring
  · unfold cubeTerm
    rw [if_pos (show k+1 ≤ n by omega),if_pos hk,fac_shift (k+1) k rfl,fac_shift (n-k) (n-(k+1)) (by omega)]
    have h1:(k:ℚ)+1 ≠ 0:=by positivity
    have h2:(n:ℚ)-k ≠ 0:=by
      have h:(k:ℚ)<n:=by exact_mod_cast (show k<n by omega)
      linarith
    push_cast [Nat.cast_sub hk]
    field_simp [fac_ne,h1,h2] <;> ring
theorem guo_next (n k:ℕ) (hk:k ≤ n):guoTerm n (k+1)=
    -((n:ℚ)+2*k+2)*((n:ℚ)+2*k+1)*((n:ℚ)-k)/(4*((k:ℚ)+1)^3)*guoTerm n k:=by
  by_cases he:k=n
  · subst k; rw [guo_zero n (n+1) (by omega)]; ring
  · unfold guoTerm
    rw [if_pos (show k+1 ≤ n by omega),if_pos hk,fac_shift (n+2*(k+1)) (n+2*k+1) (by omega),fac_shift (n+2*k+1) (n+2*k) rfl,fac_shift (k+1) k rfl,fac_shift (n-k) (n-(k+1)) (by omega)]
    have hpow:(-4:ℚ)^(n-k)=(-4:ℚ)^(n-(k+1))*(-4):=by rw [show n-k=n-(k+1)+1 by omega,pow_succ]
    rw [hpow]
    have h1:(k:ℚ)+1 ≠ 0:=by positivity
    have h2:(n:ℚ)-k ≠ 0:=by
      have h:(k:ℚ)<n:=by exact_mod_cast (show k<n by omega)
      linarith
    push_cast [Nat.cast_sub hk]
    field_simp [fac_ne,h1,h2] <;> ring
end
end N57.N36
namespace N57.N36
noncomputable section
theorem cube_recurrence (n:ℕ):((n:ℚ)+2)^2*rowSum cubeTerm (n+2)=
    (7*((n:ℚ)+2)^2-7*((n:ℚ)+2)+2)*rowSum cubeTerm (n+1)+8*((n:ℚ)+1)^2*rowSum cubeTerm n:=by
  let G:ℕ → ℚ:=fun k => fluxC ((n:ℚ)+2) k (cubeTerm (n+2) k)
  apply recurrence_from_flux cubeTerm cube_zero n G
  · simp [G,fluxC]
  · simp [G,fluxC,cube_zero (n+2) (n+3) (by omega)]
  · intro k hk
    have h1:=cube_prev (n+1) k
    have h2:=cube_prev n k
    have hu:=cube_next (n+2) k (by omega)
    push_cast at h1 hu
    have h:=cube_certificate ((n:ℚ)+2) (k:ℚ) (cubeTerm (n+2) k) (by linarith [show (0:ℚ) ≤ n by positivity]) (by positivity)
    have h2' : cubeTerm n k=(((n:ℚ)+2-k)^3*((n:ℚ)+1-k)^3/(((n:ℚ)+2)^3*((n:ℚ)+1)^3))*cubeTerm (n+2) k:=by
      rw [h2,h1]
      have ha:(n:ℚ)+1≠0:=by positivity
      have hb:(n:ℚ)+2≠0:=by positivity
      field_simp [ha,hb] <;> ring
    have h1' : cubeTerm (n+1) k=(((n:ℚ)+2-k)^3/((n:ℚ)+2)^3)*cubeTerm (n+2) k:=by
      convert h1 using 1 <;> ring
    have hu' : cubeTerm (n+2) (k+1)=(((n:ℚ)+2-k)^3/((k:ℚ)+1)^3)*cubeTerm (n+2) k:=by convert hu using 1 <;> ring
    simp only [G,Nat.cast_add,Nat.cast_one]
    rw [h2',h1',hu']
    convert h using 1 <;> ring
theorem guo_recurrence (n:ℕ):((n:ℚ)+2)^2*rowSum guoTerm (n+2)=
    (7*((n:ℚ)+2)^2-7*((n:ℚ)+2)+2)*rowSum guoTerm (n+1)+8*((n:ℚ)+1)^2*rowSum guoTerm n:=by
  let G:ℕ → ℚ:=fun k => fluxG ((n:ℚ)+2) k (guoTerm (n+2) k)
  apply recurrence_from_flux guoTerm guo_zero n G
  · simp [G,fluxG]
  · simp [G,fluxG,guo_zero (n+2) (n+3) (by omega)]
  · intro k hk
    have h1:=guo_prev (n+1) k
    have h2:=guo_prev n k
    have hu:=guo_next (n+2) k (by omega)
    push_cast at h1 hu
    have h:=guo_certificate ((n:ℚ)+2) (k:ℚ) (guoTerm (n+2) k) (by linarith [show (0:ℚ) ≤ n by positivity]) (by positivity)
    have h1' : guoTerm (n+1) k=(-((n:ℚ)+2-k)/(4*((n:ℚ)+2+2*k)))*guoTerm (n+2) k:=by convert h1 using 1 <;> ring
    have h2' : guoTerm n k=(((n:ℚ)+2-k)*((n:ℚ)+1-k)/(16*((n:ℚ)+2+2*k)*((n:ℚ)+1+2*k)))*guoTerm (n+2) k:=by
      rw [h2,h1']
      have ha:(n:ℚ)+1+2*k≠0:=by positivity
      have hb:(n:ℚ)+2+2*k≠0:=by positivity
      field_simp [ha,hb] <;> ring
    have hu' : guoTerm (n+2) (k+1)=(-((n:ℚ)+2+2*k+2)*((n:ℚ)+2+2*k+1)*((n:ℚ)+2-k)/(4*((k:ℚ)+1)^3))*guoTerm (n+2) k:=by convert hu using 1 <;> ring
    simp only [G,Nat.cast_add,Nat.cast_one]
    rw [h2',h1',hu']
    convert h using 1 <;> ring
theorem factorial_rows_eq (n:ℕ):rowSum cubeTerm n=rowSum guoTerm n:=by
  apply recurrence_rows_eq (rowSum cubeTerm) (rowSum guoTerm)
  · norm_num [rowSum,cubeTerm,guoTerm,Finset.sum_range_succ,Nat.factorial]
  · norm_num [rowSum,cubeTerm,guoTerm,Finset.sum_range_succ,Nat.factorial]
  · exact cube_recurrence
  · exact guo_recurrence
theorem guo_choose_term (n k:ℕ) (hk:k ≤ n):guoTerm n k=
    ((n+2*k).choose (3*k):ℚ)*((3*k).choose k:ℚ)*((2*k).choose k:ℚ)*(-4:ℚ)^(n-k):=by
  rw [guoTerm,if_pos hk,N57.N21.N33.choose_fact (n+2*k) (3*k) (by omega),N57.N21.N33.choose_fact (3*k) k (by omega),N57.N21.N33.choose_fact (2*k) k (by omega)]
  rw [show n+2*k-3*k=n-k by omega,show 3*k-k=2*k by omega,show 2*k-k=k by omega]
  field_simp [fac_ne] <;> ring
theorem sun_guo_identity (n:ℕ):(∑ k ∈ Finset.range (n+1), (n.choose k:ℚ)^3)=
    ∑ k ∈ Finset.range (n+1), ((n+2*k).choose (3*k):ℚ)*((3*k).choose k:ℚ)*((2*k).choose k:ℚ)*(-4:ℚ)^(n-k):=by
  calc
    _ = rowSum cubeTerm n:=by
      unfold rowSum
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n:=by have:=Finset.mem_range.mp hk; omega
      rw [cubeTerm,if_pos hk',N57.N21.N33.choose_fact n k hk']
    _ = rowSum guoTerm n:=factorial_rows_eq n
    _ = _:=by
      unfold rowSum
      apply Finset.sum_congr rfl
      intro k hk
      exact guo_choose_term n k (by have:=Finset.mem_range.mp hk; omega)
end
end N57.N36
open scoped BigOperators
open scoped BigOperators
namespace N57.N25
def riseS (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a+j)
theorem riseS_succ (a:ℚ) (n:ℕ):riseS a (n+1) = riseS a n*(a+n):=by
  simp [riseS,Finset.prod_range_succ]
theorem riseS_shift (a:ℚ) (n:ℕ):riseS a (n+1) = a*riseS (a+1) n:=by
  induction n with
  | zero => simp [riseS,riseS_succ]
  | succ n ih =>
    rw [riseS_succ a (n+1),ih,riseS_succ (a+1) n]
    push_cast
    ring
theorem riseS_add (a:ℚ) (n m:ℕ):riseS a (n+m) = riseS a n * riseS (a+n) m:=by
  induction m with
  | zero => simp [riseS]
  | succ m ih =>
    rw [show n+(m+1)=(n+m)+1 by omega,riseS_succ,ih,riseS_succ]
    push_cast
    ring
theorem riseS_partial_sum (a:ℚ) (n:ℕ) :
    (∑ k ∈ Finset.range (n+1), riseS a k/(k.factorial:ℚ)) = riseS (a+1) n/(n.factorial:ℚ):=by
  induction n with
  | zero => simp [riseS]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,riseS_shift a n,riseS_succ (a+1) n,Nat.factorial_succ]
    have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
    have hn:(n:ℚ)+1 ≠ 0:=by positivity
    push_cast
    field_simp [hf,hn] <;> ring
theorem shifted_coefficient (a:ℚ) (j m:ℕ) :
    (∑ k ∈ Finset.range (m+1), riseS a (j+k)/((j.factorial:ℚ)*(k.factorial:ℚ))) =
      riseS a j/(j.factorial:ℚ) * (riseS (a+j+1) m/(m.factorial:ℚ)):=by
  rw [← riseS_partial_sum (a+j) m,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [riseS_add]
  rw [div_mul_div_comm]
theorem half_shifted_product (j m:ℕ) :
    (2*(j:ℚ)+1)*(riseS (1/2) j * riseS (1/2+j+1) m) =
      2*riseS (1/2) (j+m+1):=by
  rw [show j+m+1=j+(m+1) by omega,riseS_add,riseS_shift]
  ring
end N57.N25
open scoped BigOperators
namespace N57.N23
def rise (x:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (x+(j:ℚ))
def beta (n:ℕ) (x:ℚ):ℚ := ∑ j ∈ Finset.range (n+1), (-1:ℚ)^j*(n.choose j:ℚ)/(x+j)
theorem rise_succ (x:ℚ) (n:ℕ):rise x (n+1) = rise x n*(x+n):=by
  simp [rise, Finset.prod_range_succ]
theorem rise_shift (x:ℚ) (n:ℕ):rise x (n+1) = x*rise (x+1) n:=by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_succ x (n+1), ih, rise_succ (x+1) n]
    push_cast
    ring
theorem rise_nonzero (x:ℚ) (n:ℕ) (hx:∀ j < n, x+(j:ℚ) ≠ 0):rise x n ≠ 0:=by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_succ]
    exact mul_ne_zero (ih (fun j hj => hx j (by omega))) (hx n (by omega))
theorem beta_recurrence (n:ℕ) (x:ℚ):beta (n+1) x = beta n x - beta n (x+1):=by
  let f:ℕ → ℚ:=fun j => (-1:ℚ)^j*(n.choose j:ℚ)/(x+j)
  have hz:f (n+1) = 0:=by
    simp [f, Nat.choose_eq_zero_of_lt (by omega:n < n+1)]
  have htail:(∑ j ∈ Finset.range (n+1), f (j+1)) = beta n x - 1/x:=by
    rw [Finset.sum_range_succ, hz, add_zero]
    have h:beta n x = (∑ j ∈ Finset.range n, f (j+1)) + 1/x:=by
      unfold beta
      rw [Finset.sum_range_succ']
      simp [f]
      <;> ring
    rw [h]
    ring
  calc
    beta (n+1) x = 1/x + ∑ j ∈ Finset.range (n+1),
        (f (j+1) - (-1:ℚ)^j*(n.choose j:ℚ)/(x+1+j)):=by
      unfold beta
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, Nat.cast_succ]
      dsimp [f]
      push_cast
      have he:x+((j:ℚ)+1) = x+1+(j:ℚ):=by ring
      rw [he]
      ring
    _ = _:=by
      rw [Finset.sum_sub_distrib, htail]
      unfold beta
      ring
theorem beta_closed (n:ℕ) (x:ℚ) (hx:∀ j < n+1, x+(j:ℚ) ≠ 0) :
    beta n x = (n.factorial:ℚ)/rise x (n+1):=by
  induction n generalizing x with
  | zero => simp [beta, rise]
  | succ n ih =>
    have h0:x ≠ 0:=by simpa using hx 0 (by omega)
    have h1:∀ j < n+1, x+(j:ℚ) ≠ 0:=fun j hj => hx j (by omega)
    have h2:∀ j < n+1, (x+1)+(j:ℚ) ≠ 0:=by
      intro j hj
      have h:=hx (j+1) (by omega)
      convert h using 1 <;> push_cast <;> ring
    have hr:rise (x+1) n ≠ 0:=rise_nonzero _ _ (fun j hj => h2 j (by omega))
    have hl:x+(n:ℚ)+1 ≠ 0:=by simpa [Nat.cast_succ, add_assoc] using hx (n+1) (by omega)
    rw [beta_recurrence, ih x h1, ih (x+1) h2, rise_shift x n, rise_shift x (n+1), rise_succ (x+1) n, Nat.factorial_succ]
    push_cast
    have he:x+1+(n:ℚ) ≠ 0:=by intro h; apply hl; linarith
    field_simp [h0, hr, he] <;> ring
end N57.N23
namespace N57.N34
open N57.N25 N57.N21.N33
noncomputable section
theorem rise_half_fact (n:ℕ):riseS (1/2) n = ((2*n).factorial:ℚ)/(4^n*(n.factorial:ℚ)):=by
  induction n with
  | zero => norm_num [riseS]
  | succ n ih =>
    rw [riseS_succ, ih, show 2*(n+1)=2*n+1+1 by omega, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n),
      Nat.factorial_succ n, pow_succ]
    push_cast
    have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
    have hp:(4:ℚ)^n ≠ 0:=pow_ne_zero _ (by norm_num)
    have hn:(n:ℚ)+1 ≠ 0:=by positivity
    field_simp [hf,hp,hn] <;> ring
def centralNorm (n:ℕ):ℚ:=((2*n).choose n:ℚ)/4^n
theorem centralNorm_rise (n:ℕ):centralNorm n = riseS (1/2) n/(n.factorial:ℚ):=by
  unfold centralNorm
  rw [choose_fact (2*n) n (by omega), show 2*n-n=n by omega, rise_half_fact]
  ring
theorem translated_central (j m:ℕ) (hj:j ≤ m) :
    (∑ k ∈ Finset.range (m-j+1), centralNorm (j+k)*((j+k).choose j:ℚ)) =
      (2*(m+1):ℚ)*centralNorm (m+1)*(m.choose j:ℚ)/(2*(j:ℚ)+1):=by
  calc
    _ = ∑ k ∈ Finset.range (m-j+1), riseS (1/2) (j+k)/((j.factorial:ℚ)*(k.factorial:ℚ)):=by
      apply Finset.sum_congr rfl
      intro k hk
      rw [centralNorm_rise, choose_fact (j+k) j (by omega), show j+k-j=k by omega]
      have hf (a:ℕ):(a.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero a
      field_simp [hf]
    _ = _:=by
      rw [shifted_coefficient, centralNorm_rise, choose_fact m j hj]
      have h:=half_shifted_product j (m-j)
      rw [show j+(m-j)+1=m+1 by omega] at h
      rw [Nat.factorial_succ]
      have hf (a:ℕ):(a.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero a
      have hj1:2*(j:ℚ)+1 ≠ 0:=by positivity
      have hm1:(m:ℚ)+1 ≠ 0:=by positivity
      push_cast
      calc
        _ = (riseS (1/2) j * riseS (1/2+j+1) (m-j)) /
              ((j.factorial:ℚ)*((m-j).factorial:ℚ)):=by ring
        _ = (2*riseS (1/2) (m+1)/(2*(j:ℚ)+1)) /
              ((j.factorial:ℚ)*((m-j).factorial:ℚ)):=by
          have he:riseS (1/2) j * riseS (1/2+j+1) (m-j) =
              2*riseS (1/2) (m+1)/(2*(j:ℚ)+1) :=
            (eq_div_iff hj1).2 (by linear_combination h)
          rw [he]
        _ = _:=by field_simp [hf,hj1,hm1] <;> ring
def multiK (k:ℕ):ℚ:=((3*k).factorial:ℚ)/(k.factorial:ℚ)^3
def recipFact (k:ℕ):ℚ:=4^k*((2*k).factorial:ℚ)^2*((3*k).factorial:ℚ)^2 / ((k.factorial:ℚ)^4*((6*k+1).factorial:ℚ))
theorem beta_to_factorial (k:ℕ) :
    multiK k * N57.N23.beta (2*k) ((k:ℚ)+1/2) / (2*4^k) = recipFact k:=by
  have hb:=N57.N23.beta_closed (2*k) ((k:ℚ)+1/2) (by intro j hj; positivity)
  rw [hb]
  have h:=riseS_add (1/2) k (2*k+1)
  rw [show k+(2*k+1)=3*k+1 by omega] at h
  have he:N57.N23.rise ((k:ℚ)+1/2) (2*k+1) = riseS (1/2+(k:ℚ)) (2*k+1):=by
    rw [add_comm (k:ℚ) (1/2)]
    rfl
  rw [he]
  have hr:riseS (1/2) k ≠ 0:=by
    rw [rise_half_fact]
    positivity
  have hq:riseS (1/2+(k:ℚ)) (2*k+1) = riseS (1/2) (3*k+1)/riseS (1/2) k :=
    (eq_div_iff hr).2 (by rw [mul_comm]; exact h.symm)
  rw [hq, rise_half_fact (3*k+1), rise_half_fact k]
  unfold multiK recipFact
  have hpow:(4:ℚ)^(3*k+1) = 4*(4:ℚ)^k*((4:ℚ)^k)^2:=by
    rw [show 3*k+1=k+k+k+1 by omega, pow_succ]
    simp only [pow_add]
    ring
  rw [hpow, show 2*(3*k+1)=6*k+1+1 by omega, Nat.factorial_succ (6*k+1), Nat.factorial_succ (3*k)]
  have hf (j:ℕ):(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
  have hp (j:ℕ):(4:ℚ)^j ≠ 0:=pow_ne_zero _ (by norm_num)
  push_cast
  have h1:3*(k:ℚ)+1 ≠ 0:=by positivity
  have h2:6*(k:ℚ)+1+1 ≠ 0:=by positivity
  field_simp [hf,hp,h1,h2] <;> ring
theorem recipFact_binomial (k:ℕ):recipFact k =
    4^k*((2*k).choose k:ℚ)^2 / ((6*(k:ℚ)+1)*((6*k).choose (3*k):ℚ)):=by
  unfold recipFact
  rw [choose_fact (2*k) k (by omega), choose_fact (6*k) (3*k) (by omega),
    show 2*k-k=k by omega, show 6*k-3*k=3*k by omega, Nat.factorial_succ (6*k)]
  have hf (j:ℕ):(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
  have hp:6*(k:ℚ)+1 ≠ 0:=by positivity
  push_cast
  field_simp [hf,hp] <;> ring
theorem recipFact_step (k:ℕ) :
    recipFact (k+1)*((k:ℚ)+1)*((k:ℚ)+5/6)*((k:ℚ)+7/6) =
      recipFact k*((k:ℚ)+1/2)*((k:ℚ)+1/3)*((k:ℚ)+2/3):=by
  unfold recipFact
  rw [show 2*(k+1)=2*k+1+1 by omega, show 3*(k+1)=3*k+1+1+1 by omega,
    show 6*(k+1)+1=6*k+1+1+1+1+1+1+1 by omega,
    Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k),
    Nat.factorial_succ (3*k+1+1), Nat.factorial_succ (3*k+1), Nat.factorial_succ (3*k),
    Nat.factorial_succ (6*k+1+1+1+1+1+1), Nat.factorial_succ (6*k+1+1+1+1+1),
    Nat.factorial_succ (6*k+1+1+1+1), Nat.factorial_succ (6*k+1+1+1),
    Nat.factorial_succ (6*k+1+1), Nat.factorial_succ (6*k+1),
    Nat.factorial_succ k, pow_succ (4:ℚ) k]
  have hf (j:ℕ):(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
  push_cast
  field_simp [hf] <;> ring
def hyperTerm (k:ℕ):ℚ:=riseS (1/2) k*riseS (1/3) k*riseS (2/3) k /
    ((k.factorial:ℚ)*riseS (5/6) k*riseS (7/6) k)
theorem riseS_pos (a:ℚ) (ha:0 < a) (k:ℕ):0 < riseS a k:=by
  induction k with
  | zero => simp [riseS]
  | succ k ih => rw [riseS_succ]; positivity
theorem hyperTerm_step (k:ℕ) :
    hyperTerm (k+1)*((k:ℚ)+1)*((k:ℚ)+5/6)*((k:ℚ)+7/6) =
      hyperTerm k*((k:ℚ)+1/2)*((k:ℚ)+1/3)*((k:ℚ)+2/3):=by
  unfold hyperTerm
  simp only [riseS_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf:(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  have h5:=ne_of_gt (riseS_pos (5/6) (by norm_num) k)
  have h7:=ne_of_gt (riseS_pos (7/6) (by norm_num) k)
  field_simp [hf,h5,h7] <;> ring
theorem recipFact_hyper (k:ℕ):recipFact k = hyperTerm k:=by
  induction k with
  | zero => norm_num [recipFact,hyperTerm,riseS]
  | succ k ih =>
    have h1:=recipFact_step k
    have h2:=hyperTerm_step k
    rw [ih] at h1
    have h3:(recipFact (k+1)-hyperTerm (k+1))*(((k:ℚ)+1)*((k:ℚ)+5/6)*((k:ℚ)+7/6))=0:=by
      linear_combination h1-h2
    have h4:(((k:ℚ)+1)*((k:ℚ)+5/6)*((k:ℚ)+7/6)) ≠ 0:=by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right h4)
end
end N57.N34
namespace N57.N35
theorem range_shift_guard {R:Type*} [AddCommMonoid R] (f:ℕ → R) (a b:ℕ) :
    (∑ l ∈ Finset.range (a+b+1), if a ≤ l then f (l-a) else 0) = ∑ t ∈ Finset.range (b+1), f t:=by
  induction b with
  | zero =>
    simp only [Nat.add_zero,zero_add,Finset.sum_range_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro l hl hne
      rw [if_neg (show ¬a ≤ l by have:=Finset.mem_range.mp hl; omega)]
    · intro ha
      exact (ha (Finset.mem_range.mpr (by omega))).elim
  | succ b ih =>
    rw [show a+(b+1)+1=(a+b+1)+1 by omega,
      Finset.sum_range_succ (f:=fun l => if a ≤ l then f (l-a) else 0),ih,
      if_pos (show a ≤ a+b+1 by omega),show a+b+1-a=b+1 by omega,
      Finset.sum_range_succ (f:=f) (b+1)]
end N57.N35
namespace N57.N37
open N57.N21.N33 N57.N34 N57.N36
noncomputable section
def mc (k:ℕ):ℚ:=((3*k).choose k:ℚ)*((2*k).choose k:ℚ)
def bshift (k j:ℕ):ℚ:=if k ≤ j then ((2*k).choose (j-k):ℚ) else 0
theorem bshift_choose (k j:ℕ) (hj:j ≤ 3*k):bshift k j = ((2*k).choose (3*k-j):ℚ):=by
  by_cases h:k ≤ j
  · unfold bshift
    rw [if_pos h,show 3*k-j=2*k-(j-k) by omega]
    congr 1
    first | exact Nat.choose_symm (by omega) | exact (Nat.choose_symm (by omega)).symm
  · rw [bshift,if_neg h,Nat.choose_eq_zero_of_lt (show 2*k<3*k-j by omega),Nat.cast_zero]
theorem bshift_zero (k j:ℕ) (hj:3*k<j):bshift k j=0:=by
  rw [bshift,if_pos (show k ≤ j by omega),Nat.choose_eq_zero_of_lt (show 2*k<j-k by omega),Nat.cast_zero]
theorem sum_pad_both {R:Type*} [AddCommMonoid R] (f:ℕ → R) (a b:ℕ)
    (ha:∀ j, a<j → f j=0) (hb:∀ j, b<j → f j=0) :
    (∑ j ∈ Finset.range (a+1),f j)=∑ j ∈ Finset.range (b+1),f j:=by
  by_cases h:a ≤ b
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hnot
    apply ha
    by_contra! h'
    exact hnot (Finset.mem_range.mpr (by omega))
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hnot
    apply hb
    by_contra! h'
    exact hnot (Finset.mem_range.mpr (by omega))
theorem vandermonde_shifted (n k m:ℕ) (hn:n ≤ m) :
    ((n+2*k).choose (3*k):ℚ)=∑ j ∈ Finset.range (m+1), (n.choose j:ℚ)*bshift k j:=by
  calc
    _ = ∑ j ∈ Finset.range (3*k+1), (n.choose j:ℚ)*((2*k).choose (3*k-j):ℚ):=(vandermondeQ n (2*k) (3*k)).symm
    _ = ∑ j ∈ Finset.range (3*k+1), (n.choose j:ℚ)*bshift k j:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [bshift_choose k j (by have:=Finset.mem_range.mp hj; omega)]
    _ = _:=by
      apply sum_pad_both
      · intro j hj
        rw [bshift_zero k j hj,mul_zero]
      · intro j hj
        rw [Nat.choose_eq_zero_of_lt (show n<j by omega),Nat.cast_zero,zero_mul]
theorem mc_factorial (k:ℕ):mc k=multiK k:=by
  unfold mc multiK
  rw [choose_fact (3*k) k (by omega),choose_fact (2*k) k (by omega),show 3*k-k=2*k by omega,show 2*k-k=k by omega]
  have hf (n:ℕ):(n.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hf] <;> ring
def uQ (m:ℕ):ℚ := ∑ n ∈ Finset.range (m+1), centralNorm n*((∑ k ∈ Finset.range (n+1),(n.choose k:ℚ)^3)/(-4:ℚ)^n)
theorem guo_normalized (n m:ℕ) (hn:n ≤ m) :
    (∑ k ∈ Finset.range (n+1),(n.choose k:ℚ)^3)/(-4:ℚ)^n =
      ∑ k ∈ Finset.range (m+1), mc k/(-4:ℚ)^k*((n+2*k).choose (3*k):ℚ):=by
  rw [sun_guo_identity]
  calc
    _ = ∑ k ∈ Finset.range (n+1), mc k/(-4:ℚ)^k*((n+2*k).choose (3*k):ℚ):=by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n:=by have:=Finset.mem_range.mp hk; omega
      have hpow:(-4:ℚ)^n=(-4:ℚ)^(n-k)*(-4:ℚ)^k:=by rw [← pow_add,show n-k+k=n by omega]
      rw [hpow]
      unfold mc
      have h (a:ℕ):(-4:ℚ)^a ≠ 0:=pow_ne_zero _ (by norm_num)
      field_simp [h] <;> ring
    _ = _:=by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hnot
      have hk' : n<k:=by by_contra! h; exact hnot (Finset.mem_range.mpr (by omega))
      rw [Nat.choose_eq_zero_of_lt (show n+2*k<3*k by omega),Nat.cast_zero,mul_zero]
theorem central_sum_shift (j m:ℕ) (hj:j ≤ m) :
    (∑ n ∈ Finset.range (m+1), centralNorm n*(n.choose j:ℚ)) =
      (2*(m+1):ℚ)*centralNorm (m+1)*(m.choose j:ℚ)/(2*(j:ℚ)+1):=by
  let f:ℕ → ℚ:=fun t => centralNorm (j+t)*((j+t).choose j:ℚ)
  calc
    _ = ∑ n ∈ Finset.range (m+1), if j ≤ n then f (n-j) else 0:=by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h:j ≤ n
      · rw [if_pos h]; simp only [f,show j+(n-j)=n by omega]
      · rw [if_neg h,Nat.choose_eq_zero_of_lt (show n<j by omega),Nat.cast_zero,mul_zero]
    _ = ∑ t ∈ Finset.range (m-j+1), f t:=by
      have h:=N57.N35.range_shift_guard f j (m-j)
      rw [show j+(m-j)+1=m+1 by omega] at h
      exact h
    _ = _:=translated_central j m hj
theorem reciprocal_rectangular (m:ℕ):uQ m =
    (2*(m+1):ℚ)*centralNorm (m+1)*
      ∑ k ∈ Finset.range (m+1), (mc k/(-4:ℚ)^k)*
        ∑ j ∈ Finset.range (m+1), (m.choose j:ℚ)*bshift k j/(2*(j:ℚ)+1):=by
  unfold uQ
  let w:ℕ → ℚ:=fun k => mc k/(-4:ℚ)^k
  calc
    _ = ∑ n ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1),
        centralNorm n*(w k*((n+2*k).choose (3*k):ℚ)):=by
      apply Finset.sum_congr rfl
      intro n hn
      rw [guo_normalized n m (by have:=Finset.mem_range.mp hn; omega),Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (m+1), ∑ n ∈ Finset.range (m+1),
        centralNorm n*(w k*((n+2*k).choose (3*k):ℚ)):=Finset.sum_comm
    _ = ∑ k ∈ Finset.range (m+1), ∑ n ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
        w k*(bshift k j*(centralNorm n*(n.choose j:ℚ))):=by
      apply Finset.sum_congr rfl; intro k hk
      apply Finset.sum_congr rfl; intro n hn
      rw [vandermonde_shifted n k m (by have:=Finset.mem_range.mp hn; omega),Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj; ring
    _ = ∑ k ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), ∑ n ∈ Finset.range (m+1),
        w k*(bshift k j*(centralNorm n*(n.choose j:ℚ))):=by
      apply Finset.sum_congr rfl; intro k hk; exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
        w k*(bshift k j*((2*(m+1):ℚ)*centralNorm (m+1)*(m.choose j:ℚ)/(2*(j:ℚ)+1))):=by
      apply Finset.sum_congr rfl; intro k hk
      apply Finset.sum_congr rfl; intro j hj
      rw [← Finset.mul_sum,← Finset.mul_sum,central_sum_shift j m (by have:=Finset.mem_range.mp hj; omega)]
    _ = _:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      dsimp [w]; ring
end
end N57.N37
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N37
open N57.N21.N31
noncomputable section
theorem kernel_factor (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)) (hx:reduceP p x=0) :
    ∃ y:ZMod (p^2), x=(p:ZMod (p^2))*y:=by
  have hp:p.Prime:=Fact.out
  letI:NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
  have hv:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have hz:(x.val:ZMod p)=0:=by
    calc
      _ = reduceP p (x.val:ZMod (p^2)):=(map_natCast (reduceP p) _).symm
      _ = 0:=by rw [hv,hx]
  obtain ⟨k,hk⟩:=(ZMod.natCast_eq_zero_iff x.val p).mp hz
  refine ⟨(k:ZMod (p^2)),?_⟩
  calc
    x = (x.val:ZMod (p^2)):=hv.symm
    _ = _:=by rw [hk,Nat.cast_mul]
theorem kernel_mul_zero (p:ℕ) [Fact p.Prime] (x y:ZMod (p^2))
    (hx:reduceP p x=0) (hy:reduceP p y=0):x*y=0:=by
  obtain ⟨a,ha⟩:=kernel_factor p x hx
  rw [ha,mul_comm (p:ZMod (p^2)) a,mul_assoc,kernel_annihilate p y hy,mul_zero]
theorem singular_correction (p:ℕ) [Fact p.Prime] (A M U F C:ZMod (p^2))
    (hAM:A*M=1) (hM:reduceP p M=1) (hC:reduceP p C=reduceP p U)
    (hU:U=A*(F+(M-1)*C)):U=F:=by
  have h1:reduceP p (M-1)=0:=by simp [map_sub,hM]
  have h2:reduceP p (C-U)=0:=by simp [map_sub,hC]
  have hh:=kernel_mul_zero p (M-1) (C-U) h1 h2
  have h3:A*(U-F)=0:=by linear_combination hU + A*hh + U*hAM
  calc
    U = (A*M)*U:=by rw [hAM,one_mul]
    _ = (A*M)*F:=by linear_combination M*h3
    _ = F:=by rw [hAM,one_mul]
theorem singular_index (p h j:ℕ) (hp:3<p) (hh:2*h+1=p) (hj:j ≤ 3*h)
    (hdiv:p ∣ 2*j+1):j=h:=by
  obtain ⟨a,ha⟩:=hdiv
  have ha0:0<a:=by
    by_contra! hz
    have haz:a=0:=by omega
    rw [haz,mul_zero] at ha
    omega
  have ha3:a<3:=by
    by_contra! hb
    have hm:=Nat.mul_le_mul_left p hb
    omega
  interval_cases a <;> simp_all <;> omega
theorem extended_ne_singular (p h k j:ℕ) (hp:3<p) (hh:2*h+1=p)
    (hk:k ≤ h) (hj:j ≤ 3*k) (he:p ≤ j):¬ p ∣ 2*j+1:=by
  intro hd
  have heq:=singular_index p h j hp hh (by omega) hd
  omega
theorem large_multinomial_dvd (p k:ℕ) [Fact p.Prime] (hk:k<p) (h3:p ≤ 3*k) :
    p ∣ (3*k).choose k * (2*k).choose k:=by
  have h1:=Nat.choose_mul_factorial_mul_factorial (show k ≤ 3*k by omega)
  have h2:=Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
  rw [show 3*k-k=2*k by omega] at h1
  rw [show 2*k-k=k by omega] at h2
  have he:((3*k).choose k*(2*k).choose k)*k.factorial^3=(3*k).factorial:=by
    calc
      _ = (3*k).choose k*((2*k).choose k*k.factorial*k.factorial)*k.factorial:=by ring
      _ = (3*k).choose k*(2*k).factorial*k.factorial:=by rw [h2]
      _ = (3*k).choose k*k.factorial*(2*k).factorial:=by ring
      _ = _:=h1
  have hp:p.Prime:=Fact.out
  have hd:p ∣ (3*k).factorial:=Nat.dvd_factorial hp.pos h3
  rw [← he] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact h
  · have hu:=(factorial_square_unit p k hk).pow 3
    have hz:((k.factorial^3:ℕ):ZMod p)=0:=(ZMod.natCast_eq_zero_iff (k.factorial^3) p).2 h
    have hunit:IsUnit ((k.factorial^3:ℕ):ZMod p):=by
      simpa only [map_pow,map_natCast,Nat.cast_pow] using hu.map (reduceP p)
    rw [hz] at hunit
    exact (not_isUnit_zero hunit).elim
end
end N57.N37
namespace N57.N39
open N57.N21.N31 N57.N37
noncomputable section
def slot (p h j:ℕ):ZMod (p^2) :=
  if j=h then 1 else (p:ZMod (p^2))*((2*j+1:ℕ):ZMod (p^2))⁻¹
def bs (p k j:ℕ):ZMod (p^2) :=
  if k ≤ j then ((2*k).choose (j-k):ZMod (p^2)) else 0
def mw (p k:ℕ):ZMod (p^2) :=
  ((3*k).choose k:ZMod (p^2))*((2*k).choose k:ZMod (p^2))*((-4:ZMod (p^2))^k)⁻¹
theorem bs_low (p k j:ℕ) (hj:j<k):bs p k j=0:=by simp [bs,show ¬k ≤ j by omega]
theorem bs_high (p k j:ℕ) (hj:3*k<j):bs p k j=0:=by
  simp [bs,show k ≤ j by omega,Nat.choose_eq_zero_of_lt (show 2*k<j-k by omega)]
theorem mw_reduce_zero (p k:ℕ) [Fact p.Prime] (hk:k<p) (h3:p ≤ 3*k):reduceP p (mw p k)=0:=by
  have hd:=large_multinomial_dvd p k hk h3
  have hz:(((3*k).choose k*(2*k).choose k:ℕ):ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ p).2 hd
  unfold mw
  rw [map_mul,map_mul,map_natCast,map_natCast]
  push_cast at hz
  rw [hz,zero_mul]
theorem slot_reduce (p h j:ℕ) [Fact p.Prime]:reduceP p (slot p h j) = if j=h then 1 else 0:=by
  by_cases hj:j=h
  · simp [slot,hj]
  · simp [slot,hj,map_mul,map_natCast,ZMod.natCast_self]
theorem mw_slot_zero (p h k j:ℕ) [Fact p.Prime] (hk:k<p) (h3:p ≤ 3*k) (hj:j≠h) :
    mw p k*slot p h j=0:=by
  have hz:=kernel_annihilate p _ (mw_reduce_zero p k hk h3)
  rw [slot,if_neg hj]
  calc
    _ = ((p:ZMod (p^2))*mw p k)*((2*j+1:ℕ):ZMod (p^2))⁻¹:=by ring
    _ = 0:=by rw [hz,zero_mul]
def rawRect (p h:ℕ):ZMod (p^2) :=
  ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range p,
    mw p k*bs p k j*slot p h j*((p-1).choose j:ZMod (p^2))
def signedRect (p h:ℕ):ZMod (p^2) :=
  ∑ k ∈ Finset.range (h+1), ∑ j ∈ Finset.range (3*h+1),
    mw p k*bs p k j*slot p h j*(-1:ZMod (p^2))^j
def singularC (p h:ℕ):ZMod (p^2) :=
  ∑ k ∈ Finset.range (h+1),mw p k*bs p k h*(-1:ZMod (p^2))^h
end
end N57.N39
namespace N57.N40
open N57.N21.N29 N57.N21.N31 N57.N37 N57.N39 N57.N34
noncomputable section
theorem rectangle_eq_transfer {R:Type*} [CommRing R]
    (a d b e:ℕ → ℕ → ℤ) (v w:ℕ → ℕ → R) (n m:ℕ)
    (hd:∀ i < n, ∀ j < m, d i j ≠ 0) (he:∀ i < n, ∀ j < m, e i j ≠ 0)
    (hv:∀ i < n, ∀ j < m, (d i j:R)*v i j=1)
    (hw:∀ i < n, ∀ j < m, (e i j:R)*w i j=1)
    (hq:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(a i j:ℚ)/(d i j:ℚ)) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(b i j:ℚ)/(e i j:ℚ)) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(a i j:R)*v i j) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(b i j:R)*w i j:=by
  let A:ℕ → ℕ → ℤ:=fun i j => a i j*e i j-b i j*d i j
  let D:ℕ → ℕ → ℤ:=fun i j => d i j*e i j
  let V:ℕ → ℕ → R:=fun i j => v i j*w i j
  have hD (i:ℕ) (hi:i < n) (j:ℕ) (hj:j < m):D i j ≠ 0:=mul_ne_zero (hd i hi j hj) (he i hi j hj)
  have hV (i:ℕ) (hi:i < n) (j:ℕ) (hj:j < m):(D i j:R)*V i j=1:=by
    dsimp [D,V]; push_cast
    calc
      _ = ((d i j:R)*v i j)*((e i j:R)*w i j):=by ring
      _ = _:=by rw [hv i hi j hj,hw i hi j hj,mul_one]
  have hz:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(A i j:ℚ)/(D i j:ℚ))=0:=by
    calc
      _ = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(a i j:ℚ)/(d i j:ℚ))-
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(b i j:ℚ)/(e i j:ℚ):=by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i hi
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j hj
        have hd' : (d i j:ℚ)≠0:=by exact_mod_cast hd i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
        have he' : (e i j:ℚ)≠0:=by exact_mod_cast he i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
        dsimp [A,D]; push_cast
        field_simp [hd',he'] <;> ring
      _ = 0:=by rw [hq,sub_self]
  have hr:=nested_zero_transfer A D V (fun _ => m) n hD hV hz
  have hh:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(A i j:R)*V i j)=
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(a i j:R)*v i j)-
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,(b i j:R)*w i j:=by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j hj
    dsimp [A,V]; push_cast
    linear_combination (a i j:R)*v i j*hw i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)-
      (b i j:R)*w i j*hv i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  rw [hh] at hr
  exact sub_eq_zero.mp hr
def slotNum (p h j:ℕ):ℕ:=if j=h then 1 else p
def slotDen (h j:ℕ):ℕ:=if j=h then 1 else 2*j+1
theorem slot_rational (p h j:ℕ) (hh:2*h+1=p) :
    (slotNum p h j:ℚ)/(slotDen h j:ℚ)=(p:ℚ)/(2*(j:ℚ)+1):=by
  by_cases he:j=h
  · subst j
    have hp:(p:ℚ)=2*(h:ℚ)+1:=by exact_mod_cast hh.symm
    simp [slotNum,slotDen]
    rw [hp]; exact (div_self (by positivity:(2*(h:ℚ)+1)≠0)).symm
  · simp [slotNum,slotDen,he]
theorem slot_den_unit (p h j:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (hj:j ≤ 3*h) :
    IsUnit (slotDen h j:ZMod (p^2)):=by
  by_cases he:j=h
  · simp [slotDen,he]
  · rw [slotDen,if_neg he]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).2 (fun hd => he (singular_index p h j hp hh hj hd))
theorem slot_square (p h j:ℕ):(slotNum p h j:ZMod (p^2))*(slotDen h j:ZMod (p^2))⁻¹=slot p h j:=by
  by_cases he:j=h <;> simp [slotNum,slotDen,slot,he]
def bInt (k j:ℕ):ℤ:=if k ≤ j then ((2*k).choose (j-k):ℤ) else 0
def cubeInt (n:ℕ):ℤ := ∑ j ∈ Finset.range (n+1),(n.choose j:ℤ)^3
def rawNum (p h k j:ℕ):ℤ :=
  2*((2*p).choose p:ℤ)*((3*k).choose k:ℤ)*((2*k).choose k:ℤ)*bInt k j*((p-1).choose j:ℤ)*slotNum p h j
def rawDen (p h k j:ℕ):ℤ:=4^p*(-4:ℤ)^k*slotDen h j
def uNum (k j:ℕ):ℤ:=if j=0 then ((2*k).choose k:ℤ)*cubeInt k else 0
def uDen (k:ℕ):ℤ:=(-16:ℤ)^k
def USquare (p:ℕ):ZMod (p^2) := ∑ k ∈ Finset.range p,((2*k).choose k:ZMod (p^2))*((-16:ZMod (p^2))^k)⁻¹*(cubeInt k:ZMod (p^2))
def prefactor (p:ℕ):ZMod (p^2):=2*((2*p).choose p:ZMod (p^2))*((4:ZMod (p^2))^p)⁻¹
theorem rawQ (p h:ℕ) (hp:3 < p) (hh:2*h+1=p) :
    (∑ k ∈ Finset.range p,∑ j ∈ Finset.range p,(rawNum p h k j:ℚ)/(rawDen p h k j:ℚ))=uQ (p-1):=by
  rw [reciprocal_rectangular,show p-1+1=p by omega,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hs:=slot_rational p h j hh
  have he:(slotDen h j:ℚ)≠0:=by unfold slotDen; split <;> positivity
  have h4:(4:ℚ)^p≠0:=pow_ne_zero _ (by norm_num)
  have hm:(-4:ℚ)^k≠0:=pow_ne_zero _ (by norm_num)
  have hb:(bInt k j:ℚ)=bshift k j:=by unfold bInt bshift; split <;> simp_all
  unfold rawNum rawDen centralNorm mc
  push_cast
  rw [hb]
  calc
    _ = (2*((2*p).choose p:ℚ)/4^p)*(((3*k).choose k:ℚ)*((2*k).choose k:ℚ)/(-4:ℚ)^k)*((p-1).choose j:ℚ)*bshift k j*((slotNum p h j:ℚ)/(slotDen h j:ℚ)):=by field_simp [he,h4,hm] <;> ring
    _ = _:=by
      rw [hs]
      field_simp [h4,hm,show (2*(j:ℚ)+1)≠0 by positivity] <;> push_cast [Nat.cast_sub (show 1 ≤ p by omega)] <;> ring
theorem uQ_rectangle (p:ℕ) (hp:0 < p) :
    (∑ k ∈ Finset.range p,∑ j ∈ Finset.range p,(uNum k j:ℚ)/(uDen k:ℚ))=uQ (p-1):=by
  unfold uQ
  rw [show p-1+1=p by omega]
  apply Finset.sum_congr rfl; intro k hk
  have hu:(uDen k:ℚ)≠0:=by unfold uDen; push_cast; exact pow_ne_zero _ (by norm_num)
  simp only [uNum,Int.cast_ite,Int.cast_zero,ite_div,zero_div]
  rw [Finset.sum_ite_eq'] <;> simp [show 0∈Finset.range p from Finset.mem_range.mpr hp, uDen,cubeInt,centralNorm]
  have he:(-16:ℚ)^k=4^k*(-4:ℚ)^k:=by rw [←mul_pow]; norm_num
  rw [he]
  field_simp <;> ring
theorem raw_rectangle_transfer (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    USquare p=prefactor p*rawRect p h:=by
  have h2:IsUnit (2:ZMod (p^2)):=by simpa using small_square_unit p 2 (by omega) (by decide)
  have h4:IsUnit (4:ZMod (p^2)):=by convert h2.pow 2 using 1 <;> norm_num
  have hm4:IsUnit (-4:ZMod (p^2)):=by simpa using h4.neg
  have hm16:IsUnit (-16:ZMod (p^2)):=by convert (h4.pow 2).neg using 1 <;> norm_num
  let v:ℕ → ℕ → ZMod (p^2):=fun k j => (uDen k:ZMod (p^2))⁻¹
  let w:ℕ → ℕ → ZMod (p^2):=fun k j => ((4:ZMod (p^2))^p)⁻¹*((-4:ZMod (p^2))^k)⁻¹*(slotDen h j:ZMod (p^2))⁻¹
  have hv (k:ℕ) (hk:k < p) (j:ℕ) (hj:j < p):(uDen k:ZMod (p^2))*v k j=1:=by
    simp only [v,uDen,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
    exact ZMod.mul_inv_of_unit _ (hm16.pow k)
  have hw (k:ℕ) (hk:k < p) (j:ℕ) (hj:j < p):(rawDen p h k j:ZMod (p^2))*w k j=1:=by
    have hu:=ZMod.mul_inv_of_unit _ (slot_den_unit p h j hp hh (by omega))
    have h4' := ZMod.mul_inv_of_unit _ (h4.pow p)
    have hm4' := ZMod.mul_inv_of_unit _ (hm4.pow k)
    simp only [rawDen,w,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
    calc
      _ = (((4:ZMod (p^2))^p)*((4:ZMod (p^2))^p)⁻¹)*(((-4:ZMod (p^2))^k)*((-4:ZMod (p^2))^k)⁻¹)*((slotDen h j:ZMod (p^2))*(slotDen h j:ZMod (p^2))⁻¹):=by ring
      _ = _:=by rw [h4',hm4',hu,mul_one,mul_one]
  have hd (k:ℕ) (hk:k < p) (j:ℕ) (hj:j < p):uDen k≠0:=pow_ne_zero _ (by norm_num)
  have he (k:ℕ) (hk:k < p) (j:ℕ) (hj:j < p):rawDen p h k j≠0:=by
    unfold rawDen
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    unfold slotDen
    split <;> positivity
  have hq:=(uQ_rectangle p (by omega)).trans (rawQ p h hp hh).symm
  have ht:=rectangle_eq_transfer uNum (fun k _ => uDen k) (rawNum p h) (rawDen p h) v w p p hd he hv hw hq
  calc
    USquare p = ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range p,(uNum k j:ZMod (p^2))*v k j:=by
      unfold USquare
      apply Finset.sum_congr rfl; intro k hk
      simp [uNum,v,uDen,show 0∈Finset.range p from Finset.mem_range.mpr (by omega),mul_assoc,mul_comm,mul_left_comm]
    _ = _:=ht
    _ = _:=by
      unfold prefactor rawRect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hb:(bInt k j:ZMod (p^2))=bs p k j:=by unfold bInt bs; split <;> simp_all
      simp only [rawNum,w,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
      rw [hb,←slot_square]
      unfold mw
      ring
end
end N57.N40
namespace N57.N39
open N57.N21.N31 N57.N37
noncomputable section
theorem restrict_rect (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) :
    rawRect p h = ∑ k ∈ Finset.range (h+1), ∑ j ∈ Finset.range p,
      mw p k*bs p k j*slot p h j*((p-1).choose j:ZMod (p^2)):=by
  unfold rawRect
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hn
  have hk' := Finset.mem_range.mp hk
  have hlarge:h<k:=by by_contra! he; exact hn (Finset.mem_range.mpr (by omega))
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hbad:j<k
  · rw [bs_low p k j hbad]; ring
  · have hz:=mw_slot_zero p h k j hk' (by omega) (by omega)
    calc
      _ = mw p k*slot p h j*(bs p k j*((p-1).choose j:ZMod (p^2))):=by ring
      _ = 0:=by rw [hz,zero_mul]
theorem signed_extend (p h k:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hk:k ≤ h) :
    (∑ j ∈ Finset.range p,mw p k*bs p k j*slot p h j*(-1:ZMod (p^2))^j)=
    ∑ j ∈ Finset.range (3*h+1),mw p k*bs p k j*slot p h j*(-1:ZMod (p^2))^j:=by
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hn
  have hj' : p ≤ j:=by by_contra! he; exact hn (Finset.mem_range.mpr he)
  by_cases hbad:3*k<j
  · rw [bs_high p k j hbad]; ring
  · have hz:=mw_slot_zero p h k j (by omega) (by omega) (by omega)
    calc
      _ = mw p k*slot p h j*(bs p k j*(-1:ZMod (p^2))^j):=by ring
      _ = 0:=by rw [hz,zero_mul]
theorem rect_cleanup (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (hchoose:∀ j<p, reduceP p (((p-1).choose j:ZMod (p^2))-(-1:ZMod (p^2))^j)=0) :
    rawRect p h = signedRect p h +
      (((p-1).choose h:ZMod (p^2))*(-1:ZMod (p^2))^h-1)*singularC p h:=by
  rw [restrict_rect p h hp hh]
  unfold signedRect singularC
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [←signed_extend p h k hp hh (by omega)]
  let M:ZMod (p^2):=((p-1).choose h:ZMod (p^2))*(-1:ZMod (p^2))^h
  have hc:(∑ j ∈ Finset.range p, if j=h then (M-1)*(mw p k*bs p k h*(-1:ZMod (p^2))^h) else 0) =
       (M-1)*(mw p k*bs p k h*(-1:ZMod (p^2))^h):=by
    simp [show h∈Finset.range p from Finset.mem_range.mpr (by omega)]
  change _ = _ + (M-1)*(mw p k*bs p k h*(-1:ZMod (p^2))^h)
  rw [←hc,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases he:j=h
  · subst j
    simp only [slot,if_pos rfl,mul_one]
    dsimp [M]
    have hs:((-1:ZMod (p^2))^h)^2=1:=by rw [←pow_mul,mul_comm h 2,pow_mul]; norm_num
    linear_combination -(mw p k*bs p k h*((p-1).choose h:ZMod (p^2)))*hs
  · simp only [slot,if_neg he,add_zero]
    have hz:=kernel_annihilate p _ (hchoose j hj')
    linear_combination mw p k*bs p k j*((2*j+1:ℕ):ZMod (p^2))⁻¹*hz
theorem rect_reduce (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (hchoose:∀ j<p, reduceP p (((p-1).choose j:ZMod (p^2))-(-1:ZMod (p^2))^j)=0) :
    reduceP p (rawRect p h)=reduceP p (singularC p h):=by
  rw [restrict_rect p h hp hh]
  unfold singularC
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_sum]
  have hc:reduceP p (((p-1).choose h:ZMod (p^2)))=reduceP p ((-1:ZMod (p^2))^h):=by
    have he:=hchoose h (by omega)
    rwa [map_sub,sub_eq_zero] at he
  calc
    _ = ∑ j ∈ Finset.range p, if j=h then reduceP p (mw p k*bs p k h*(-1:ZMod (p^2))^h) else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases he:j=h
      · subst j; simp [map_mul,slot_reduce,hc]
      · simp only [if_neg he,map_mul,slot_reduce,if_neg he,mul_zero,zero_mul]
    _ = _:=by simp [show h∈Finset.range p from Finset.mem_range.mpr (by omega)]
end
end N57.N39
namespace N57.N35
def jet {R:Type*} [CommRing R] (f g:ℕ → R):ℕ → R
  | 0 => 0
  | k+1 => jet f g k*f k+(∏ j ∈ Finset.range k,f j)*g k
theorem nilpotent_product {R:Type*} [CommRing R] (f g:ℕ → R) (d:R) (hd:d^2=0) (n:ℕ) :
    (∏ j ∈ Finset.range n, (f j+d*g j))=(∏ j ∈ Finset.range n,f j)+d*jet f g n:=by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih]
    simp only [jet]
    calc
      _ = (∏ j ∈ Finset.range n,f j)*f n+d*(jet f g n*f n+(∏ j ∈ Finset.range n,f j)*g n)+d^2*jet f g n*g n:=by ring
      _ = _:=by rw [hd,zero_mul,zero_mul,add_zero]
theorem jet_one {R:Type*} [CommRing R] (g:ℕ → R) (n:ℕ) :
    jet (fun _ => 1) g n=∑ j ∈ Finset.range n,g j:=by
  induction n with
  | zero => simp [jet]
  | succ n ih => simp [jet,ih,Finset.sum_range_succ]
theorem first_order_product {R:Type*} [CommRing R] (g:ℕ → R) (d:R) (hd:d^2=0) (n:ℕ) :
    (∏ j ∈ Finset.range n, (1+d*g j))=1+d*∑ j ∈ Finset.range n,g j:=by
  simpa only [jet_one,Finset.prod_const_one] using nilpotent_product (fun _ => (1:R)) g d hd n
theorem two_shift_product {R:Type*} [CommRing R] (f g:ℕ → R) (d e:R)
    (hd:d^2=0) (he:e^2=0) (hde:3*d=2*e) (n:ℕ) :
    3*(∏ j ∈ Finset.range n,(f j+d*g j))-2*(∏ j ∈ Finset.range n,(f j+e*g j)) =
      ∏ j ∈ Finset.range n,f j:=by
  rw [nilpotent_product f g d hd n,nilpotent_product f g e he n]
  linear_combination jet f g n*hde
theorem two_shift_weighted_sum {R:Type*} [CommRing R] (f g:ℕ → ℕ → R) (c:ℕ → R) (m:ℕ → ℕ)
    (d e:R) (hd:d^2=0) (he:e^2=0) (hde:3*d=2*e) (n:ℕ) :
    3*(∑ k ∈ Finset.range n,c k*∏ j ∈ Finset.range (m k),(f k j+d*g k j))-
    2*(∑ k ∈ Finset.range n,c k*∏ j ∈ Finset.range (m k),(f k j+e*g k j)) =
      ∑ k ∈ Finset.range n,c k*∏ j ∈ Finset.range (m k), f k j:=by
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have h:=two_shift_product (f k) (g k) d e hd he hde (m k)
  linear_combination c k*h
theorem denominator_progressions (p h k j:ℕ) [Fact p.Prime]
    (hp:3<p) (hodd:p%2=1) (hh:2*h+1=p) (hk:k ≤ h) (hj:j<k) :
    (p ∣ 6*j+5 → 6*j+5=p) ∧ (p ∣ 6*j+7 → 6*j+7=p):=by
  constructor <;> intro hd <;> obtain ⟨a,ha⟩:=hd
  all_goals
    have ha0:a≠0:=by intro hz; simp [hz] at ha
    have ha3:a<3:=by
      by_contra! hb
      have hh:=Nat.mul_le_mul_left p hb
      omega
    have ha1:a=1:=by
      interval_cases a <;> simp_all <;> omega
    simpa [ha1] using ha
end N57.N35
namespace N57.N37
open N57.N21.N31 N57.N35
noncomputable section
def harmonic (p n:ℕ):ZMod p := ∑ j ∈ Finset.range n, ((j+1:ℕ):ZMod p)⁻¹
theorem harmonic_full_zero (p h:ℕ) [Fact p.Prime] (hh:2*h+1=p) (hp:3<p):harmonic p (2*h)=0:=by
  let f:ℕ → ZMod p:=fun j => ((j+1:ℕ):ZMod p)⁻¹
  have hr:(∑ j ∈ Finset.range (2*h), f (2*h-1-j)) = ∑ j ∈ Finset.range (2*h), f j:=by
    simpa using Finset.sum_range_reflect f (2*h)
  have he:(∑ j ∈ Finset.range (2*h), f (2*h-1-j)) = -(∑ j ∈ Finset.range (2*h), f j):=by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hn:((2*h-1-j+1:ℕ):ZMod p) = -((j+1:ℕ):ZMod p):=by
      have hs:2*h-1-j+1+(j+1)=p:=by omega
      have ht:=congrArg (fun n:ℕ => (n:ZMod p)) hs
      push_cast at ht
      rw [ZMod.natCast_self] at ht
      push_cast
      linear_combination ht
    simp only [f,hn,inv_neg]
  have h2:(2:ZMod p) ≠ 0:=by
    intro hz
    have hd:p ∣ 2:=(ZMod.natCast_eq_zero_iff 2 p).mp hz
    have:=Nat.le_of_dvd (by decide:0<2) hd
    omega
  have hs:(2:ZMod p)*(∑ j ∈ Finset.range (2*h), f j)=0:=by linear_combination he-hr
  exact (mul_eq_zero.mp hs).resolve_left h2
theorem pair_sum {R:Type*} [AddCommMonoid R] (f:ℕ → R) (h:ℕ) :
    (∑ j ∈ Finset.range (2*h), f j)=∑ j ∈ Finset.range h,(f (2*j)+f (2*j+1)):=by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+1+1 by omega,Finset.sum_range_succ (f:=f),Finset.sum_range_succ (f:=f),ih,Finset.sum_range_succ]
    ac_rfl
theorem alternating_harmonic (p h:ℕ) [Fact p.Prime] (hh:2*h+1=p) (hp:3<p) :
    (∑ j ∈ Finset.range (2*h), (-1:ZMod p)^j*((j+1:ℕ):ZMod p)⁻¹) = -harmonic p h:=by
  let f:ℕ → ZMod p:=fun j => ((j+1:ℕ):ZMod p)⁻¹
  have heven:(∑ j ∈ Finset.range h, f (2*j+1)) = (2:ZMod p)⁻¹*harmonic p h:=by
    unfold harmonic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he:2*j+1+1=2*(j+1):=by omega
    change ((2*j+1+1:ℕ):ZMod p)⁻¹ = _
    rw [he,Nat.cast_mul]
    change ((2:ZMod p)*((j+1:ℕ):ZMod p))⁻¹ = _
    first
    | exact?
    | solve | simp [mul_inv_rev, mul_comm] | simp [mul_inv, mul_comm]
  have hall:=harmonic_full_zero p h hh hp
  change (∑ j ∈ Finset.range (2*h), f j)=0 at hall
  rw [pair_sum f,Finset.sum_add_distrib,heven] at hall
  change (∑ j ∈ Finset.range (2*h), (-1:ZMod p)^j*f j) = _
  rw [pair_sum]
  have he:(∑ j ∈ Finset.range h,((-1:ZMod p)^(2*j)*f (2*j)+(-1:ZMod p)^(2*j+1)*f (2*j+1)))=
      ∑ j ∈ Finset.range h, (f (2*j)-f (2*j+1)):=by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ,pow_mul]
    norm_num <;> ring
  rw [he,Finset.sum_sub_distrib,heven]
  have h2:(2:ZMod p) ≠ 0:=by
    intro hz
    have hd:p ∣ 2:=(ZMod.natCast_eq_zero_iff 2 p).mp hz
    have:=Nat.le_of_dvd (by decide:0<2) hd
    omega
  have h2inv:=mul_inv_cancel₀ h2
  linear_combination hall - harmonic p h*h2inv
theorem harmonic_product (p h:ℕ) [Fact p.Prime] (s:ZMod (p^2)) :
    (∏ j ∈ Finset.range h, (1+(p:ZMod (p^2))*(s*((j+1:ℕ):ZMod (p^2))⁻¹))) =
      1+(p:ZMod (p^2))*(s*∑ j ∈ Finset.range h, ((j+1:ℕ):ZMod (p^2))⁻¹):=by
  rw [first_order_product _ _ (p_square_zero p), ← Finset.mul_sum]
end
end N57.N37
namespace N57.N38
open N57.N21.N31 N57.N35
noncomputable section
theorem solve_unit {R:Type*} [CommRing R] (a b c d:R)
    (h:a*b=c) (hi:b*d=1):a=c*d:=by
  calc
    a = a*(b*d):=by rw [hi,mul_one]
    _ = c*d:=by rw [←mul_assoc,h]
theorem choose_signed_step (p j:ℕ) [Fact p.Prime] (hj:j+1<p) :
    ((p-1).choose (j+1):ZMod (p^2))*(-1:ZMod (p^2))^(j+1) =
    ((p-1).choose j:ZMod (p^2))*(-1:ZMod (p^2))^j *
      (1-(p:ZMod (p^2))*((j+1:ℕ):ZMod (p^2))⁻¹):=by
  have h:=Nat.choose_succ_right_eq (p-1) j
  have hc:=congrArg (fun n:ℕ => (n:ZMod (p^2))) h
  push_cast at hc
  have hn:((p-1-j:ℕ):ZMod (p^2))=(p:ZMod (p^2))-((j+1:ℕ):ZMod (p^2)):=by
    have hN:p-1-j+(j+1)=p:=by omega
    have hc' := congrArg (fun n:ℕ => (n:ZMod (p^2))) hN
    push_cast at hc' ⊢
    linear_combination hc'
  rw [hn] at hc
  have hu:=ZMod.mul_inv_of_unit ((j+1:ℕ):ZMod (p^2)) (small_square_unit p (j+1) hj (by omega))
  have he:=solve_unit _ _ _ _ hc (by simpa using hu)
  rw [he]
  simp only [pow_succ, Nat.cast_add, Nat.cast_one]
  push_cast at hu
  linear_combination ((p-1).choose j:ZMod (p^2))*(-1:ZMod (p^2))^j*hu
theorem signed_choose_product (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    ((p-1).choose n:ZMod (p^2))*(-1:ZMod (p^2))^n =
    ∏ j ∈ Finset.range n,(1-(p:ZMod (p^2))*((j+1:ℕ):ZMod (p^2))⁻¹):=by
  induction n with
  | zero => simp
  | succ n ih => rw [choose_signed_step p n hn,ih (by omega),Finset.prod_range_succ]
def Hsq (p n:ℕ):ZMod (p^2) := ∑ j ∈ Finset.range n, ((j+1:ℕ):ZMod (p^2))⁻¹
theorem signed_choose_linear (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    ((p-1).choose n:ZMod (p^2))*(-1:ZMod (p^2))^n = 1-(p:ZMod (p^2))*Hsq p n:=by
  rw [signed_choose_product p n hn]
  simp only [sub_eq_add_neg,←mul_neg]
  rw [first_order_product _ _ (p_square_zero p)]
  simp [Hsq,Finset.sum_neg_distrib,sub_eq_add_neg]
theorem signed_choose_mod (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    reduceP p (((p-1).choose n:ZMod (p^2))*(-1:ZMod (p^2))^n)=1:=by
  rw [signed_choose_linear p n hn]
  simp [map_sub,map_mul,map_natCast,ZMod.natCast_self]
theorem rising_choose_step (p j:ℕ) [Fact p.Prime] (hj:j+1<p) :
    ((p+j+1).choose (j+1):ZMod (p^2)) =
      ((p+j).choose j:ZMod (p^2))*(1+(p:ZMod (p^2))*((j+1:ℕ):ZMod (p^2))⁻¹):=by
  have h:=Nat.choose_mul_succ_eq (p+j) p
  rw [show p+j+1-p=j+1 by omega] at h
  have hs:(p+j).choose p=(p+j).choose j:=by
    calc
      _ = (p+j).choose (p+j-p):=by first | exact Nat.choose_symm (by omega) | exact (Nat.choose_symm (by omega)).symm
      _ = _:=by rw [show p+j-p=j by omega]
  have ht:(p+j+1).choose p=(p+j+1).choose (j+1):=by
    calc
      _ = (p+j+1).choose (p+j+1-p):=by first | exact Nat.choose_symm (by omega) | exact (Nat.choose_symm (by omega)).symm
      _ = _:=by rw [show p+j+1-p=j+1 by omega]
  rw [hs,ht] at h
  have hc:=congrArg (fun n:ℕ => (n:ZMod (p^2))) h.symm
  push_cast at hc
  have hu:=ZMod.mul_inv_of_unit ((j+1:ℕ):ZMod (p^2)) (small_square_unit p (j+1) hj (by omega))
  have he:=solve_unit _ _ _ _ hc (by simpa using hu)
  rw [he]
  push_cast at hu ⊢
  linear_combination ((p+j).choose j:ZMod (p^2))*hu
theorem rising_choose_product (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    ((p+n).choose n:ZMod (p^2)) = ∏ j ∈ Finset.range n,(1+(p:ZMod (p^2))*((j+1:ℕ):ZMod (p^2))⁻¹):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show p+(n+1)=p+n+1 by omega, rising_choose_step p n hn,ih (by omega),Finset.prod_range_succ]
theorem rising_choose_linear (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    ((p+n).choose n:ZMod (p^2))=1+(p:ZMod (p^2))*Hsq p n:=by
  rw [rising_choose_product p n hn,first_order_product _ _ (p_square_zero p)]
  rfl
theorem central_twice (p:ℕ) (hp:0<p):(2*p).choose p=2*(2*p-1).choose (p-1):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
  have h:(2*(n+1)-1).choose (n+1)=(2*(n+1)-1).choose n:=by
    calc
      _ = (2*(n+1)-1).choose (2*(n+1)-1-(n+1)):=by first | exact Nat.choose_symm (by omega) | exact (Nat.choose_symm (by omega)).symm
      _ = _:=by rw [show 2*(n+1)-1-(n+1)=n by omega]
  calc
    (2*(n+1)).choose (n+1) = ((2*(n+1)-1)+1).choose (n+1):=by congr 1 <;> omega
    _ = (2*(n+1)-1).choose n + (2*(n+1)-1).choose (n+1):=Nat.choose_succ_succ _ _
    _ = _:=by rw [h,show n+1-1=n by omega] <;> simp only [Nat.succ_eq_add_one] <;> ring
theorem inner_binomial (p:ℕ) (hp:0<p) :
    2^p=2+∑ j ∈ Finset.range (p-1),p.choose (j+1):=by
  have h:=Nat.sum_range_choose p
  rw [show p+1=(p-1+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ'] at h
  rw [show p-1+1=p by omega,Nat.choose_zero_right,Nat.choose_self] at h
  omega
theorem inner_choose_factor (p j:ℕ) (hp:0<p) :
    p.choose (j+1)*(j+1)=p*(p-1).choose j:=by
  have h:=Nat.choose_mul_succ_eq (p-1) j
  rw [show p-1+1=p by omega] at h
  calc
    _ = p.choose j*(p-j):=Nat.choose_succ_right_eq p j
    _ = _:=by rw [←h,mul_comm]
theorem inner_choose_linear (p j:ℕ) [Fact p.Prime] (hj:j+1<p) :
    (p.choose (j+1):ZMod (p^2)) =
      (p:ZMod (p^2))*(-1:ZMod (p^2))^j*((j+1:ℕ):ZMod (p^2))⁻¹:=by
  have hh:=congrArg (fun n:ℕ => (n:ZMod (p^2))) (inner_choose_factor p j (by omega))
  push_cast at hh
  have hu:=ZMod.mul_inv_of_unit ((j+1:ℕ):ZMod (p^2)) (small_square_unit p (j+1) hj (by omega))
  have he:=solve_unit _ _ _ _ hh (by simpa using hu)
  have hs:=signed_choose_linear p j (by omega)
  have hsign:((-1:ZMod (p^2))^j)^2=1:=by rw [←pow_mul, mul_comm j 2,pow_mul]; norm_num
  have hz:=p_square_zero p
  rw [he]
  push_cast at hu ⊢
  have hpchoose:(p:ZMod (p^2))*((p-1).choose j:ZMod (p^2))=(p:ZMod (p^2))*(-1:ZMod (p^2))^j:=by
    linear_combination (p:ZMod (p^2))*(-1:ZMod (p^2))^j*hs-(p:ZMod (p^2))*((p-1).choose j:ZMod (p^2))*hsign-(-1:ZMod (p^2))^j*Hsq p j*hz
  rw [hpchoose]
end
end N57.N38
namespace N57.N38
open N57.N21.N31 N57.N37
noncomputable section
theorem reduce_Hsq (p n:ℕ) [Fact p.Prime] (hn:n<p):reduceP p (Hsq p n)=N57.N37.harmonic p n:=by
  unfold Hsq N57.N37.harmonic
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [reduce_inv p _ (small_square_unit p (j+1) (by omega) (by omega)),map_natCast]
def Asq (p n:ℕ):ZMod (p^2) := ∑ j ∈ Finset.range n, (-1:ZMod (p^2))^j*((j+1:ℕ):ZMod (p^2))⁻¹
theorem reduce_Asq (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    reduceP p (Asq p n)=∑ j ∈ Finset.range n,(-1:ZMod p)^j*((j+1:ℕ):ZMod p)⁻¹:=by
  unfold Asq
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [map_mul,map_pow,map_neg,map_one,reduce_inv p _ (small_square_unit p (j+1) (by omega) (by omega)),map_natCast]
theorem babbage (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) :
    ((2*p).choose p:ZMod (p^2))=2:=by
  have hz:reduceP p (Hsq p (p-1))=0:=by
    rw [reduce_Hsq p _ (by omega),show p-1=2*h by omega,harmonic_full_zero p h hh hp]
  have hz' := kernel_annihilate p _ hz
  have hr:=rising_choose_linear p (p-1) (by omega)
  rw [hz',add_zero,show p+(p-1)=2*p-1 by omega] at hr
  rw [central_twice p (by omega),Nat.cast_mul,hr,mul_one]
  norm_num
theorem power_two_linear (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) :
    (2:ZMod (p^2))^p=2-(p:ZMod (p^2))*Hsq p h:=by
  have hnat:=congrArg (fun n:ℕ => (n:ZMod (p^2))) (inner_binomial p (by omega))
  push_cast at hnat
  have hs:(∑ j ∈ Finset.range (p-1),(p.choose (j+1):ZMod (p^2)))=(p:ZMod (p^2))*Asq p (p-1):=by
    unfold Asq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [inner_choose_linear p j (by omega)]
    ring
  rw [hs] at hnat
  have hzero:reduceP p (Asq p (p-1)+Hsq p h)=0:=by
    rw [map_add,reduce_Asq p _ (by omega),reduce_Hsq p h (by omega),show p-1=2*h by omega,alternating_harmonic p h hh hp,neg_add_cancel]
  have hz:=kernel_annihilate p _ hzero
  linear_combination hnat+hz
theorem morley_square (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) :
    ((p-1).choose h:ZMod (p^2))*(-1:ZMod (p^2))^h=(4:ZMod (p^2))^(p-1):=by
  have hu:=ZMod.mul_inv_of_unit (2:ZMod (p^2)) (by simpa using small_square_unit p 2 (by omega) (by decide))
  have ht:=power_two_linear p h hp hh
  rw [show (2:ZMod (p^2))^p=(2:ZMod (p^2))^(p-1)*2 by rw [←pow_succ,show p-1+1=p by omega]] at ht
  have ht' : (2:ZMod (p^2))^(p-1) = 1-(p:ZMod (p^2))*Hsq p h*(2:ZMod (p^2))⁻¹:=by
    calc
      _ = (2:ZMod (p^2))^(p-1)*(2*(2:ZMod (p^2))⁻¹):=by rw [hu,mul_one]
      _ = _:=by rw [←mul_assoc,ht]; linear_combination hu
  rw [signed_choose_linear p h (by omega),show (4:ZMod (p^2))^(p-1)=((2:ZMod (p^2))^(p-1))^2 by rw [←pow_mul, mul_comm (p-1) 2,pow_mul]; norm_num]
  rw [ht']
  have hz:=p_square_zero p
  linear_combination (p:ZMod (p^2))*Hsq p h*hu-(Hsq p h*(2:ZMod (p^2))⁻¹)^2*hz
end
end N57.N38
namespace N57.N41
open N57.N21.N31 N57.N37 N57.N38 N57.N39
noncomputable section
theorem choose_reduce_diff (p j:ℕ) [Fact p.Prime] (hj:j < p) :
    reduceP p (((p-1).choose j:ZMod (p^2))-(-1:ZMod (p^2))^j)=0:=by
  have hs:=signed_choose_mod p j hj
  have hu:((-1:ZMod (p^2))^j)^2=1:=by rw [←pow_mul,mul_comm j 2,pow_mul]; norm_num
  have hv:(reduceP p ((-1:ZMod (p^2))^j))^2=1:=by
    rw [←map_pow,hu,map_one]
  rw [map_mul] at hs
  rw [map_sub]
  linear_combination (reduceP p ((-1:ZMod (p^2))^j))*hs - (reduceP p ((p-1).choose j:ZMod (p^2)))*hv
theorem correction_eliminated (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (A U:ZMod (p^2))
    (hAM:A*(((p-1).choose h:ZMod (p^2))*(-1:ZMod (p^2))^h)=1)
    (hU:U=A*rawRect p h):U=signedRect p h:=by
  let M:ZMod (p^2):=((p-1).choose h:ZMod (p^2))*(-1:ZMod (p^2))^h
  have hM:reduceP p M=1:=signed_choose_mod p h (by omega)
  have hA:reduceP p A=1:=by
    have hv:=congrArg (reduceP p) hAM
    rw [map_mul,map_one] at hv
    change reduceP p A*reduceP p M=1 at hv
    simpa [hM] using hv
  have hc:=rect_reduce p h hp hh (fun j hj => choose_reduce_diff p j hj)
  have hUR:reduceP p U=reduceP p (rawRect p h):=by rw [hU,map_mul,hA,one_mul]
  apply singular_correction p A M U (signedRect p h) (singularC p h) hAM hM (hc.symm.trans hUR.symm)
  rw [hU,rect_cleanup p h hp hh (fun j hj => choose_reduce_diff p j hj)]
theorem concrete_AM (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    (2*((2*p).choose p:ZMod (p^2))*((4:ZMod (p^2))^p)⁻¹)*
      (((p-1).choose h:ZMod (p^2))*(-1:ZMod (p^2))^h)=1:=by
  rw [babbage p h hp hh,morley_square p h hp hh]
  have h2:IsUnit (2:ZMod (p^2)):=by simpa using small_square_unit p 2 (by omega) (by decide)
  have h4:IsUnit (4:ZMod (p^2)):=by convert h2.pow 2 using 1 <;> norm_num
  calc
    _ = ((4:ZMod (p^2))*4^(p-1))*((4:ZMod (p^2))^p)⁻¹:=by ring
    _ = (4:ZMod (p^2))^p*((4:ZMod (p^2))^p)⁻¹:=by rw [←pow_succ',show p-1+1=p by omega]
    _ = 1:=ZMod.mul_inv_of_unit _ (h4.pow p)
end
end N57.N41
namespace N57.N41
open N57.N40 N57.N39
noncomputable section
theorem U_signed (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p):USquare p=signedRect p h:=by
  exact correction_eliminated p h hp hh (prefactor p) (USquare p) (concrete_AM p h hp hh) (raw_rectangle_transfer p h hp hh)
end
end N57.N41
namespace N57.N39
open N57.N21.N31 N57.N35
noncomputable section
def numeratorFactor (j:ℕ):ℕ :=
  if j%3=0 then 6*(j/3)+3 else if j%3=1 then 6*(j/3)+2 else 6*(j/3)+4
def dixonNumerator (p k:ℕ) (d:ZMod (p^2)):ZMod (p^2) :=
  ∏ j ∈ Finset.range (3*k),(((numeratorFactor j:ℕ):ZMod (p^2))+6*d)
theorem triple_product {R:Type*} [CommMonoid R] (f:ℕ → R) (k:ℕ) :
    (∏ j ∈ Finset.range (3*k),f j)=∏ j ∈ Finset.range k,(f (3*j)*f (3*j+1)*f (3*j+2)):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1)=3*k+1+1+1 by omega, Finset.prod_range_succ (f:=f),Finset.prod_range_succ (f:=f),Finset.prod_range_succ (f:=f),ih,Finset.prod_range_succ]
    ac_rfl
theorem numerator_split (p k:ℕ) (d:ZMod (p^2)) :
    dixonNumerator p k d = ∏ j ∈ Finset.range k,
    (((6*j+3:ℕ):ZMod (p^2))+6*d)*(((6*j+2:ℕ):ZMod (p^2))+6*d)*(((6*j+4:ℕ):ZMod (p^2))+6*d):=by
  unfold dixonNumerator
  rw [triple_product]
  apply Finset.prod_congr rfl
  intro j hj
  have h0:3*j%3=0:=by omega
  have h1:(3*j+1)%3=1:=by omega
  have h2:(3*j+2)%3=2:=by omega
  have h3:(3*j)/3=j:=by omega
  have h4:(3*j+1)/3=j:=by omega
  have h5:(3*j+2)/3=j:=by omega
  simp [numeratorFactor,h0,h1,h2,h3,h4,h5]
def stripP (p a:ℕ):ℕ:=if a=p then 1 else a
def dixonDen (p k:ℕ):ℕ :=
  6^k*k.factorial*∏ j ∈ Finset.range k,stripP p (6*j+5)*stripP p (6*j+7)
def hasHit (p k:ℕ):Prop:=∃ j<k, 6*j+5=p ∨ 6*j+7=p
theorem dixonDen_unit (p h k:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hk:k ≤ h) :
    IsUnit (dixonDen p k:ZMod (p^2)):=by
  have h2:IsUnit (2:ZMod (p^2)):=by simpa using small_square_unit p 2 (by omega) (by decide)
  have h3:IsUnit (3:ZMod (p^2)):=by simpa using small_square_unit p 3 hp (by decide)
  have h6:IsUnit (6:ZMod (p^2)):=by convert h2.mul h3 using 1 <;> norm_num
  have hu (a:ℕ) (ha:p∣a → a=p):IsUnit (stripP p a:ZMod (p^2)):=by
    by_cases he:a=p
    · simp [stripP,he]
    · rw [stripP,if_neg he]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).2 (fun hd=>he (ha hd))
  unfold dixonDen
  push_cast
  apply IsUnit.mul ((h6.pow k).mul (factorial_square_unit p k (by omega)))
  have hunit (j:ℕ) (hj:j < k):IsUnit ((stripP p (6*j+5):ZMod (p^2))*(stripP p (6*j+7):ZMod (p^2))):=by
    have hd:=denominator_progressions p h k j hp (by omega) hh hk hj
    exact (hu _ hd.1).mul (hu _ hd.2)
  have aux (n:ℕ) (hn:n ≤ k):IsUnit (∏ j ∈ Finset.range n, (stripP p (6*j+5):ZMod (p^2))*(stripP p (6*j+7):ZMod (p^2))):=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact (ih (by omega)).mul (hunit n (by omega))
  exact aux k (by omega)
noncomputable def scale (p k:ℕ):ZMod (p^2):=by
  classical
  exact if hasHit p k then 1 else p
def Fsquare (p h:ℕ) (d:ZMod (p^2)):ZMod (p^2) :=
  ∑ k ∈ Finset.range (h+1), (scale p k*(dixonDen p k:ZMod (p^2))⁻¹)*dixonNumerator p k d
theorem dixon_interpolation (p h:ℕ) (d e:ZMod (p^2))
    (hd:d^2=0) (he:e^2=0) (hde:3*d=2*e) :
    3*Fsquare p h d-2*Fsquare p h e=Fsquare p h 0:=by
  unfold Fsquare dixonNumerator
  simpa only [mul_zero,zero_add,add_zero,mul_comm d (6:ZMod (p^2)),mul_comm e (6:ZMod (p^2))] using
    two_shift_weighted_sum (fun _ j => ((numeratorFactor j:ℕ):ZMod (p^2))) (fun _ _ => (6:ZMod (p^2)))
      (fun k => scale p k*(dixonDen p k:ZMod (p^2))⁻¹) (fun k=>3*k) d e hd he hde (h+1)
end
end N57.N39
namespace N57.N40
open N57.N23
noncomputable section
def shiftedQ (k:ℕ) (d:ℚ):ℚ :=
  rise (1/2+d) k*rise (1/3+d) k*rise (2/3+d) k /
    ((k.factorial:ℚ)*rise (5/6) k*rise (7/6) k)
def FQ (p h:ℕ) (d:ℚ):ℚ:=(p:ℚ)*∑ k ∈ Finset.range (h+1), shiftedQ k d
theorem six_rise (a:ℚ) (n:ℕ):(6:ℚ)^n*rise a n=∏ j ∈ Finset.range n,(6*a+6*(j:ℚ)):=by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [pow_succ,rise_succ,Finset.prod_range_succ,←ih]; ring
theorem shiftedQ_cleared (k:ℕ) (d:ℚ) :
    shiftedQ k d=
      (∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*d)*(6*(j:ℚ)+2+6*d)*(6*(j:ℚ)+4+6*d)) /
        (6^k*(k.factorial:ℚ)*(∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7))):=by
  have he (a:ℚ):(∏ j ∈ Finset.range k,(6*a+6*(j:ℚ)))=(6:ℚ)^k*rise a k:=(six_rise a k).symm
  have hN:(∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*d)*(6*(j:ℚ)+2+6*d)*(6*(j:ℚ)+4+6*d))=
      ((6:ℚ)^k*rise (1/2+d) k)*((6:ℚ)^k*rise (1/3+d) k)*((6:ℚ)^k*rise (2/3+d) k):=by
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    congr 1
    · congr 1
      · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
      · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
    · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
  have hD:(∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7))=
      ((6:ℚ)^k*rise (5/6) k)*((6:ℚ)^k*rise (7/6) k):=by
    rw [Finset.prod_mul_distrib]
    congr 1 <;> rw [←he] <;> apply Finset.prod_congr rfl <;> intro j hj <;> ring
  have h5:=rise_nonzero (5/6) k (fun j _ => by positivity)
  have h7:=rise_nonzero (7/6) k (fun j _ => by positivity)
  have hf:(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have h6:(6:ℚ)^k≠0:=pow_ne_zero _ (by norm_num)
  unfold shiftedQ
  rw [hN,hD]
  field_simp [h5,h7,hf,h6] <;> ring
end
end N57.N40
namespace N57.N41
open N57.N21.N31 N57.N39
noncomputable section
open Classical
def fullProgression (k:ℕ):ℕ := ∏ j ∈ Finset.range k,(6*j+5)*(6*j+7)
def shortProgression (p k:ℕ):ℕ := ∏ j ∈ Finset.range k,stripP p (6*j+5)*stripP p (6*j+7)
theorem unique_hit (p j l:ℕ) (hj:6*j+5=p ∨ 6*j+7=p) (hl:6*l+5=p ∨ 6*l+7=p):j=l:=by
  rcases hj with hj|hj <;> rcases hl with hl|hl <;> omega
theorem hit_succ (p k:ℕ):hasHit p (k+1) ↔ hasHit p k ∨ (6*k+5=p ∨ 6*k+7=p):=by
  constructor
  · rintro ⟨j,hj,he⟩
    by_cases h:j=k
    · exact Or.inr (by simpa [h] using he)
    · exact Or.inl ⟨j,by omega,he⟩
  · rintro (⟨j,hj,he⟩|he)
    · exact ⟨j,by omega,he⟩
    · exact ⟨k,by omega,he⟩
theorem progression_strip (p k:ℕ) :
    fullProgression k=(if hasHit p k then p else 1)*shortProgression p k:=by
  classical
  induction k with
  | zero => simp [fullProgression,shortProgression,hasHit]
  | succ k ih =>
    unfold fullProgression shortProgression
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    change fullProgression k*((6*k+5)*(6*k+7)) =
      (if hasHit p (k+1) then p else 1)*(shortProgression p k*(stripP p (6*k+5)*stripP p (6*k+7)))
    rw [ih,hit_succ]
    by_cases h:hasHit p k
    · obtain ⟨j,hj,he⟩:=h
      have h5:6*k+5≠p:=fun hh => by have:=unique_hit p j k he (Or.inl hh); omega
      have h7:6*k+7≠p:=fun hh => by have:=unique_hit p j k he (Or.inr hh); omega
      simp [show hasHit p k from ⟨j,hj,he⟩,stripP,h5,h7] <;> ring
    · by_cases h5:6*k+5=p
      · have h7:6*k+7≠p:=by omega
        simp [h,stripP,h5,h7] <;> ring
      · by_cases h7:6*k+7=p
        · simp [h,stripP,h5,h7] <;> ring
        · simp [h,stripP,h5,h7] <;> ring
theorem den_strip (p k:ℕ) :
    6^k*k.factorial*fullProgression k=(if hasHit p k then p else 1)*dixonDen p k:=by
  classical
  rw [progression_strip]
  unfold dixonDen shortProgression
  ring
noncomputable def integerNumerator (p k:ℕ) (e:ℤ):ℤ:=by
  classical
  exact (if hasHit p k then 1 else (p:ℤ))*
      ∏ j ∈ Finset.range k,((6*(j:ℤ)+3+e)*(6*(j:ℤ)+2+e)*(6*(j:ℤ)+4+e))
theorem integer_num_square (p k:ℕ) (e:ℤ) (d:ZMod (p^2)) (hd:6*d=(e:ZMod (p^2))) :
    (integerNumerator p k e:ZMod (p^2))=scale p k*dixonNumerator p k d:=by
  classical
  rw [numerator_split,hd]
  unfold integerNumerator scale
  push_cast
  congr 1 <;> (first | (split <;> simp_all) | (apply Finset.prod_congr rfl; intro j hj; push_cast <;> ring) | rfl)
theorem denominator_nonzero (p k:ℕ):dixonDen p k≠0:=by
  unfold dixonDen
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.factorial_ne_zero _))
  have h (j:ℕ):stripP p (6*j+5)*stripP p (6*j+7) ≠ 0:=by
    unfold stripP
    split <;> split <;> positivity
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ]; exact mul_ne_zero ih (h k)
end
end N57.N41
namespace N57.N41
open N57.N21.N31 N57.N39 N57.N40
open Classical
noncomputable section
theorem integer_fraction_exact (p k:ℕ) (e:ℤ) (hp:0 < p) :
    (integerNumerator p k e:ℚ)/(dixonDen p k:ℚ)=(p:ℚ)*shiftedQ k ((e:ℚ)/6):=by
  have hden:=congrArg (fun n:ℕ => (n:ℚ)) (den_strip p k)
  push_cast at hden
  have hD:(dixonDen p k:ℚ) ≠ 0:=by exact_mod_cast denominator_nonzero p k
  have hpQ:(p:ℚ) ≠ 0:=by positivity
  have hprod:(fullProgression k:ℚ) = ∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7):=by
    unfold fullProgression
    push_cast <;> rfl
  have hN:(integerNumerator p k e:ℚ) = (if hasHit p k then 1 else (p:ℚ)) *
      (∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*((e:ℚ)/6))*(6*(j:ℚ)+2+6*((e:ℚ)/6))*(6*(j:ℚ)+4+6*((e:ℚ)/6))):=by
    unfold integerNumerator
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [shiftedQ_cleared,←hprod,hden,hN]
  by_cases h:hasHit p k <;> simp [h] <;> field_simp [hpQ,hD] <;> ring
theorem FQ_integer_fraction (p h:ℕ) (e:ℤ) (hp:0 < p) :
    FQ p h ((e:ℚ)/6) = ∑ k ∈ Finset.range (h+1),(integerNumerator p k e:ℚ)/(dixonDen p k:ℚ):=by
  unfold FQ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (integer_fraction_exact p k e hp).symm
theorem Fsquare_integer_fraction (p h:ℕ) (e:ℤ) (d:ZMod (p^2)) (hd:6*d=(e:ZMod (p^2))) :
    Fsquare p h d = ∑ k ∈ Finset.range (h+1),(integerNumerator p k e:ZMod (p^2))*(dixonDen p k:ZMod (p^2))⁻¹:=by
  unfold Fsquare
  apply Finset.sum_congr rfl
  intro k hk
  rw [integer_num_square p k e d hd]
  ring
end
end N57.N41
namespace N57.N37
open N57.N34
noncomputable section
theorem reciprocal_beta_row (k:ℕ) :
    (multiK k/(-4:ℚ)^k)*∑ t ∈ Finset.range (2*k+1),
      (-1:ℚ)^(k+t)*((2*k).choose t:ℚ)/(2*((k:ℚ)+t)+1) = recipFact k:=by
  rw [← beta_to_factorial]
  have hpow:(-4:ℚ)^k=(-1:ℚ)^k*4^k:=by rw [← mul_pow]; norm_num
  rw [hpow, N57.N23.beta,Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [pow_add]
  have h1:(-1:ℚ)^k ≠ 0:=pow_ne_zero _ (by norm_num)
  have h4:(4:ℚ)^k ≠ 0:=pow_ne_zero _ (by norm_num)
  have h2:(k:ℚ)+1/2+(t:ℚ) ≠ 0:=by positivity
  have h3:2*((k:ℚ)+t)+1 ≠ 0:=by positivity
  field_simp [h1,h4,h2,h3] <;> ring
end
end N57.N37
namespace N57.N41
open N57.N21.N29 N57.N21.N31 N57.N34 N57.N37 N57.N39 N57.N40
noncomputable section
def signNum (p h k j:ℕ):ℤ:=((3*k).choose k:ℤ)*((2*k).choose k:ℤ)*bInt k j*(-1:ℤ)^j*slotNum p h j
def signDen (h k j:ℕ):ℤ:=(-4:ℤ)^k*slotDen h j
def hypNum (p k j:ℕ):ℤ:=if j=0 then integerNumerator p k 0 else 0
theorem signed_row_rational (p h k:ℕ) (hp:3 < p) (hh:2*h+1=p) (hk:k ≤ h) :
    (∑ j ∈ Finset.range (3*h+1),(signNum p h k j:ℚ)/(signDen h k j:ℚ))=(p:ℚ)*shiftedQ k 0:=by
  have hpow:(-4:ℚ)^k≠0:=pow_ne_zero _ (by norm_num)
  have hrow:(∑ j ∈ Finset.range (3*h+1),(signNum p h k j:ℚ)/(signDen h k j:ℚ)) =
       ∑ j ∈ Finset.range (3*h+1), (p:ℚ)*(mc k/(-4:ℚ)^k)*bshift k j*(-1:ℚ)^j/(2*(j:ℚ)+1):=by
    apply Finset.sum_congr rfl
    intro j hj
    have hs:=slot_rational p h j hh
    have hd:(slotDen h j:ℚ)≠0:=by unfold slotDen; split <;> positivity
    have hb:(bInt k j:ℚ)=bshift k j:=by unfold bInt bshift; split <;> simp_all
    unfold signNum signDen mc
    push_cast
    rw [hb]
    calc
      _ = ((3*k).choose k:ℚ)*((2*k).choose k:ℚ)*bshift k j*(-1:ℚ)^j/(-4:ℚ)^k*((slotNum p h j:ℚ)/(slotDen h j:ℚ)):=by field_simp [hd,hpow] <;> ring
      _ = _:=by rw [hs]; field_simp [hpow,show 2*(j:ℚ)+1≠0 by positivity] <;> ring
  rw [hrow]
  let f:ℕ → ℚ:=fun j => (p:ℚ)*(mc k/(-4:ℚ)^k)*bshift k j*(-1:ℚ)^j/(2*(j:ℚ)+1)
  let g:ℕ → ℚ:=fun t => (p:ℚ)*(mc k/(-4:ℚ)^k)*((2*k).choose t:ℚ)*(-1:ℚ)^(k+t)/(2*((k:ℚ)+t)+1)
  calc
    _ = ∑ j ∈ Finset.range (3*k+1),f j:=by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hn
      have hj' : 3*k<j:=by by_contra! hb; exact hn (Finset.mem_range.mpr (by omega))
      simp [f,bshift_zero k j hj']
    _ = ∑ j ∈ Finset.range (3*k+1),if k ≤ j then g (j-k) else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjk:k ≤ j
      · simp only [f,g,bshift,if_pos hjk,show k+(j-k)=j by omega,Nat.cast_sub hjk]
        ring
      · simp [f,bshift,hjk]
    _ = ∑ t ∈ Finset.range (2*k+1),g t:=by
      have ht:=N57.N35.range_shift_guard g k (2*k)
      rw [show k+2*k+1=3*k+1 by omega] at ht
      exact ht
    _ = (p:ℚ)*((multiK k/(-4:ℚ)^k)*∑ t ∈ Finset.range (2*k+1), (-1:ℚ)^(k+t)*((2*k).choose t:ℚ)/(2*((k:ℚ)+t)+1)):=by
      rw [←mc_factorial]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      dsimp [g]
      ring
    _ = _:=by
      rw [reciprocal_beta_row,recipFact_hyper]
      congr 1
      simp [hyperTerm,shiftedQ,N57.N23.rise,N57.N25.riseS]
theorem signed_to_dixon (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    signedRect p h=Fsquare p h 0:=by
  let v:ℕ → ℕ → ZMod (p^2):=fun k j => ((-4:ZMod (p^2))^k)⁻¹*(slotDen h j:ZMod (p^2))⁻¹
  let w:ℕ → ℕ → ZMod (p^2):=fun k j => (dixonDen p k:ZMod (p^2))⁻¹
  have h2:IsUnit (2:ZMod (p^2)):=by simpa using small_square_unit p 2 (by omega) (by decide)
  have h4:IsUnit (4:ZMod (p^2)):=by convert h2.pow 2 using 1 <;> norm_num
  have hm4:IsUnit (-4:ZMod (p^2)):=by simpa using h4.neg
  have hd (k:ℕ) (hk:k<h+1) (j:ℕ) (hj:j<3*h+1):signDen h k j≠0:=by
    unfold signDen
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    unfold slotDen
    split <;> positivity
  have he (k:ℕ) (hk:k<h+1) (j:ℕ) (hj:j<3*h+1):(dixonDen p k:ℤ)≠0:=by exact_mod_cast denominator_nonzero p k
  have hv (k:ℕ) (hk:k<h+1) (j:ℕ) (hj:j<3*h+1):(signDen h k j:ZMod (p^2))*v k j=1:=by
    have hs:=ZMod.mul_inv_of_unit _ (slot_den_unit p h j hp hh (by omega))
    have hm:=ZMod.mul_inv_of_unit _ (hm4.pow k)
    simp only [v,signDen,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
    calc
      _ = (((-4:ZMod (p^2))^k)*((-4:ZMod (p^2))^k)⁻¹)*((slotDen h j:ZMod (p^2))*(slotDen h j:ZMod (p^2))⁻¹):=by ring
      _ = _:=by rw [hm,hs,mul_one]
  have hw (k:ℕ) (hk:k<h+1) (j:ℕ) (hj:j<3*h+1):(((dixonDen p k:ℤ):ZMod (p^2)))*w k j=1:=by
    simpa [w] using ZMod.mul_inv_of_unit _ (dixonDen_unit p h k hp hh (by omega))
  have hq:(∑ k ∈ Finset.range (h+1),∑ j ∈ Finset.range (3*h+1),(signNum p h k j:ℚ)/(signDen h k j:ℚ))=
      ∑ k ∈ Finset.range (h+1),∑ j ∈ Finset.range (3*h+1),(hypNum p k j:ℚ)/(dixonDen p k:ℚ):=by
    apply Finset.sum_congr rfl
    intro k hk
    rw [signed_row_rational p h k hp hh (by have:=Finset.mem_range.mp hk; omega)]
    have ht:=integer_fraction_exact p k 0 (by omega)
    norm_num at ht
    rw [←ht]
    classical
    symm
    refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
    · intro b hb hne; simp [hypNum,hne]
    · intro hz; exact (hz (Finset.mem_range.mpr (by omega))).elim
    · simp [hypNum]
  have ht:=rectangle_eq_transfer (signNum p h) (signDen h) (hypNum p) (fun k _ => (dixonDen p k:ℤ)) v w (h+1) (3*h+1) hd he hv hw (by simpa using hq)
  calc
    signedRect p h = ∑ k ∈ Finset.range (h+1),∑ j ∈ Finset.range (3*h+1),(signNum p h k j:ZMod (p^2))*v k j:=by
      unfold signedRect
      apply Finset.sum_congr rfl; intro k hk
      apply Finset.sum_congr rfl; intro j hj
      have hb:(bInt k j:ZMod (p^2))=bs p k j:=by unfold bInt bs; split <;> simp_all
      simp only [signNum,v,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one]
      rw [hb]
      unfold mw
      rw [←slot_square]
      ring
    _ = _:=ht
    _ = Fsquare p h 0:=by
      rw [Fsquare_integer_fraction p h 0 0 (by simp)]
      apply Finset.sum_congr rfl; intro k hk
      classical
      refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
      · intro b hb hne; simp [hypNum,w,hne]
      · intro hz; exact (hz (Finset.mem_range.mpr (by omega))).elim
      · simp [hypNum,w]
theorem U_normalized (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    USquare p=Fsquare p h 0:=by
  rw [U_signed p h hp hh,signed_to_dixon p h hp hh]
end
end N57.N41
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N71.N23
def fall (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a-(j:ℚ))
def gb (a:ℚ) (n:ℕ):ℚ:=fall a n / (n.factorial:ℚ)
@[simp] theorem fall_zero (a:ℚ):fall a 0 = 1:=by simp [fall]
@[simp] theorem gb_zero (a:ℚ):gb a 0 = 1:=by simp [gb]
theorem fall_succ (a:ℚ) (n:ℕ):fall a (n+1) = fall a n*(a-n):=by
  simp [fall, Finset.prod_range_succ]
theorem fall_shift (a:ℚ) (n:ℕ):fall (a+1) (n+1) = (a+1)*fall a n:=by
  induction n with
  | zero => simp [fall_succ]
  | succ n ih =>
    rw [fall_succ (a+1) (n+1), ih, fall_succ a n]
    push_cast
    ring
theorem gb_pascal (a:ℚ) (n:ℕ):gb (a+1) (n+1) = gb a (n+1)+gb a n:=by
  have hn:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn1:(n:ℚ)+1 ≠ 0:=by positivity
  unfold gb
  rw [fall_shift, fall_succ a n, Nat.factorial_succ]
  push_cast
  field_simp [hn, hn1] <;> ring
theorem gb_nat (a n:ℕ):gb (a:ℚ) n = (a.choose n:ℚ):=by
  induction a generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      have hf:fall 0 (n+1) = 0:=by
        unfold fall
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega:0 < n+1)) (by norm_num)
      simp [gb, hf]
  | succ a ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ, gb_pascal, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring
end N57.N71.N23
open scoped BigOperators
namespace N57.N71.N23
def conv (A B:ℕ → ℚ) (n:ℕ):ℚ :=
  ∑ k ∈ Finset.range (n+1), A k*B (n-k)
theorem conv_weight (A B:ℕ → ℚ) (n:ℕ) :
    ((n:ℚ)+1)*conv A B (n+1) =
      (∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k)) +
      (∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k)):=by
  let f:ℕ → ℚ:=fun k => (k:ℚ)*A k*B (n+1-k)
  let g:ℕ → ℚ:=fun k => ((n:ℚ)+1-(k:ℚ))*A k*B (n+1-k)
  have hf:(∑ k ∈ Finset.range (n+2), f k) =
      ∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k):=by
    rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ']
    have h0:f 0 = 0:=by simp [f]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have he:n+1-(k+1)=n-k:=by omega
    simp [f, he, Nat.cast_succ]
  have hg:(∑ k ∈ Finset.range (n+2), g k) =
      ∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k):=by
    rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ]
    have h0:g (n+1) = 0:=by simp [g, Nat.cast_succ]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [g]
    ring
  rw [← hf, ← hg, ← Finset.sum_add_distrib]
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp [f,g]
  ring
theorem conv_binomial_step (A B:ℕ → ℚ) (a b:ℚ)
    (ha:∀ k:ℕ, ((k:ℚ)+1)*A (k+1)=(a-k)*A k)
    (hb:∀ k:ℕ, ((k:ℚ)+1)*B (k+1)=(b-k)*B k) (n:ℕ) :
    ((n:ℚ)+1)*conv A B (n+1)=(a+b-n)*conv A B n:=by
  rw [conv_weight]
  have hA:(∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k)) =
      ∑ k ∈ Finset.range (n+1), (a-k)*A k*B (n-k):=by
    apply Finset.sum_congr rfl
    intro k hk
    rw [ha]
  have hB:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k)) =
      ∑ k ∈ Finset.range (n+1), (b-((n-k:ℕ):ℚ))*A k*B (n-k):=by
    apply Finset.sum_congr rfl
    intro k hk
    have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
    have he:n+1-k=(n-k)+1:=by omega
    rw [← Nat.cast_sub hle, he]
    calc
      _ = A k * ((((n-k:ℕ):ℚ)+1)*B ((n-k)+1)):=by ring
      _ = _:=by rw [hb]; ring
  rw [hA, hB, ← Finset.sum_add_distrib]
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
  rw [Nat.cast_sub hle]
  ring
theorem conv_vandermonde (A B C:ℕ → ℚ) (a b:ℚ)
    (hA:A 0=1) (hB:B 0=1) (hC:C 0=1)
    (ha:∀ k:ℕ, ((k:ℚ)+1)*A (k+1)=(a-k)*A k)
    (hb:∀ k:ℕ, ((k:ℚ)+1)*B (k+1)=(b-k)*B k)
    (hc:∀ k:ℕ, ((k:ℚ)+1)*C (k+1)=(a+b-k)*C k) :
    ∀ n, conv A B n=C n:=by
  intro n
  induction n with
  | zero => simp [conv,hA,hB,hC]
  | succ n ih =>
    have h:=conv_binomial_step A B a b ha hb n
    rw [ih, ← hc n] at h
    have hn:(n:ℚ)+1 ≠ 0:=by positivity
    exact mul_left_cancel₀ hn h
end N57.N71.N23
namespace N57.N71.N24
open N57.N71.N23
theorem gb_step (a:ℚ) (n:ℕ) :
    ((n:ℚ)+1)*gb a (n+1) = (a-n)*gb a n:=by
  have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1 ≠ 0:=by positivity
  unfold gb
  rw [fall_succ, Nat.factorial_succ]
  push_cast
  field_simp [hf,hn] <;> ring
theorem gb_vandermonde (a b:ℚ) (n:ℕ) :
    (∑ k ∈ Finset.range (n+1), gb a k * gb b (n-k)) = gb (a+b) n:=by
  exact conv_vandermonde (gb a) (gb b) (gb (a+b)) a b
    (gb_zero _) (gb_zero _) (gb_zero _) (gb_step _) (gb_step _) (gb_step _) n
def rising (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a+j)
theorem rising_succ (a:ℚ) (n:ℕ):rising a (n+1) = rising a n*(a+n):=by
  simp [rising, Finset.prod_range_succ]
theorem rising_reverse (a:ℚ) (n:ℕ):rising a n = fall (a+n-1) n:=by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_succ, ih]
    have h:a+((n+1:ℕ):ℚ)-1 = (a+(n:ℚ)-1)+1:=by push_cast; ring
    rw [h, fall_shift]
    ring
theorem gb_rising (a:ℚ) (n:ℕ):gb (a+n-1) n = rising a n/(n.factorial:ℚ):=by
  unfold gb
  rw [rising_reverse]
theorem chu_scaled (a:ℚ) (s:ℕ) :
    (∑ k ∈ Finset.range (s+1), (s.choose k:ℚ)*
      (rising (a+k) (s-k)/((s-k).factorial:ℚ))) =
      rising (a+s) s/(s.factorial:ℚ):=by
  calc
    _ = ∑ k ∈ Finset.range (s+1), gb (s:ℚ) k * gb (a+s-1) (s-k):=by
      apply Finset.sum_congr rfl
      intro k hk
      have hle:k ≤ s:=by have:=Finset.mem_range.mp hk; omega
      have h:a+(k:ℚ)+((s-k:ℕ):ℚ)-1 = a+s-1:=by rw [Nat.cast_sub hle]; ring
      rw [gb_nat, ← h, gb_rising]
    _ = gb ((s:ℚ)+(a+s-1)) s:=gb_vandermonde _ _ _
    _ = _:=by
      rw [show (s:ℚ)+(a+s-1) = (a+s)+(s:ℚ)-1 by ring, gb_rising]
end N57.N71.N24
namespace N57.N71.N25
open N57.N71.N23 N57.N71.N24
theorem rising_add (a:ℚ) (s t:ℕ):rising a (s+t) = rising a s * rising (a+s) t:=by
  induction t with
  | zero => simp [rising]
  | succ t ih =>
    rw [show s+(t+1)=(s+t)+1 by omega,rising_succ,ih,rising_succ]
    push_cast
    ring
end N57.N71.N25
namespace N57.N71.N25
open N57.N71.N23 N57.N71.N24
theorem rising_neg_fall (a:ℚ) (k:ℕ):rising (-a) k = (-1:ℚ)^k * fall a k:=by
  induction k with
  | zero => simp [rising,fall]
  | succ k ih =>
    rw [rising_succ,fall_succ,ih,pow_succ]
    ring
theorem rising_reflected (a:ℚ) (k:ℕ):rising (1-a-(k:ℚ)) k = (-1:ℚ)^k*rising a k:=by
  have he:1-a-(k:ℚ) = -(a+(k:ℚ)-1):=by ring
  rw [he,rising_neg_fall,← rising_reverse]
def centralTerm (h:ℕ) (b c:ℚ) (k:ℕ):ℚ :=
  rising (-(h:ℚ)) k * rising b k * rising c k /
    ((k.factorial:ℚ)*rising (1-(h:ℚ)-b) k*rising (1-(h:ℚ)-c) k)
def centralWeight (h:ℕ) (b c:ℚ) (k:ℕ):ℚ :=
  (h.choose k:ℚ) * (rising b k*rising b (h-k)) * (rising c k*rising c (h-k)) /
    (rising b h*rising c h)
theorem centralTerm_weight (h k:ℕ) (b c:ℚ) (hk:k≤h)
    (hb:rising b h ≠ 0) (hc:rising c h ≠ 0) :
    centralTerm h b c k = (-1:ℚ)^k*centralWeight h b c k:=by
  have hbr:rising b h = rising b (h-k)*rising (b+((h-k:ℕ):ℚ)) k:=by
    simpa [Nat.sub_add_cancel hk] using rising_add b (h-k) k
  have hcr:rising c h = rising c (h-k)*rising (c+((h-k:ℕ):ℚ)) k:=by
    simpa [Nat.sub_add_cancel hk] using rising_add c (h-k) k
  have hb' : rising (b+((h-k:ℕ):ℚ)) k ≠ 0:=by
    intro hz
    apply hb
    rw [hbr,hz,mul_zero]
  have hc' : rising (c+((h-k:ℕ):ℚ)) k ≠ 0:=by
    intro hz
    apply hc
    rw [hcr,hz,mul_zero]
  have hp:((-1:ℚ)^k) ≠ 0:=pow_ne_zero _ (by norm_num)
  have hp2:((-1:ℚ)^k)^2=1:=by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hf:(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  have hchoose:fall (h:ℚ) k = (h.choose k:ℚ)*(k.factorial:ℚ):=by
    have he:=gb_nat h k
    unfold gb at he
    exact (div_eq_iff hf).mp he
  have hbb:1-(h:ℚ)-b = 1-(b+((h-k:ℕ):ℚ))-(k:ℚ):=by rw [Nat.cast_sub hk]; ring
  have hcc:1-(h:ℚ)-c = 1-(c+((h-k:ℕ):ℚ))-(k:ℚ):=by rw [Nat.cast_sub hk]; ring
  unfold centralTerm centralWeight
  rw [rising_neg_fall,hchoose,hbb,hcc,rising_reflected,rising_reflected,hbr,hcr]
  have hb0:rising b (h-k) ≠ 0:=by intro hz; apply hb; rw [hbr,hz,zero_mul]
  have hc0:rising c (h-k) ≠ 0:=by intro hz; apply hc; rw [hcr,hz,zero_mul]
  have hd:(k.factorial:ℚ)*((-1:ℚ)^k*rising (b+((h-k:ℕ):ℚ)) k)*((-1:ℚ)^k*rising (c+((h-k:ℕ):ℚ)) k) =
      (k.factorial:ℚ)*rising (b+((h-k:ℕ):ℚ)) k*rising (c+((h-k:ℕ):ℚ)) k:=by
    calc
      _ = ((-1:ℚ)^k)^2*((k.factorial:ℚ)*rising (b+((h-k:ℕ):ℚ)) k*rising (c+((h-k:ℕ):ℚ)) k):=by ring
      _ = _:=by rw [hp2,one_mul]
  rw [hd]
  field_simp [hf,hb',hc',hb0,hc0] <;> ring
theorem centralWeight_reflect (h k:ℕ) (b c:ℚ) (hk:k≤h) :
    centralWeight h b c (h-k)=centralWeight h b c k:=by
  unfold centralWeight
  rw [show h-(h-k)=k by omega, Nat.choose_symm hk]
  ring
theorem dixon_central_odd (h:ℕ) (b c:ℚ) (ho:h%2=1)
    (hb:rising b h ≠ 0) (hc:rising c h ≠ 0) :
    (∑ k ∈ Finset.range (h+1), centralTerm h b c k)=0:=by
  calc
    _ = ∑ k ∈ Finset.range (h+1), (-1:ℚ)^k*centralWeight h b c k:=by
      apply Finset.sum_congr rfl
      intro k hk
      exact centralTerm_weight h k b c (by have:=Finset.mem_range.mp hk; omega) hb hc
    _ = 0:=N57.N21.N22.cancel_odd h ho (centralWeight h b c) (fun k hk => centralWeight_reflect h k b c hk)
end N57.N71.N25
namespace N57.N71.N23
def rise (x:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (x+(j:ℚ))
def beta (n:ℕ) (x:ℚ):ℚ := ∑ j ∈ Finset.range (n+1), (-1:ℚ)^j*(n.choose j:ℚ)/(x+j)
theorem rise_succ (x:ℚ) (n:ℕ):rise x (n+1) = rise x n*(x+n):=by
  simp [rise, Finset.prod_range_succ]
theorem rise_shift (x:ℚ) (n:ℕ):rise x (n+1) = x*rise (x+1) n:=by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_succ x (n+1), ih, rise_succ (x+1) n]
    push_cast
    ring
theorem rise_nonzero (x:ℚ) (n:ℕ) (hx:∀ j < n, x+(j:ℚ) ≠ 0):rise x n ≠ 0:=by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_succ]
    exact mul_ne_zero (ih (fun j hj => hx j (by omega))) (hx n (by omega))
theorem beta_recurrence (n:ℕ) (x:ℚ):beta (n+1) x = beta n x - beta n (x+1):=by
  let f:ℕ → ℚ:=fun j => (-1:ℚ)^j*(n.choose j:ℚ)/(x+j)
  have hz:f (n+1) = 0:=by
    simp [f, Nat.choose_eq_zero_of_lt (by omega:n < n+1)]
  have htail:(∑ j ∈ Finset.range (n+1), f (j+1)) = beta n x - 1/x:=by
    rw [Finset.sum_range_succ, hz, add_zero]
    have h:beta n x = (∑ j ∈ Finset.range n, f (j+1)) + 1/x:=by
      unfold beta
      rw [Finset.sum_range_succ']
      simp [f]
      <;> ring
    rw [h]
    ring
  calc
    beta (n+1) x = 1/x + ∑ j ∈ Finset.range (n+1),
        (f (j+1) - (-1:ℚ)^j*(n.choose j:ℚ)/(x+1+j)):=by
      unfold beta
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, Nat.cast_succ]
      dsimp [f]
      push_cast
      have he:x+((j:ℚ)+1) = x+1+(j:ℚ):=by ring
      rw [he]
      ring
    _ = _:=by
      rw [Finset.sum_sub_distrib, htail]
      unfold beta
      ring
theorem beta_closed (n:ℕ) (x:ℚ) (hx:∀ j < n+1, x+(j:ℚ) ≠ 0) :
    beta n x = (n.factorial:ℚ)/rise x (n+1):=by
  induction n generalizing x with
  | zero => simp [beta, rise]
  | succ n ih =>
    have h0:x ≠ 0:=by simpa using hx 0 (by omega)
    have h1:∀ j < n+1, x+(j:ℚ) ≠ 0:=fun j hj => hx j (by omega)
    have h2:∀ j < n+1, (x+1)+(j:ℚ) ≠ 0:=by
      intro j hj
      have h:=hx (j+1) (by omega)
      convert h using 1 <;> push_cast <;> ring
    have hr:rise (x+1) n ≠ 0:=rise_nonzero _ _ (fun j hj => h2 j (by omega))
    have hl:x+(n:ℚ)+1 ≠ 0:=by simpa [Nat.cast_succ, add_assoc] using hx (n+1) (by omega)
    rw [beta_recurrence, ih x h1, ih (x+1) h2, rise_shift x n, rise_shift x (n+1), rise_succ (x+1) n, Nat.factorial_succ]
    push_cast
    have he:x+1+(n:ℚ) ≠ 0:=by intro h; apply hl; linarith
    field_simp [h0, hr, he] <;> ring
end N57.N71.N23
namespace N57.N71.N40
open N57.N71.N23
noncomputable section
def shiftedQ (k:ℕ) (d:ℚ):ℚ :=
  rise (1/2+d) k*rise (1/3+d) k*rise (2/3+d) k /
    ((k.factorial:ℚ)*rise (5/6) k*rise (7/6) k)
def FQ (p h:ℕ) (d:ℚ):ℚ:=(p:ℚ)*∑ k ∈ Finset.range (h+1), shiftedQ k d
end
end N57.N71.N40
namespace N57.N71.N42
open N57.N71.N23 N57.N71.N24 N57.N71.N25 N57.N71.N40
noncomputable section
theorem rise_eq_rising (a:ℚ) (n:ℕ):rise a n=rising a n:=rfl
theorem central_shift_term (p h k:ℕ) (hh:2*h+1=p) :
    shiftedQ k (-(p:ℚ)/2)=centralTerm h (1/3-(p:ℚ)/2) (2/3-(p:ℚ)/2) k:=by
  have ht:2*(h:ℚ)+1=(p:ℚ):=by exact_mod_cast hh
  have ha:(1/2:ℚ)+(-(p:ℚ)/2)=-(h:ℚ):=by linarith
  have hb:(1/3:ℚ)+(-(p:ℚ)/2)=1/3-(p:ℚ)/2:=by ring
  have hc:(2/3:ℚ)+(-(p:ℚ)/2)=2/3-(p:ℚ)/2:=by ring
  have hd:1-(h:ℚ)-(1/3-(p:ℚ)/2)=7/6:=by linarith
  have he:1-(h:ℚ)-(2/3-(p:ℚ)/2)=5/6:=by linarith
  unfold shiftedQ centralTerm
  rw [ha,hb,hc,hd,he]
  simp only [rise_eq_rising]
  ring
theorem central_shift_odd (p h:ℕ) (hh:2*h+1=p) (ho:h%2=1):FQ p h (-(p:ℚ)/2)=0:=by
  have hb:rising (1/3-(p:ℚ)/2) h ≠ 0:=by
    rw [←rise_eq_rising]
    apply rise_nonzero
    intro j hj hz
    have hz' : (2:ℤ)-3*(p:ℤ)+6*(j:ℤ)=0:=by exact_mod_cast (show (2:ℚ)-3*(p:ℚ)+6*(j:ℚ)=0 by linarith)
    omega
  have hc:rising (2/3-(p:ℚ)/2) h ≠ 0:=by
    rw [←rise_eq_rising]
    apply rise_nonzero
    intro j hj hz
    have hz' : (4:ℤ)-3*(p:ℤ)+6*(j:ℤ)=0:=by exact_mod_cast (show (4:ℚ)-3*(p:ℚ)+6*(j:ℚ)=0 by linarith)
    omega
  unfold FQ
  simp_rw [central_shift_term p h _ hh]
  rw [dixon_central_odd h _ _ ho hb hc,mul_zero]
end
end N57.N71.N42
namespace N57.N71.N40
open N57.N71.N23
noncomputable section
theorem six_rise (a:ℚ) (n:ℕ):(6:ℚ)^n*rise a n=∏ j ∈ Finset.range n,(6*a+6*(j:ℚ)):=by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [pow_succ,rise_succ,Finset.prod_range_succ,←ih]; ring
theorem shiftedQ_cleared (k:ℕ) (d:ℚ) :
    shiftedQ k d=
      (∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*d)*(6*(j:ℚ)+2+6*d)*(6*(j:ℚ)+4+6*d)) /
        (6^k*(k.factorial:ℚ)*(∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7))):=by
  have he (a:ℚ):(∏ j ∈ Finset.range k,(6*a+6*(j:ℚ)))=(6:ℚ)^k*rise a k:=(six_rise a k).symm
  have hN:(∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*d)*(6*(j:ℚ)+2+6*d)*(6*(j:ℚ)+4+6*d))=
      ((6:ℚ)^k*rise (1/2+d) k)*((6:ℚ)^k*rise (1/3+d) k)*((6:ℚ)^k*rise (2/3+d) k):=by
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    congr 1
    · congr 1
      · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
      · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
    · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
  have hD:(∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7))=
      ((6:ℚ)^k*rise (5/6) k)*((6:ℚ)^k*rise (7/6) k):=by
    rw [Finset.prod_mul_distrib]
    congr 1 <;> rw [←he] <;> apply Finset.prod_congr rfl <;> intro j hj <;> ring
  have h5:=rise_nonzero (5/6) k (fun j _ => by positivity)
  have h7:=rise_nonzero (7/6) k (fun j _ => by positivity)
  have hf:(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have h6:(6:ℚ)^k≠0:=pow_ne_zero _ (by norm_num)
  unfold shiftedQ
  rw [hN,hD]
  field_simp [h5,h7,hf,h6] <;> ring
end
end N57.N71.N40
namespace N57.N71.N41
open N57.N21.N31 N57.N39
noncomputable section
open Classical
def fullProgression (k:ℕ):ℕ := ∏ j ∈ Finset.range k,(6*j+5)*(6*j+7)
def shortProgression (p k:ℕ):ℕ := ∏ j ∈ Finset.range k,stripP p (6*j+5)*stripP p (6*j+7)
theorem unique_hit (p j l:ℕ) (hj:6*j+5=p ∨ 6*j+7=p) (hl:6*l+5=p ∨ 6*l+7=p):j=l:=by
  rcases hj with hj|hj <;> rcases hl with hl|hl <;> omega
theorem hit_succ (p k:ℕ):hasHit p (k+1) ↔ hasHit p k ∨ (6*k+5=p ∨ 6*k+7=p):=by
  constructor
  · rintro ⟨j,hj,he⟩
    by_cases h:j=k
    · exact Or.inr (by simpa [h] using he)
    · exact Or.inl ⟨j,by omega,he⟩
  · rintro (⟨j,hj,he⟩|he)
    · exact ⟨j,by omega,he⟩
    · exact ⟨k,by omega,he⟩
theorem progression_strip (p k:ℕ) :
    fullProgression k=(if hasHit p k then p else 1)*shortProgression p k:=by
  classical
  induction k with
  | zero => simp [fullProgression,shortProgression,hasHit]
  | succ k ih =>
    unfold fullProgression shortProgression
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    change fullProgression k*((6*k+5)*(6*k+7)) =
      (if hasHit p (k+1) then p else 1)*(shortProgression p k*(stripP p (6*k+5)*stripP p (6*k+7)))
    rw [ih,hit_succ]
    by_cases h:hasHit p k
    · obtain ⟨j,hj,he⟩:=h
      have h5:6*k+5≠p:=fun hh => by have:=unique_hit p j k he (Or.inl hh); omega
      have h7:6*k+7≠p:=fun hh => by have:=unique_hit p j k he (Or.inr hh); omega
      simp [show hasHit p k from ⟨j,hj,he⟩,stripP,h5,h7] <;> ring
    · by_cases h5:6*k+5=p
      · have h7:6*k+7≠p:=by omega
        simp [h,stripP,h5,h7] <;> ring
      · by_cases h7:6*k+7=p
        · simp [h,stripP,h5,h7] <;> ring
        · simp [h,stripP,h5,h7] <;> ring
theorem den_strip (p k:ℕ) :
    6^k*k.factorial*fullProgression k=(if hasHit p k then p else 1)*dixonDen p k:=by
  classical
  rw [progression_strip]
  unfold dixonDen shortProgression
  ring
noncomputable def integerNumerator (p k:ℕ) (e:ℤ):ℤ:=by
  classical
  exact (if hasHit p k then 1 else (p:ℤ))*
      ∏ j ∈ Finset.range k,((6*(j:ℤ)+3+e)*(6*(j:ℤ)+2+e)*(6*(j:ℤ)+4+e))
theorem integer_num_square (p k:ℕ) (e:ℤ) (d:ZMod (p^2)) (hd:6*d=(e:ZMod (p^2))) :
    (integerNumerator p k e:ZMod (p^2))=scale p k*dixonNumerator p k d:=by
  classical
  rw [numerator_split,hd]
  unfold integerNumerator scale
  push_cast
  congr 1 <;> (first | (split <;> simp_all) | (apply Finset.prod_congr rfl; intro j hj; push_cast <;> ring) | rfl)
theorem denominator_nonzero (p k:ℕ):dixonDen p k≠0:=by
  unfold dixonDen
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.factorial_ne_zero _))
  have h (j:ℕ):stripP p (6*j+5)*stripP p (6*j+7) ≠ 0:=by
    unfold stripP
    split <;> split <;> positivity
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ]; exact mul_ne_zero ih (h k)
end
end N57.N71.N41
namespace N57.N71.N41
open N57.N21.N31 N57.N39 N57.N71.N40
open Classical
noncomputable section
theorem integer_fraction_exact (p k:ℕ) (e:ℤ) (hp:0 < p) :
    (integerNumerator p k e:ℚ)/(dixonDen p k:ℚ)=(p:ℚ)*shiftedQ k ((e:ℚ)/6):=by
  have hden:=congrArg (fun n:ℕ => (n:ℚ)) (den_strip p k)
  push_cast at hden
  have hD:(dixonDen p k:ℚ) ≠ 0:=by exact_mod_cast denominator_nonzero p k
  have hpQ:(p:ℚ) ≠ 0:=by positivity
  have hprod:(fullProgression k:ℚ) = ∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7):=by
    unfold fullProgression
    push_cast <;> rfl
  have hN:(integerNumerator p k e:ℚ) = (if hasHit p k then 1 else (p:ℚ)) *
      (∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*((e:ℚ)/6))*(6*(j:ℚ)+2+6*((e:ℚ)/6))*(6*(j:ℚ)+4+6*((e:ℚ)/6))):=by
    unfold integerNumerator
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [shiftedQ_cleared,←hprod,hden,hN]
  by_cases h:hasHit p k <;> simp [h] <;> field_simp [hpQ,hD] <;> ring
theorem FQ_integer_fraction (p h:ℕ) (e:ℤ) (hp:0 < p) :
    FQ p h ((e:ℚ)/6) = ∑ k ∈ Finset.range (h+1),(integerNumerator p k e:ℚ)/(dixonDen p k:ℚ):=by
  unfold FQ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (integer_fraction_exact p k e hp).symm
theorem Fsquare_integer_fraction (p h:ℕ) (e:ℤ) (d:ZMod (p^2)) (hd:6*d=(e:ZMod (p^2))) :
    Fsquare p h d = ∑ k ∈ Finset.range (h+1),(integerNumerator p k e:ZMod (p^2))*(dixonDen p k:ZMod (p^2))⁻¹:=by
  unfold Fsquare
  apply Finset.sum_congr rfl
  intro k hk
  rw [integer_num_square p k e d hd]
  ring
end
end N57.N71.N41
namespace N57.N71.N44
open N57.N21.N28 N57.N21.N31 N57.N39 N57.N71.N40 N57.N71.N41 N57.N71.N42
noncomputable section
theorem sum_fraction_transfer {R:Type*} [CommRing R]
    (a d:ℕ → ℤ) (v:ℕ → R) (n:ℕ) (N D:ℤ) (w:R)
    (hd:∀ j < n, d j ≠ 0) (hv:∀ j < n, (d j:R)*v j=1)
    (hD:D ≠ 0) (hw:(D:R)*w=1)
    (hq:(∑ j ∈ Finset.range n,(a j:ℚ)/(d j:ℚ))=(N:ℚ)/(D:ℚ)) :
    (∑ j ∈ Finset.range n,(a j:R)*v j)=(N:R)*w:=by
  have hc:=clear_sum a d (fun j => ((d j:ℚ))⁻¹) n (fun j hj => by
    apply mul_inv_cancel₀; exact_mod_cast hd j hj)
  simp only [←div_eq_mul_inv] at hc
  rw [hq] at hc
  have hDq:(D:ℚ) ≠ 0:=by exact_mod_cast hD
  have hc' : (sumDen d n:ℚ)*(N:ℚ)=(sumNum a d n:ℚ)*(D:ℚ):=by
    field_simp [hDq] at hc
    linear_combination hc
  have hi:sumDen d n*N=sumNum a d n*D:=by exact_mod_cast hc'
  have hr:=congrArg (fun x:ℤ => (x:R)) hi
  push_cast at hr
  have hsum:=clear_sum a d v n hv
  have hinv:=denominator_inverse d v n hv
  calc
    _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n,v j))*((D:R)*w)*(∑ j ∈ Finset.range n,(a j:R)*v j):=by rw [hinv,hw,one_mul,one_mul]
    _ = (∏ j ∈ Finset.range n,v j)*w*(D:R)*((sumDen d n:R)*(∑ j ∈ Finset.range n,(a j:R)*v j)):=by ring
    _ = (∏ j ∈ Finset.range n,v j)*w*((sumNum a d n:R)*(D:R)):=by rw [hsum]; ring
    _ = (∏ j ∈ Finset.range n,v j)*w*((sumDen d n:R)*(N:R)):=by rw [hr]
    _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n,v j))*(N:R)*w:=by ring
    _ = _:=by rw [hinv,one_mul]
theorem dixon_fraction_transfer (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (e N D:ℤ) (d:ZMod (p^2)) (hd:6*d=(e:ZMod (p^2)))
    (hD:D ≠ 0) (hu:IsUnit (D:ZMod (p^2)))
    (hq:FQ p h ((e:ℚ)/6)=(N:ℚ)/(D:ℚ)) :
    Fsquare p h d=(N:ZMod (p^2))*(D:ZMod (p^2))⁻¹:=by
  rw [FQ_integer_fraction p h e (by omega)] at hq
  rw [Fsquare_integer_fraction p h e d hd]
  apply sum_fraction_transfer (fun k => integerNumerator p k e) (fun k => (dixonDen p k:ℤ))
    (fun k => (dixonDen p k:ZMod (p^2))⁻¹) (h+1) N D _
  · intro k hk; exact_mod_cast denominator_nonzero p k
  · intro k hk
    simpa using ZMod.mul_inv_of_unit _ (dixonDen_unit p h k hp hh (by omega))
  · exact hD
  · exact ZMod.mul_inv_of_unit _ hu
  · simpa using hq
theorem odd_central_square_zero (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (ho:h%2=1)
    (d:ZMod (p^2)) (hd:6*d=((-3*(p:ℤ)):ZMod (p^2))):Fsquare p h d=0:=by
  have hq:FQ p h (((-3*(p:ℤ):ℤ):ℚ)/6)=0/1:=by
    push_cast
    rw [show (-3*(p:ℚ))/6=-(p:ℚ)/2 by ring,central_shift_odd p h hh ho]
    norm_num
  have hd' : 6*d=((-3*(p:ℤ):ℤ):ZMod (p^2)):=by simpa only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] using hd
  have ht:=dixon_fraction_transfer p h hp hh (-3*(p:ℤ)) 0 1 d hd' (by decide) (by simp) hq
  simpa using ht
theorem int_square_cast_zero (p:ℕ) (N:ℤ) (h:(p:ℤ)^2 ∣ N):(N:ZMod (p^2))=0:=by
  obtain ⟨k,hk⟩:=h
  rw [hk,Int.cast_mul,Int.cast_pow,Int.cast_natCast,p_square_zero,zero_mul]
theorem unit_of_reduce_nonzero (p:ℕ) [Fact p.Prime] (D:ℤ) (h:(D:ZMod p) ≠ 0):IsUnit (D:ZMod (p^2)):=by
  cases D with
  | ofNat n =>
    change (((n:ℕ):ℤ):ZMod p) ≠ 0 at h
    change IsUnit (((n:ℕ):ℤ):ZMod (p^2))
    rw [Int.cast_natCast] at h ⊢
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).2
    intro hd; exact h ((ZMod.natCast_eq_zero_iff n p).2 hd)
  | negSucc n =>
    have hn:((n+1:ℕ):ZMod p) ≠ 0:=by
      intro hz; apply h; simp [Int.cast_negSucc,hz]
    have hu:IsUnit ((n+1:ℕ):ZMod (p^2)):=by
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).2
      intro hd; exact hn ((ZMod.natCast_eq_zero_iff (n+1) p).2 hd)
    simpa [Int.cast_negSucc] using hu.neg
end
end N57.N71.N44
namespace N57.N71.N23
theorem telescope {R:Type*} [AddCommGroup R] (G:ℕ → R) (n:ℕ) :
    ∑ k ∈ Finset.range n, (G (k+1)-G k) = G n-G 0:=by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel
theorem sum_recurrence {R:Type*} [CommRing R] (n:ℕ) (r:R)
    (w v G:ℕ → R) (hv:v n = 0) (h0:G 0 = 0) (hn:G (n+1) = 0)
    (hc:∀ k < n+1, w k-r*v k = G (k+1)-G k) :
    (∑ k ∈ Finset.range (n+1), w k) = r * ∑ k ∈ Finset.range n, v k:=by
  have hs:(∑ k ∈ Finset.range (n+1), (w k-r*v k)) = 0:=by
    calc
      _ = ∑ k ∈ Finset.range (n+1), (G (k+1)-G k):=by
        apply Finset.sum_congr rfl
        intro k hk
        exact hc k (Finset.mem_range.mp hk)
      _ = 0:=by rw [telescope, hn, h0, sub_zero]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_succ (f:=v), hv, add_zero] at hs
  exact sub_eq_zero.mp hs
theorem recurrence_unique {R:Type*} [Monoid R] (s t r:ℕ → R)
    (h0:s 0 = t 0) (hs:∀ n, s (n+1) = r n*s n)
    (ht:∀ n, t (n+1) = r n*t n):∀ n, s n = t n:=by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, ht, ih]
end N57.N71.N23
namespace N57.N71.N24
open N57.N71.N23
def admissible (a c:ℚ):Prop :=
  (∀ j:ℕ, 1+a+(j:ℚ) ≠ 0) ∧
  (∀ j:ℕ, 1+a/2+(j:ℚ) ≠ 0) ∧
  (∀ j:ℕ, 1+a-c+(j:ℚ) ≠ 0)
def termD (a c:ℚ) (m k:ℕ):ℚ :=
  rise (-(m:ℚ)) k * rise a k * rise c k /
    ((k.factorial:ℚ)*rise (1+a+(m:ℚ)) k*rise (1+a-c) k)
def ratioD (a c:ℚ) (m:ℕ):ℚ :=
  ((1+a+m)*(1+a/2-c+m))/((1+a/2+m)*(1+a-c+m))
def certD (a c:ℚ) (m:ℕ):ℚ:=((m:ℚ)+1)*(a+2*m+2)*(a-c+m+1)
theorem termD_zero (a c:ℚ) (m k:ℕ) (h:m < k):termD a c m k = 0:=by
  have hz:rise (-(m:ℚ)) k = 0:=by
    unfold rise
    exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by ring)
  simp [termD,hz]
theorem rise_neg_relation (m k:ℕ) :
    ((m:ℚ)+1)*rise (-(m:ℚ)) k = (((m:ℚ)+1)-(k:ℚ))*rise (-(m:ℚ)-1) k:=by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise_succ, rise_succ]
    push_cast
    calc
      _ = (((m:ℚ)+1)*rise (-(m:ℚ)) k)*(-(m:ℚ)+(k:ℚ)):=by ring
      _ = _:=by rw [ih]; ring
theorem rise_shift_relation (x:ℚ) (k:ℕ) :
    x*rise (x+1) k = rise x k*(x+k):=by
  rw [← rise_shift, rise_succ]
theorem denD_nonzero (a c:ℚ) (h:admissible a c) (m k:ℕ) :
    ((k.factorial:ℚ)*rise (1+a+(m:ℚ)) k*rise (1+a-c) k) ≠ 0:=by
  have hf:(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  have h1:rise (1+a+(m:ℚ)) k ≠ 0:=by
    apply rise_nonzero
    intro j hj
    simpa [Nat.cast_add,add_assoc] using h.1 (m+j)
  have h2:rise (1+a-c) k ≠ 0:=rise_nonzero _ _ (fun j _ => h.2.2 j)
  exact mul_ne_zero (mul_ne_zero hf h1) h2
theorem termD_step (a c:ℚ) (h:admissible a c) (m k:ℕ) :
    termD a c (m+1) (k+1) =
      (((k:ℚ)-(m:ℚ)-1)*(a+k)*(c+k))/(((k:ℚ)+1)*(a+m+2+k)*(a-c+1+k)) *
        termD a c (m+1) k:=by
  have hden:=denD_nonzero a c h (m+1) k
  have h1:(k:ℚ)+1 ≠ 0:=by positivity
  have h2:a+m+2+k ≠ 0:=by
    have hh:=h.1 (m+1+k)
    push_cast at hh
    intro hz; apply hh; linarith
  have h3:a-c+1+k ≠ 0:=by
    intro hz; apply h.2.2 k; linarith
  have hf:(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  have hb:rise (1+a+((m:ℚ)+1)) k ≠ 0:=by
    apply rise_nonzero
    intro j hj
    simpa [Nat.cast_add,add_assoc] using h.1 (m+1+j)
  have hc:rise (1+a-c) k ≠ 0:=rise_nonzero _ _ (fun j _ => h.2.2 j)
  have h2' : 1+a+((m:ℚ)+1)+(k:ℚ) ≠ 0:=by intro hz; apply h2; linarith
  have h3' : 1+a-c+(k:ℚ) ≠ 0:=h.2.2 k
  unfold termD
  rw [rise_succ, rise_succ, rise_succ, Nat.factorial_succ, rise_succ, rise_succ]
  push_cast
  rw [div_mul_div_comm]
  apply (div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 hf) (mul_ne_zero hb h2')) (mul_ne_zero hc h3'))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) (mul_ne_zero (mul_ne_zero hf hb) hc))).2
  ring
theorem termD_lower (a c:ℚ) (h:admissible a c) (m k:ℕ) :
    termD a c m k =
      (((m:ℚ)+1-k)*(a+m+1+k))/(((m:ℚ)+1)*(a+m+1))*termD a c (m+1) k:=by
  have h1:(m:ℚ)+1 ≠ 0:=by positivity
  have h2:a+m+1 ≠ 0:=by intro hz; apply h.1 m; linarith
  have hd:=denD_nonzero a c h m k
  have hd' := denD_nonzero a c h (m+1) k
  have hn:=rise_neg_relation m k
  have hr:=rise_shift_relation (1+a+(m:ℚ)) k
  have harg:1+a+((m+1:ℕ):ℚ) = (1+a+(m:ℚ))+1:=by push_cast; ring
  have hneg : -((m+1:ℕ):ℚ) = -(m:ℚ)-1:=by push_cast; ring
  unfold termD
  rw [div_mul_div_comm]
  apply (div_eq_div_iff hd (mul_ne_zero (mul_ne_zero h1 h2) hd')).2
  rw [harg,hneg]
  calc
    _ = (((m:ℚ)+1)*rise (-(m:ℚ)) k) *
      ((1+a+(m:ℚ))*rise (1+a+(m:ℚ)+1) k) *
      (rise a k*rise c k*(k.factorial:ℚ)*rise (1+a-c) k):=by ring
    _ = _:=by rw [hn,hr]; ring
theorem dixon_polynomial (a c m k:ℚ) :
    (m+1)*(a+2*m+2)*(a-c+m+1) -
      2*(1+a/2-c+m)*(m+1-k)*(a+m+1+k) =
      -(k-m-1)*(a+k)*(c+k)+k*(a+m+1+k)*(a-c+k):=by ring
def sumD (a c:ℚ) (m:ℕ):ℚ := ∑ k ∈ Finset.range (m+1), termD a c m k
theorem sumD_step (a c:ℚ) (h:admissible a c) (m:ℕ) :
    sumD a c (m+1) = ratioD a c m * sumD a c m:=by
  let G:ℕ → ℚ:=fun k =>
    -((k:ℚ)*(a+m+1+k)*(a-c+k))/certD a c m * termD a c (m+1) k
  have h1:(m:ℚ)+1 ≠ 0:=by positivity
  have h2:a+2*m+2 ≠ 0:=by intro hz; apply h.2.1 m; linarith
  have h3:a-c+m+1 ≠ 0:=by intro hz; apply h.2.2 m; linarith
  have h4:a+m+1 ≠ 0:=by intro hz; apply h.1 m; linarith
  have hD:certD a c m ≠ 0:=mul_ne_zero (mul_ne_zero h1 h2) h3
  unfold sumD
  apply sum_recurrence (m+1) (ratioD a c m) (termD a c (m+1)) (termD a c m) G
  · exact termD_zero a c m (m+1) (by omega)
  · simp [G]
  · rw [show m+1+1=m+2 by omega]
    have hz:termD a c (m+1) (m+2) = 0 :=
      termD_zero a c (m+1) (m+2) (by omega)
    simp [G,hz]
  · intro k hk
    have hk1:(k:ℚ)+1 ≠ 0:=by positivity
    have hk2:a+m+2+k ≠ 0:=by
      have hh:=h.1 (m+1+k)
      push_cast at hh
      intro hz; apply hh; linarith
    have hk3:a-c+1+k ≠ 0:=by intro hz; apply h.2.2 k; linarith
    have h5:1+a+m ≠ 0:=h.1 m
    have h6:1+a/2+m ≠ 0:=h.2.1 m
    have h7:1+a-c+m ≠ 0:=h.2.2 m
    have hk4:a-c+k+1 ≠ 0:=by intro hz; apply hk3; linarith
    have hk5:a+m+1+((k:ℚ)+1) ≠ 0:=by intro hz; apply hk2; linarith
    have hL:ratioD a c m * ((((m:ℚ)+1-k)*(a+m+1+k))/(((m:ℚ)+1)*(a+m+1))) =
        2*(1+a/2-c+m)*((m:ℚ)+1-k)*(a+m+1+k)/certD a c m:=by
      unfold ratioD
      rw [div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero h6 h7) (mul_ne_zero h1 h4)) hD).2
      unfold certD
      ring
    have hR : -(((k:ℚ)+1)*(a+m+1+((k:ℚ)+1))*(a-c+((k:ℚ)+1)))/certD a c m *
        ((((k:ℚ)-(m:ℚ)-1)*(a+k)*(c+k))/(((k:ℚ)+1)*(a+m+2+k)*(a-c+1+k))) =
        -((k:ℚ)-m-1)*(a+k)*(c+k)/certD a c m:=by
      rw [div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero hD (mul_ne_zero (mul_ne_zero hk1 hk2) hk3)) hD).2
      ring
    have heq:1 - ratioD a c m * ((((m:ℚ)+1-k)*(a+m+1+k))/(((m:ℚ)+1)*(a+m+1))) =
        -(((k:ℚ)+1)*(a+m+1+((k:ℚ)+1))*(a-c+((k:ℚ)+1)))/certD a c m *
          ((((k:ℚ)-(m:ℚ)-1)*(a+k)*(c+k))/(((k:ℚ)+1)*(a+m+2+k)*(a-c+1+k))) +
        ((k:ℚ)*(a+m+1+k)*(a-c+k))/certD a c m:=by
      rw [hL,hR,← add_div]
      apply (eq_div_iff hD).2
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hD]
      exact dixon_polynomial a c m k
    dsimp [G]
    rw [termD_lower a c h m k, termD_step a c h m k]
    push_cast
    linear_combination termD a c (m+1) k * heq
def productD (a c:ℚ) (m:ℕ):ℚ :=
  rise (1+a) m * rise (1+a/2-c) m / (rise (1+a/2) m * rise (1+a-c) m)
theorem productD_step (a c:ℚ) (h:admissible a c) (m:ℕ) :
    productD a c (m+1) = ratioD a c m * productD a c m:=by
  have h1:=rise_nonzero (1+a/2) m (fun j _ => h.2.1 j)
  have h2:=rise_nonzero (1+a-c) m (fun j _ => h.2.2 j)
  have h3:=h.2.1 m
  have h4:=h.2.2 m
  unfold productD ratioD
  rw [rise_succ,rise_succ,rise_succ,rise_succ,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h3) (mul_ne_zero h2 h4))
    (mul_ne_zero (mul_ne_zero h3 h4) (mul_ne_zero h1 h2))).2
  ring
theorem dixon_terminating (a c:ℚ) (h:admissible a c) (m:ℕ) :
    sumD a c m = productD a c m:=by
  apply recurrence_unique (sumD a c) (productD a c) (ratioD a c) _ (sumD_step a c h) (productD_step a c h) m
  simp [sumD,productD,termD,rise]
end N57.N71.N24
namespace N57.N71.N40
open N57.N71.N23 N57.N71.N24
noncomputable section
theorem first_params (p m s:ℕ) (hp:p%2=1) (hs:s=1 ∨ s=2)
    (hm:p=3*m+3-s) :
    admissible (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3):=by
  unfold admissible
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hz:(9:ℤ)-2*(p:ℤ)+6*(j:ℤ)=0:=by
      exact_mod_cast (show (9:ℚ)-2*(p:ℚ)+6*(j:ℚ)=0 by linarith [hj])
    omega
  · intro j hj
    have hz:(15:ℤ)-2*(p:ℤ)+12*(j:ℤ)=0:=by
      exact_mod_cast (show (15:ℚ)-2*(p:ℚ)+12*(j:ℚ)=0 by linarith [hj])
    omega
  · intro j hj
    have hz:(9:ℤ)-2*(s:ℤ)+6*(j:ℤ)=0:=by
      exact_mod_cast (show (9:ℚ)-2*(s:ℚ)+6*(j:ℚ)=0 by linarith [hj])
    omega
theorem first_term (p m s k:ℕ) (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hp:3 < p) :
    shiftedQ k (-(p:ℚ)/3)=termD (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3) m k:=by
  have hmQ:(p:ℚ)=3*(m:ℚ)+3-(s:ℚ):=by
    have ht:p+s=3*m+3:=by omega
    have hc:=congrArg (fun n:ℕ => (n:ℚ)) ht
    push_cast at hc; linarith
  rcases hs with rfl | rfl
  · norm_num at hmQ
    unfold shiftedQ termD
    have h0:(1/2:ℚ)+(-(p:ℚ)/3)=1/2-(p:ℚ)/3:=by ring
    have h1:(2/3:ℚ)+(-(p:ℚ)/3)=-(m:ℚ):=by linarith
    have h2:(1/3:ℚ)+(-(p:ℚ)/3)=((1:ℚ)-(p:ℚ))/3:=by ring
    have h3:1+(1/2-(p:ℚ)/3)+(m:ℚ)=5/6:=by linarith
    have h4' : 1+(1/2-(p:ℚ)/3)-((((1:ℕ):ℚ)-(p:ℚ))/3)=7/6:=by norm_num <;> ring
    rw [h0,h1,h2,h3,h4'] <;> ring
  · norm_num at hmQ
    unfold shiftedQ termD
    have h0:(1/2:ℚ)+(-(p:ℚ)/3)=1/2-(p:ℚ)/3:=by ring
    have h1:(1/3:ℚ)+(-(p:ℚ)/3)=-(m:ℚ):=by linarith
    have h2:(2/3:ℚ)+(-(p:ℚ)/3)=((2:ℚ)-(p:ℚ))/3:=by ring
    have h3:1+(1/2-(p:ℚ)/3)+(m:ℚ)=7/6:=by linarith
    have h4' : 1+(1/2-(p:ℚ)/3)-((((2:ℕ):ℚ)-(p:ℚ))/3)=5/6:=by norm_num <;> ring
    rw [h0,h1,h2,h3,h4'] <;> ring
theorem first_dixon_exact (p h m s:ℕ) (hp:3 < p) (ho:p%2=1) (hs:s=1 ∨ s=2)
    (hm:p=3*m+3-s) (hmh:m ≤ h) :
    FQ p h (-(p:ℚ)/3)=(p:ℚ)*productD (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3) m:=by
  unfold FQ
  congr 1
  calc
    _ = ∑ k ∈ Finset.range (h+1),termD (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3) m k:=by
      apply Finset.sum_congr rfl; intro k hk
      exact first_term p m s k hs hm hp
    _ = sumD (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3) m:=by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hnot
      apply termD_zero
      by_contra! he
      exact hnot (Finset.mem_range.mpr (by omega))
    _ = _:=dixon_terminating _ _ (first_params p m s ho hs hm) m
end
end N57.N71.N40
namespace N57.N71.N43
open N57.N71.N23 N57.N71.N24 N57.N71.N40
noncomputable section
theorem inert_slot (p m s:ℕ) (hp:3 < p) (h4:p % 4 = 3)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) :
    ∃ j < m, 15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ)=3*(p:ℤ):=by
  rcases hs with rfl|rfl
  · refine ⟨(p-11)/12,by omega,?_⟩
    have he:p=12*((p-11)/12)+11:=by omega
    have heQ:=congrArg (fun n:ℕ => (n:ℤ)) he
    push_cast at heQ
    omega
  · refine ⟨(p-7)/12,by omega,?_⟩
    have he:p=12*((p-7)/12)+7:=by omega
    have heQ:=congrArg (fun n:ℕ => (n:ℤ)) he
    push_cast at heQ
    omega
theorem inert_denA (p m s j:ℕ) (hp:3 < p) (h4:p % 4 = 3)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hj:j < m) :
    ¬ (p:ℤ) ∣ 15-2*(p:ℤ)+12*(j:ℤ):=by
  rintro ⟨q,hq⟩
  have hpos:(0:ℤ)<p:=by omega
  have hlow : -2*(p:ℤ) < 15-2*(p:ℤ)+12*(j:ℤ):=by omega
  have hhigh:15-2*(p:ℤ)+12*(j:ℤ)<2*(p:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hqlo : -1 ≤ q:=by
    by_contra! hqlo
    have hh:=mul_nonneg (show 0 ≤ (p:ℤ) by omega) (show 0 ≤ -2-q by omega)
    nlinarith
  have hqhi:q ≤ 1:=by
    by_contra! hqhi
    have hh:=mul_nonneg (show 0 ≤ (p:ℤ) by omega) (show 0 ≤ q-2 by omega)
    nlinarith
  have hcases:q=-1 ∨ q=0 ∨ q=1:=by omega
  rcases hs with rfl|rfl <;> rcases hcases with rfl|rfl|rfl <;> simp at hq <;> omega
theorem inert_denB (p m s j:ℕ) (hp:3 < p) (h4:p % 4 = 3)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hj:j < m) :
    ¬ (p:ℤ) ∣ 9-2*(s:ℤ)+6*(j:ℤ):=by
  rintro ⟨q,hq⟩
  have hlow:(0:ℤ)<9-2*(s:ℤ)+6*(j:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hhigh:9-2*(s:ℤ)+6*(j:ℤ)<2*(p:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hqlo:1 ≤ q:=by
    by_contra! hqlo
    have hh:=mul_nonneg (show 0 ≤ (p:ℤ) by omega) (show 0 ≤ -q by omega)
    nlinarith
  have hqhi:q ≤ 1:=by
    by_contra! hqhi
    have hh:=mul_nonneg (show 0 ≤ (p:ℤ) by omega) (show 0 ≤ q-2 by omega)
    nlinarith
  have he:q=1:=by omega
  rw [he,mul_one] at hq
  rcases hs with rfl|rfl <;> omega
def firstNum (p m s:ℕ):ℤ:=(p:ℤ)*
    (∏ j ∈ Finset.range m, (9-2*(p:ℤ)+6*(j:ℤ)))*
    (∏ j ∈ Finset.range m, (15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ)))
def firstDen (p m s:ℕ):ℤ :=
    (∏ j ∈ Finset.range m, (15-2*(p:ℤ)+12*(j:ℤ)))*
    (∏ j ∈ Finset.range m, (9-2*(s:ℤ)+6*(j:ℤ)))
theorem firstNum_inert (p m s:ℕ) (hp:3 < p) (h4:p % 4 = 3)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s):(p:ℤ)^2 ∣ firstNum p m s:=by
  obtain ⟨j,hj,he⟩:=inert_slot p m s hp h4 hs hm
  let f:ℕ → ℤ:=fun j => 15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ)
  have hjmem:j ∈ Finset.range m:=Finset.mem_range.mpr hj
  have hd:(p:ℤ) ∣ ∏ t ∈ Finset.range m, f t:=by
    apply dvd_trans (show (p:ℤ) ∣ f j from ⟨3,by dsimp [f]; linarith⟩)
    exact Finset.dvd_prod_of_mem f hjmem
  obtain ⟨t,ht⟩:=hd
  refine ⟨(∏ j ∈ Finset.range m,(9-2*(p:ℤ)+6*(j:ℤ)))*t,?_⟩
  unfold firstNum
  change (p:ℤ)*_*(∏ j ∈ Finset.range m,f j)=_
  rw [ht]
  ring
theorem firstDen_inert (p m s:ℕ) (hp:3 < p) (h4:p % 4 = 3)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) [Fact p.Prime] :
    (firstDen p m s:ZMod p) ≠ 0:=by
  unfold firstDen
  push_cast
  apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intro j hj
  · intro hz
    apply inert_denA p m s j hp h4 hs hm (Finset.mem_range.mp hj)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact hz
  · intro hz
    apply inert_denB p m s j hp h4 hs hm (Finset.mem_range.mp hj)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact hz
theorem twelve_rise (a:ℚ) (n:ℕ):(12:ℚ)^n*rise a n=∏ j ∈ Finset.range n,(12*a+12*(j:ℚ)):=by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [pow_succ,rise_succ,Finset.prod_range_succ,←ih]; ring
theorem first_fraction (p h m s:ℕ) (hp:3 < p) (ho:p % 2=1)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hmh:m ≤ h) :
    FQ p h (-(p:ℚ)/3)=(firstNum p m s:ℚ)/(firstDen p m s:ℚ):=by
  rw [first_dixon_exact p h m s hp ho hs hm hmh]
  let a:ℚ:=1/2-(p:ℚ)/3
  let c:ℚ:=((s:ℚ)-(p:ℚ))/3
  change (p:ℚ)*productD a c m=_
  have h1:((∏ j ∈ Finset.range m,(9-2*(p:ℤ)+6*(j:ℤ)):ℤ):ℚ)=6^m*rise (1+a) m:=by
    rw [six_rise]; push_cast; apply Finset.prod_congr rfl; intro j hj; dsimp [a]; ring
  have h2:((∏ j ∈ Finset.range m,(15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ)):ℤ):ℚ)=12^m*rise (1+a/2-c) m:=by
    rw [twelve_rise]; push_cast; apply Finset.prod_congr rfl; intro j hj; dsimp [a,c]; ring
  have h3:((∏ j ∈ Finset.range m,(15-2*(p:ℤ)+12*(j:ℤ)):ℤ):ℚ)=12^m*rise (1+a/2) m:=by
    rw [twelve_rise]; push_cast; apply Finset.prod_congr rfl; intro j hj; dsimp [a]; ring
  have h4:((∏ j ∈ Finset.range m,(9-2*(s:ℤ)+6*(j:ℤ)):ℤ):ℚ)=6^m*rise (1+a-c) m:=by
    rw [six_rise]; push_cast; apply Finset.prod_congr rfl; intro j hj; dsimp [a,c]; ring
  have ha:admissible a c:=first_params p m s ho hs hm
  have hb:=rise_nonzero (1+a/2) m (fun j _ => ha.2.1 j)
  have hc:=rise_nonzero (1+a-c) m (fun j _ => ha.2.2 j)
  have h6:(6:ℚ)^m ≠ 0:=pow_ne_zero _ (by norm_num)
  have h12:(12:ℚ)^m ≠ 0:=pow_ne_zero _ (by norm_num)
  unfold firstNum firstDen productD
  push_cast
  push_cast at h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  field_simp [h6,h12,hb,hc] <;> ring
end
end N57.N71.N43
namespace N57.N71.N44
open N57.N21.N31 N57.N39 N57.N71.N40 N57.N71.N41 N57.N71.N42 N57.N71.N43
noncomputable section
theorem inert_first_square_zero (p h m s:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (h4:p%4=3)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hmh:m ≤ h)
    (d:ZMod (p^2)) (hd:6*d=((-2*(p:ℤ):ℤ):ZMod (p^2))):Fsquare p h d=0:=by
  have hD:=firstDen_inert p m s hp h4 hs hm
  have hDz:firstDen p m s ≠ 0:=by intro hz; apply hD; simp [hz]
  have hq:FQ p h (((-2*(p:ℤ):ℤ):ℚ)/6)=(firstNum p m s:ℚ)/(firstDen p m s:ℚ):=by
    push_cast
    rw [show (-2*(p:ℚ))/6=-(p:ℚ)/3 by ring]
    exact first_fraction p h m s hp (by omega) hs hm hmh
  rw [dixon_fraction_transfer p h hp hh (-2*(p:ℤ)) (firstNum p m s) (firstDen p m s) d hd hDz (unit_of_reduce_nonzero p _ hD) hq]
  rw [int_square_cast_zero p _ (firstNum_inert p m s hp h4 hs hm),zero_mul]
theorem normalized_inert_zero (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (h4:p%4=3):Fsquare p h 0=0:=by
  have hprime:p.Prime:=Fact.out
  have h3:p%3 ≠ 0:=by
    intro hz
    have hd:3∣p:=Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hprime).mp hd with he|he <;> omega
  have h2u:IsUnit (2:ZMod (p^2)):=by simpa using small_square_unit p 2 (by omega) (by decide)
  have h3u:IsUnit (3:ZMod (p^2)):=by simpa using small_square_unit p 3 hp (by decide)
  have h6u:IsUnit (6:ZMod (p^2)):=by convert h2u.mul h3u using 1 <;> norm_num
  have h6:=ZMod.mul_inv_of_unit (6:ZMod (p^2)) h6u
  let d:ZMod (p^2):=(-2*(p:ZMod (p^2)))*(6:ZMod (p^2))⁻¹
  let e:ZMod (p^2):=(-3*(p:ZMod (p^2)))*(6:ZMod (p^2))⁻¹
  have hd:6*d=((-2*(p:ℤ):ℤ):ZMod (p^2)):=by
    push_cast; dsimp [d]; linear_combination (-2*(p:ZMod (p^2)))*h6
  have he:6*e=((-3*(p:ℤ):ℤ):ZMod (p^2)):=by
    push_cast; dsimp [e]; linear_combination (-3*(p:ZMod (p^2)))*h6
  have hd2:d^2=0:=by dsimp [d]; simp only [mul_pow,p_square_zero,mul_zero,zero_mul]
  have he2:e^2=0:=by dsimp [e]; simp only [mul_pow,p_square_zero,mul_zero,zero_mul]
  have hde:3*d=2*e:=by dsimp [d,e]; ring
  let m:=(p-1)/3
  have hm:m ≤ h:=by dsimp [m]; omega
  have hf:Fsquare p h d=0:=by
    by_cases hc:p%3=1
    · exact inert_first_square_zero p h m 2 hp hh h4 (Or.inr rfl) (by dsimp [m]; omega) hm d hd
    · exact inert_first_square_zero p h m 1 hp hh h4 (Or.inl rfl) (by dsimp [m]; omega) hm d hd
  have he' : 6*e= -3*(p:ZMod (p^2)):=by simpa only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] using he
  have hg:=odd_central_square_zero p h hp hh (by omega) e (by simpa only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] using he)
  have ht:=dixon_interpolation p h d e hd2 he2 hde
  rw [hf,hg] at ht
  simpa using ht.symm
end
end N57.N71.N44
namespace N57.N48
open scoped BigOperators
noncomputable section
theorem registered_three:OMA.S_oeis_a329475.S 3 = 0:=by
  have hT0:OMA.S_oeis_a329475.T 0 = 1:=by simp [OMA.S_oeis_a329475.T]
  have hT1:OMA.S_oeis_a329475.T 1 = 1:=by
    norm_num [OMA.S_oeis_a329475.T,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]
  have hT2:OMA.S_oeis_a329475.T 2 = 3:=by
    unfold OMA.S_oeis_a329475.T
    rw [show ((Polynomial.X^2+Polynomial.X+1:Polynomial ℤ)^2)=
      Polynomial.X^4+Polynomial.C 2*Polynomial.X^3+Polynomial.C 3*Polynomial.X^2+Polynomial.C 2*Polynomial.X+1 by norm_num <;> ring]
    norm_num [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]
  have ha0:OMA.S_oeis_a329475.a 0 = 1:=by simp [OMA.S_oeis_a329475.a,hT0]
  have ha1:OMA.S_oeis_a329475.a 1 = 2:=by norm_num [OMA.S_oeis_a329475.a,Finset.sum_range_succ,hT0,hT1,Nat.choose]
  have ha2:OMA.S_oeis_a329475.a 2 = 10:=by norm_num [OMA.S_oeis_a329475.a,Finset.sum_range_succ,hT0,hT1,hT2,Nat.choose]
  unfold OMA.S_oeis_a329475.S
  simp only [show (3:ℕ)=Nat.succ 2 by rfl, Finset.sum_range_succ,Finset.sum_range_zero,zero_add,ha0,ha1,ha2]
  have inv_of_mul (a b:ZMod (3^2)) (hab:a*b=1):a⁻¹=b:=by
    have hu:IsUnit a:=⟨⟨a,b,hab,by simpa [mul_comm] using hab⟩,rfl⟩
    calc
      a⁻¹ = (b*a)*a⁻¹:=by rw [mul_comm b a,hab,one_mul]
      _ = b:=by rw [mul_assoc,ZMod.mul_inv_of_unit _ hu,mul_one]
  have h0:(((-4:ZMod (3^2))^0)⁻¹)=1:=inv_of_mul _ _ (by decide)
  have h1:(((-4:ZMod (3^2))^1)⁻¹)=2:=inv_of_mul _ _ (by decide)
  have h2:(((-4:ZMod (3^2))^2)⁻¹)=4:=inv_of_mul _ _ (by decide)
  rw [h0,h1,h2]
  first | decide | norm_num
theorem registered_inert_large (p:ℕ) (hp:p.Prime) (hp' : 4 < p) (h4:p%4=3):OMA.S_oeis_a329475.S p=0:=by
  letI:Fact p.Prime:=⟨hp⟩
  let h:=(p-1)/2
  have hh:2*h+1=p:=by dsimp [h]; omega
  rw [N57.N21.N37.registered_reduction p hp' (by omega)]
  change N57.N40.USquare p=0
  rw [N57.N41.U_normalized p h (by omega) hh]
  change N57.N39.Fsquare p h 0=0
  exact N57.N71.N44.normalized_inert_zero p h (by omega) hh h4
theorem registered_inert (p:ℕ) (hp:p.Prime) (h4:p%4=3):OMA.S_oeis_a329475.S p=0:=by
  by_cases he:p=3
  · subst p; exact registered_three
  exact registered_inert_large p hp (by have:=hp.two_le; omega) h4
end
end N57.N48
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N69.N42
open N57.N71.N23 N57.N71.N24 N57.N71.N25 N57.N71.N40
noncomputable section
theorem rise_eq_rising (a:ℚ) (n:ℕ):rise a n=rising a n:=rfl
theorem central_shift_term (p h k:ℕ) (hh:2*h+1=p) :
    shiftedQ k (-(p:ℚ)/2)=centralTerm h (1/3-(p:ℚ)/2) (2/3-(p:ℚ)/2) k:=by
  have ht:2*(h:ℚ)+1=(p:ℚ):=by exact_mod_cast hh
  have ha:(1/2:ℚ)+(-(p:ℚ)/2)=-(h:ℚ):=by linarith
  have hb:(1/3:ℚ)+(-(p:ℚ)/2)=1/3-(p:ℚ)/2:=by ring
  have hc:(2/3:ℚ)+(-(p:ℚ)/2)=2/3-(p:ℚ)/2:=by ring
  have hd:1-(h:ℚ)-(1/3-(p:ℚ)/2)=7/6:=by linarith
  have he:1-(h:ℚ)-(2/3-(p:ℚ)/2)=5/6:=by linarith
  unfold shiftedQ centralTerm
  rw [ha,hb,hc,hd,he]
  simp only [rise_eq_rising]
  ring
theorem central_shift_odd (p h:ℕ) (hh:2*h+1=p) (ho:h%2=1):FQ p h (-(p:ℚ)/2)=0:=by
  have hb:rising (1/3-(p:ℚ)/2) h ≠ 0:=by
    rw [←rise_eq_rising]
    apply rise_nonzero
    intro j hj hz
    have hz' : (2:ℤ)-3*(p:ℤ)+6*(j:ℤ)=0:=by exact_mod_cast (show (2:ℚ)-3*(p:ℚ)+6*(j:ℚ)=0 by linarith)
    omega
  have hc:rising (2/3-(p:ℚ)/2) h ≠ 0:=by
    rw [←rise_eq_rising]
    apply rise_nonzero
    intro j hj hz
    have hz' : (4:ℤ)-3*(p:ℤ)+6*(j:ℤ)=0:=by exact_mod_cast (show (4:ℚ)-3*(p:ℚ)+6*(j:ℚ)=0 by linarith)
    omega
  unfold FQ
  simp_rw [central_shift_term p h _ hh]
  rw [dixon_central_odd h _ _ ho hb hc,mul_zero]
end
end N57.N69.N42
namespace N57.N69.N37
open N57.N21.N31
noncomputable section
theorem kernel_factor (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)) (hx:reduceP p x=0) :
    ∃ y:ZMod (p^2), x=(p:ZMod (p^2))*y:=by
  have hp:p.Prime:=Fact.out
  letI:NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
  have hv:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have hz:(x.val:ZMod p)=0:=by
    calc
      _ = reduceP p (x.val:ZMod (p^2)):=(map_natCast (reduceP p) _).symm
      _ = 0:=by rw [hv,hx]
  obtain ⟨k,hk⟩:=(ZMod.natCast_eq_zero_iff x.val p).mp hz
  refine ⟨(k:ZMod (p^2)),?_⟩
  calc
    x = (x.val:ZMod (p^2)):=hv.symm
    _ = _:=by rw [hk,Nat.cast_mul]
end
end N57.N69.N37
namespace N57.N69.N37
open N57.N21.N31 N57.N35
noncomputable section
def harmonic (p n:ℕ):ZMod p := ∑ j ∈ Finset.range n, ((j+1:ℕ):ZMod p)⁻¹
theorem harmonic_full_zero (p h:ℕ) [Fact p.Prime] (hh:2*h+1=p) (hp:3<p):harmonic p (2*h)=0:=by
  let f:ℕ → ZMod p:=fun j => ((j+1:ℕ):ZMod p)⁻¹
  have hr:(∑ j ∈ Finset.range (2*h), f (2*h-1-j)) = ∑ j ∈ Finset.range (2*h), f j:=by
    simpa using Finset.sum_range_reflect f (2*h)
  have he:(∑ j ∈ Finset.range (2*h), f (2*h-1-j)) = -(∑ j ∈ Finset.range (2*h), f j):=by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hn:((2*h-1-j+1:ℕ):ZMod p) = -((j+1:ℕ):ZMod p):=by
      have hs:2*h-1-j+1+(j+1)=p:=by omega
      have ht:=congrArg (fun n:ℕ => (n:ZMod p)) hs
      push_cast at ht
      rw [ZMod.natCast_self] at ht
      push_cast
      linear_combination ht
    simp only [f,hn,inv_neg]
  have h2:(2:ZMod p) ≠ 0:=by
    intro hz
    have hd:p ∣ 2:=(ZMod.natCast_eq_zero_iff 2 p).mp hz
    have:=Nat.le_of_dvd (by decide:0<2) hd
    omega
  have hs:(2:ZMod p)*(∑ j ∈ Finset.range (2*h), f j)=0:=by linear_combination he-hr
  exact (mul_eq_zero.mp hs).resolve_left h2
theorem pair_sum {R:Type*} [AddCommMonoid R] (f:ℕ → R) (h:ℕ) :
    (∑ j ∈ Finset.range (2*h), f j)=∑ j ∈ Finset.range h,(f (2*j)+f (2*j+1)):=by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+1+1 by omega,Finset.sum_range_succ (f:=f),Finset.sum_range_succ (f:=f),ih,Finset.sum_range_succ]
    ac_rfl
theorem alternating_harmonic (p h:ℕ) [Fact p.Prime] (hh:2*h+1=p) (hp:3<p) :
    (∑ j ∈ Finset.range (2*h), (-1:ZMod p)^j*((j+1:ℕ):ZMod p)⁻¹) = -harmonic p h:=by
  let f:ℕ → ZMod p:=fun j => ((j+1:ℕ):ZMod p)⁻¹
  have heven:(∑ j ∈ Finset.range h, f (2*j+1)) = (2:ZMod p)⁻¹*harmonic p h:=by
    unfold harmonic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he:2*j+1+1=2*(j+1):=by omega
    change ((2*j+1+1:ℕ):ZMod p)⁻¹ = _
    rw [he,Nat.cast_mul]
    change ((2:ZMod p)*((j+1:ℕ):ZMod p))⁻¹ = _
    first
    | exact?
    | solve | simp [mul_inv_rev, mul_comm] | simp [mul_inv, mul_comm]
  have hall:=harmonic_full_zero p h hh hp
  change (∑ j ∈ Finset.range (2*h), f j)=0 at hall
  rw [pair_sum f,Finset.sum_add_distrib,heven] at hall
  change (∑ j ∈ Finset.range (2*h), (-1:ZMod p)^j*f j) = _
  rw [pair_sum]
  have he:(∑ j ∈ Finset.range h,((-1:ZMod p)^(2*j)*f (2*j)+(-1:ZMod p)^(2*j+1)*f (2*j+1)))=
      ∑ j ∈ Finset.range h, (f (2*j)-f (2*j+1)):=by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ,pow_mul]
    norm_num <;> ring
  rw [he,Finset.sum_sub_distrib,heven]
  have h2:(2:ZMod p) ≠ 0:=by
    intro hz
    have hd:p ∣ 2:=(ZMod.natCast_eq_zero_iff 2 p).mp hz
    have:=Nat.le_of_dvd (by decide:0<2) hd
    omega
  have h2inv:=mul_inv_cancel₀ h2
  linear_combination hall - harmonic p h*h2inv
theorem harmonic_product (p h:ℕ) [Fact p.Prime] (s:ZMod (p^2)) :
    (∏ j ∈ Finset.range h, (1+(p:ZMod (p^2))*(s*((j+1:ℕ):ZMod (p^2))⁻¹))) =
      1+(p:ZMod (p^2))*(s*∑ j ∈ Finset.range h, ((j+1:ℕ):ZMod (p^2))⁻¹):=by
  rw [first_order_product _ _ (p_square_zero p), ← Finset.mul_sum]
end
end N57.N69.N37
namespace N57.N69.N41
open N57.N21.N31 N57.N39
noncomputable section
open Classical
def fullProgression (k:ℕ):ℕ := ∏ j ∈ Finset.range k,(6*j+5)*(6*j+7)
def shortProgression (p k:ℕ):ℕ := ∏ j ∈ Finset.range k,stripP p (6*j+5)*stripP p (6*j+7)
theorem unique_hit (p j l:ℕ) (hj:6*j+5=p ∨ 6*j+7=p) (hl:6*l+5=p ∨ 6*l+7=p):j=l:=by
  rcases hj with hj|hj <;> rcases hl with hl|hl <;> omega
theorem hit_succ (p k:ℕ):hasHit p (k+1) ↔ hasHit p k ∨ (6*k+5=p ∨ 6*k+7=p):=by
  constructor
  · rintro ⟨j,hj,he⟩
    by_cases h:j=k
    · exact Or.inr (by simpa [h] using he)
    · exact Or.inl ⟨j,by omega,he⟩
  · rintro (⟨j,hj,he⟩|he)
    · exact ⟨j,by omega,he⟩
    · exact ⟨k,by omega,he⟩
theorem progression_strip (p k:ℕ) :
    fullProgression k=(if hasHit p k then p else 1)*shortProgression p k:=by
  classical
  induction k with
  | zero => simp [fullProgression,shortProgression,hasHit]
  | succ k ih =>
    unfold fullProgression shortProgression
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    change fullProgression k*((6*k+5)*(6*k+7)) =
      (if hasHit p (k+1) then p else 1)*(shortProgression p k*(stripP p (6*k+5)*stripP p (6*k+7)))
    rw [ih,hit_succ]
    by_cases h:hasHit p k
    · obtain ⟨j,hj,he⟩:=h
      have h5:6*k+5≠p:=fun hh => by have:=unique_hit p j k he (Or.inl hh); omega
      have h7:6*k+7≠p:=fun hh => by have:=unique_hit p j k he (Or.inr hh); omega
      simp [show hasHit p k from ⟨j,hj,he⟩,stripP,h5,h7] <;> ring
    · by_cases h5:6*k+5=p
      · have h7:6*k+7≠p:=by omega
        simp [h,stripP,h5,h7] <;> ring
      · by_cases h7:6*k+7=p
        · simp [h,stripP,h5,h7] <;> ring
        · simp [h,stripP,h5,h7] <;> ring
theorem den_strip (p k:ℕ) :
    6^k*k.factorial*fullProgression k=(if hasHit p k then p else 1)*dixonDen p k:=by
  classical
  rw [progression_strip]
  unfold dixonDen shortProgression
  ring
noncomputable def integerNumerator (p k:ℕ) (e:ℤ):ℤ:=by
  classical
  exact (if hasHit p k then 1 else (p:ℤ))*
      ∏ j ∈ Finset.range k,((6*(j:ℤ)+3+e)*(6*(j:ℤ)+2+e)*(6*(j:ℤ)+4+e))
theorem integer_num_square (p k:ℕ) (e:ℤ) (d:ZMod (p^2)) (hd:6*d=(e:ZMod (p^2))) :
    (integerNumerator p k e:ZMod (p^2))=scale p k*dixonNumerator p k d:=by
  classical
  rw [numerator_split,hd]
  unfold integerNumerator scale
  push_cast
  congr 1 <;> (first | (split <;> simp_all) | (apply Finset.prod_congr rfl; intro j hj; push_cast <;> ring) | rfl)
theorem denominator_nonzero (p k:ℕ):dixonDen p k≠0:=by
  unfold dixonDen
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.factorial_ne_zero _))
  have h (j:ℕ):stripP p (6*j+5)*stripP p (6*j+7) ≠ 0:=by
    unfold stripP
    split <;> split <;> positivity
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ]; exact mul_ne_zero ih (h k)
end
end N57.N69.N41
namespace N57.N69.N41
open N57.N21.N31 N57.N39 N57.N71.N40
open Classical
noncomputable section
theorem integer_fraction_exact (p k:ℕ) (e:ℤ) (hp:0 < p) :
    (integerNumerator p k e:ℚ)/(dixonDen p k:ℚ)=(p:ℚ)*shiftedQ k ((e:ℚ)/6):=by
  have hden:=congrArg (fun n:ℕ => (n:ℚ)) (den_strip p k)
  push_cast at hden
  have hD:(dixonDen p k:ℚ) ≠ 0:=by exact_mod_cast denominator_nonzero p k
  have hpQ:(p:ℚ) ≠ 0:=by positivity
  have hprod:(fullProgression k:ℚ) = ∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7):=by
    unfold fullProgression
    push_cast <;> rfl
  have hN:(integerNumerator p k e:ℚ) = (if hasHit p k then 1 else (p:ℚ)) *
      (∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*((e:ℚ)/6))*(6*(j:ℚ)+2+6*((e:ℚ)/6))*(6*(j:ℚ)+4+6*((e:ℚ)/6))):=by
    unfold integerNumerator
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [shiftedQ_cleared,←hprod,hden,hN]
  by_cases h:hasHit p k <;> simp [h] <;> field_simp [hpQ,hD] <;> ring
theorem FQ_integer_fraction (p h:ℕ) (e:ℤ) (hp:0 < p) :
    FQ p h ((e:ℚ)/6) = ∑ k ∈ Finset.range (h+1),(integerNumerator p k e:ℚ)/(dixonDen p k:ℚ):=by
  unfold FQ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (integer_fraction_exact p k e hp).symm
theorem Fsquare_integer_fraction (p h:ℕ) (e:ℤ) (d:ZMod (p^2)) (hd:6*d=(e:ZMod (p^2))) :
    Fsquare p h d = ∑ k ∈ Finset.range (h+1),(integerNumerator p k e:ZMod (p^2))*(dixonDen p k:ZMod (p^2))⁻¹:=by
  unfold Fsquare
  apply Finset.sum_congr rfl
  intro k hk
  rw [integer_num_square p k e d hd]
  ring
end
end N57.N69.N41
namespace N57.N69.N44
open N57.N21.N28 N57.N21.N31 N57.N39 N57.N71.N40 N57.N69.N41 N57.N69.N42
noncomputable section
theorem sum_fraction_transfer {R:Type*} [CommRing R]
    (a d:ℕ → ℤ) (v:ℕ → R) (n:ℕ) (N D:ℤ) (w:R)
    (hd:∀ j < n, d j ≠ 0) (hv:∀ j < n, (d j:R)*v j=1)
    (hD:D ≠ 0) (hw:(D:R)*w=1)
    (hq:(∑ j ∈ Finset.range n,(a j:ℚ)/(d j:ℚ))=(N:ℚ)/(D:ℚ)) :
    (∑ j ∈ Finset.range n,(a j:R)*v j)=(N:R)*w:=by
  have hc:=clear_sum a d (fun j => ((d j:ℚ))⁻¹) n (fun j hj => by
    apply mul_inv_cancel₀; exact_mod_cast hd j hj)
  simp only [←div_eq_mul_inv] at hc
  rw [hq] at hc
  have hDq:(D:ℚ) ≠ 0:=by exact_mod_cast hD
  have hc' : (sumDen d n:ℚ)*(N:ℚ)=(sumNum a d n:ℚ)*(D:ℚ):=by
    field_simp [hDq] at hc
    linear_combination hc
  have hi:sumDen d n*N=sumNum a d n*D:=by exact_mod_cast hc'
  have hr:=congrArg (fun x:ℤ => (x:R)) hi
  push_cast at hr
  have hsum:=clear_sum a d v n hv
  have hinv:=denominator_inverse d v n hv
  calc
    _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n,v j))*((D:R)*w)*(∑ j ∈ Finset.range n,(a j:R)*v j):=by rw [hinv,hw,one_mul,one_mul]
    _ = (∏ j ∈ Finset.range n,v j)*w*(D:R)*((sumDen d n:R)*(∑ j ∈ Finset.range n,(a j:R)*v j)):=by ring
    _ = (∏ j ∈ Finset.range n,v j)*w*((sumNum a d n:R)*(D:R)):=by rw [hsum]; ring
    _ = (∏ j ∈ Finset.range n,v j)*w*((sumDen d n:R)*(N:R)):=by rw [hr]
    _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n,v j))*(N:R)*w:=by ring
    _ = _:=by rw [hinv,one_mul]
theorem dixon_fraction_transfer (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (e N D:ℤ) (d:ZMod (p^2)) (hd:6*d=(e:ZMod (p^2)))
    (hD:D ≠ 0) (hu:IsUnit (D:ZMod (p^2)))
    (hq:FQ p h ((e:ℚ)/6)=(N:ℚ)/(D:ℚ)) :
    Fsquare p h d=(N:ZMod (p^2))*(D:ZMod (p^2))⁻¹:=by
  rw [FQ_integer_fraction p h e (by omega)] at hq
  rw [Fsquare_integer_fraction p h e d hd]
  apply sum_fraction_transfer (fun k => integerNumerator p k e) (fun k => (dixonDen p k:ℤ))
    (fun k => (dixonDen p k:ZMod (p^2))⁻¹) (h+1) N D _
  · intro k hk; exact_mod_cast denominator_nonzero p k
  · intro k hk
    simpa using ZMod.mul_inv_of_unit _ (dixonDen_unit p h k hp hh (by omega))
  · exact hD
  · exact ZMod.mul_inv_of_unit _ hu
  · simpa using hq
theorem odd_central_square_zero (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (ho:h%2=1)
    (d:ZMod (p^2)) (hd:6*d=((-3*(p:ℤ)):ZMod (p^2))):Fsquare p h d=0:=by
  have hq:FQ p h (((-3*(p:ℤ):ℤ):ℚ)/6)=0/1:=by
    push_cast
    rw [show (-3*(p:ℚ))/6=-(p:ℚ)/2 by ring,central_shift_odd p h hh ho]
    norm_num
  have hd' : 6*d=((-3*(p:ℤ):ℤ):ZMod (p^2)):=by simpa only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] using hd
  have ht:=dixon_fraction_transfer p h hp hh (-3*(p:ℤ)) 0 1 d hd' (by decide) (by simp) hq
  simpa using ht
theorem int_square_cast_zero (p:ℕ) (N:ℤ) (h:(p:ℤ)^2 ∣ N):(N:ZMod (p^2))=0:=by
  obtain ⟨k,hk⟩:=h
  rw [hk,Int.cast_mul,Int.cast_pow,Int.cast_natCast,p_square_zero,zero_mul]
theorem unit_of_reduce_nonzero (p:ℕ) [Fact p.Prime] (D:ℤ) (h:(D:ZMod p) ≠ 0):IsUnit (D:ZMod (p^2)):=by
  cases D with
  | ofNat n =>
    change (((n:ℕ):ℤ):ZMod p) ≠ 0 at h
    change IsUnit (((n:ℕ):ℤ):ZMod (p^2))
    rw [Int.cast_natCast] at h ⊢
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).2
    intro hd; exact h ((ZMod.natCast_eq_zero_iff n p).2 hd)
  | negSucc n =>
    have hn:((n+1:ℕ):ZMod p) ≠ 0:=by
      intro hz; apply h; simp [Int.cast_negSucc,hz]
    have hu:IsUnit ((n+1:ℕ):ZMod (p^2)):=by
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).2
      intro hd; exact hn ((ZMod.natCast_eq_zero_iff (n+1) p).2 hd)
    simpa [Int.cast_negSucc] using hu.neg
end
end N57.N69.N44
namespace N57.N69.N44
open N57.N21.N31 N57.N39 N57.N71.N40 N57.N69.N41 N57.N69.N42 N57.N71.N43
noncomputable section
theorem inert_first_square_zero (p h m s:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (h4:p%4=3)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hmh:m ≤ h)
    (d:ZMod (p^2)) (hd:6*d=((-2*(p:ℤ):ℤ):ZMod (p^2))):Fsquare p h d=0:=by
  have hD:=firstDen_inert p m s hp h4 hs hm
  have hDz:firstDen p m s ≠ 0:=by intro hz; apply hD; simp [hz]
  have hq:FQ p h (((-2*(p:ℤ):ℤ):ℚ)/6)=(firstNum p m s:ℚ)/(firstDen p m s:ℚ):=by
    push_cast
    rw [show (-2*(p:ℚ))/6=-(p:ℚ)/3 by ring]
    exact first_fraction p h m s hp (by omega) hs hm hmh
  rw [dixon_fraction_transfer p h hp hh (-2*(p:ℤ)) (firstNum p m s) (firstDen p m s) d hd hDz (unit_of_reduce_nonzero p _ hD) hq]
  rw [int_square_cast_zero p _ (firstNum_inert p m s hp h4 hs hm),zero_mul]
theorem normalized_inert_zero (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (h4:p%4=3):Fsquare p h 0=0:=by
  have hprime:p.Prime:=Fact.out
  have h3:p%3 ≠ 0:=by
    intro hz
    have hd:3∣p:=Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hprime).mp hd with he|he <;> omega
  have h2u:IsUnit (2:ZMod (p^2)):=by simpa using small_square_unit p 2 (by omega) (by decide)
  have h3u:IsUnit (3:ZMod (p^2)):=by simpa using small_square_unit p 3 hp (by decide)
  have h6u:IsUnit (6:ZMod (p^2)):=by convert h2u.mul h3u using 1 <;> norm_num
  have h6:=ZMod.mul_inv_of_unit (6:ZMod (p^2)) h6u
  let d:ZMod (p^2):=(-2*(p:ZMod (p^2)))*(6:ZMod (p^2))⁻¹
  let e:ZMod (p^2):=(-3*(p:ZMod (p^2)))*(6:ZMod (p^2))⁻¹
  have hd:6*d=((-2*(p:ℤ):ℤ):ZMod (p^2)):=by
    push_cast; dsimp [d]; linear_combination (-2*(p:ZMod (p^2)))*h6
  have he:6*e=((-3*(p:ℤ):ℤ):ZMod (p^2)):=by
    push_cast; dsimp [e]; linear_combination (-3*(p:ZMod (p^2)))*h6
  have hd2:d^2=0:=by dsimp [d]; simp only [mul_pow,p_square_zero,mul_zero,zero_mul]
  have he2:e^2=0:=by dsimp [e]; simp only [mul_pow,p_square_zero,mul_zero,zero_mul]
  have hde:3*d=2*e:=by dsimp [d,e]; ring
  let m:=(p-1)/3
  have hm:m ≤ h:=by dsimp [m]; omega
  have hf:Fsquare p h d=0:=by
    by_cases hc:p%3=1
    · exact inert_first_square_zero p h m 2 hp hh h4 (Or.inr rfl) (by dsimp [m]; omega) hm d hd
    · exact inert_first_square_zero p h m 1 hp hh h4 (Or.inl rfl) (by dsimp [m]; omega) hm d hd
  have he' : 6*e= -3*(p:ZMod (p^2)):=by simpa only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] using he
  have hg:=odd_central_square_zero p h hp hh (by omega) e (by simpa only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] using he)
  have ht:=dixon_interpolation p h d e hd2 he2 hde
  rw [hf,hg] at ht
  simpa using ht.symm
end
end N57.N69.N44
namespace N57.N69.N46
open N57.N71.N43 N57.N71.N40
noncomputable section
def splitSlot (p:ℕ):ℕ:=(p-5)/4
def splitDen (p m s:ℕ):ℤ :=
  (∏ j ∈ (Finset.range m).erase (splitSlot p), (15-2*(p:ℤ)+12*(j:ℤ)))*
  (∏ j ∈ Finset.range m, (9-2*(s:ℤ)+6*(j:ℤ)))
theorem split_slot (p m s:ℕ) (hp:3 < p) (h4:p%4=1)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) :
    splitSlot p < m ∧ 15-2*(p:ℤ)+12*(splitSlot p:ℤ)=(p:ℤ):=by
  unfold splitSlot
  constructor
  · rcases hs with rfl|rfl <;> omega
  · have he:p=4*((p-5)/4)+5:=by omega
    have hz:=congrArg (fun n:ℕ => (n:ℤ)) he
    push_cast at hz
    omega
theorem split_denA_unique (p m s j:ℕ) (hp:3 < p) (h4:p%4=1)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hj:j < m)
    (hd:(p:ℤ) ∣ 15-2*(p:ℤ)+12*(j:ℤ)):j=splitSlot p:=by
  obtain ⟨q,hq⟩:=hd
  have hlo : -2*(p:ℤ)<15-2*(p:ℤ)+12*(j:ℤ):=by omega
  have hhi:15-2*(p:ℤ)+12*(j:ℤ)<2*(p:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hqlo : -1 ≤ q:=by
    by_contra! hn
    have hh:=mul_nonneg (show 0 ≤ (p:ℤ) by omega) (show 0 ≤ -2-q by omega)
    nlinarith
  have hqhi:q ≤ 1:=by
    by_contra! hn
    have hh:=mul_nonneg (show 0 ≤ (p:ℤ) by omega) (show 0 ≤ q-2 by omega)
    nlinarith
  have hc:q = -1 ∨ q = 0 ∨ q = 1:=by omega
  have ht:=(split_slot p m s hp h4 hs hm).2
  rcases hc with rfl|rfl|rfl <;> simp at hq <;> omega
theorem split_denB (p m s j:ℕ) (hp:3 < p)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hj:j < m) :
    ¬ (p:ℤ) ∣ 9-2*(s:ℤ)+6*(j:ℤ):=by
  rintro ⟨q,hq⟩
  have hlo:(0:ℤ)<9-2*(s:ℤ)+6*(j:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hhi:9-2*(s:ℤ)+6*(j:ℤ)<2*(p:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hqlo:1 ≤ q:=by
    by_contra! hn
    have hh:=mul_nonneg (show 0 ≤ (p:ℤ) by omega) (show 0 ≤ -q by omega)
    nlinarith
  have hqhi:q ≤ 1:=by
    by_contra! hn
    have hh:=mul_nonneg (show 0 ≤ (p:ℤ) by omega) (show 0 ≤ q-2 by omega)
    nlinarith
  have he:q=1:=by omega
  rw [he,mul_one] at hq
  rcases hs with rfl|rfl <;> omega
theorem split_den_nonzero (p m s:ℕ) [Fact p.Prime] (hp:3 < p) (h4:p%4=1)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s):(splitDen p m s:ZMod p)≠0:=by
  unfold splitDen
  push_cast
  apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intro j hj
  · have hj' := Finset.mem_erase.mp hj
    intro hz
    apply hj'.1
    apply split_denA_unique p m s j hp h4 hs hm (Finset.mem_range.mp hj'.2)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact hz
  · intro hz
    apply split_denB p m s j hp hs hm (Finset.mem_range.mp hj)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact hz
theorem split_den_factor (p m s:ℕ) (hp:3 < p) (h4:p%4=1)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s):firstDen p m s=(p:ℤ)*splitDen p m s:=by
  obtain ⟨hj,he⟩:=split_slot p m s hp h4 hs hm
  let f:ℕ → ℤ:=fun j => 15-2*(p:ℤ)+12*(j:ℤ)
  have hj' : splitSlot p ∈ Finset.range m:=Finset.mem_range.mpr hj
  have ht:(∏ j ∈ (Finset.range m).erase (splitSlot p), f j)*f (splitSlot p)=∏ j ∈ Finset.range m,f j:=by
    first | exact Finset.prod_erase_mul _ _ hj' | exact?
  have hv:f (splitSlot p)=(p:ℤ):=he
  rw [hv] at ht
  unfold firstDen splitDen
  change (∏ j ∈ Finset.range m,f j)*_= (p:ℤ)*((∏ j ∈ (Finset.range m).erase (splitSlot p),f j)*_)
  rw [←ht]
  ring
def splitNum (p m s:ℕ):ℤ :=
  (∏ j ∈ Finset.range m, (9-2*(p:ℤ)+6*(j:ℤ)))*
  (∏ j ∈ Finset.range m, (15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ)))
theorem split_first_fraction (p h m s:ℕ) [Fact p.Prime] (hp:3 < p) (h4:p%4=1)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hmh:m ≤ h) :
    FQ p h (-(p:ℚ)/3)=(splitNum p m s:ℚ)/(splitDen p m s:ℚ):=by
  rw [first_fraction p h m s hp (by omega) hs hm hmh,split_den_factor p m s hp h4 hs hm]
  have hn:firstNum p m s=(p:ℤ)*splitNum p m s:=by unfold firstNum splitNum; ring
  rw [hn]
  have hz:splitDen p m s≠0:=by intro h; exact split_den_nonzero p m s hp h4 hs hm (by simp [h])
  have hq:(splitDen p m s:ℚ)≠0:=by exact_mod_cast hz
  push_cast
  field_simp [show (p:ℚ)≠0 by positivity,hq] <;> ring
end
end N57.N69.N46
namespace N57.N69.N50
open N57.N21.N31 N57.N39 N57.N71.N40 N57.N69.N41 N57.N71.N43 N57.N69.N44 N57.N69.N46
noncomputable section
theorem split_first_square (p h m s:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (h4:p%4=1)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hmh:m ≤ h)
    (d:ZMod (p^2)) (hd:6*d=((-2*(p:ℤ)):ZMod (p^2))) :
    Fsquare p h d=(splitNum p m s:ZMod (p^2))*(splitDen p m s:ZMod (p^2))⁻¹:=by
  have hD:=split_den_nonzero p m s hp h4 hs hm
  have hDz:splitDen p m s ≠ 0:=by intro hz; apply hD; simp [hz]
  have hq:FQ p h (((-2*(p:ℤ):ℤ):ℚ)/6)=(splitNum p m s:ℚ)/(splitDen p m s:ℚ):=by
    push_cast
    rw [show (-2*(p:ℚ))/6=-(p:ℚ)/3 by ring]
    exact split_first_fraction p h m s hp h4 hs hm hmh
  exact dixon_fraction_transfer p h hp hh (-2*(p:ℤ)) _ _ d (by push_cast at hd ⊢; exact hd) hDz (unit_of_reduce_nonzero p _ hD) hq
end
end N57.N69.N50
namespace N57.N69.N41
open N57.N21.N31 N57.N35
noncomputable section
def unitFactor (p n:ℕ):ZMod (p^2):=if p ∣ n then 1 else n
theorem unitFactor_unit (p n:ℕ) [Fact p.Prime]:IsUnit (unitFactor p n):=by
  by_cases h:p ∣ n
  · simp [unitFactor,h]
  · simpa [unitFactor,h] using (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0 < 2)).2 h
def gammaNat (p n:ℕ):ZMod (p^2):=(-1:ZMod (p^2))^n*∏ j ∈ Finset.range n,unitFactor p j
theorem gammaNat_step (p n:ℕ):gammaNat p (n+1) = -gammaNat p n*unitFactor p n:=by
  unfold gammaNat
  simp only [pow_succ (-1:ZMod (p^2)) n,Finset.prod_range_succ]
  ring
theorem gammaNat_unit (p n:ℕ) [Fact p.Prime]:IsUnit (gammaNat p n):=by
  induction n with
  | zero => simp [gammaNat]
  | succ n ih => rw [gammaNat_step]; exact ih.neg.mul (unitFactor_unit p n)
def unitRecip (p n:ℕ):ZMod (p^2):=if p ∣ n then 0 else (n:ZMod (p^2))⁻¹
theorem unitFactor_shift (p n:ℕ) [Fact p.Prime] :
    unitFactor p (n+p)=unitFactor p n*(1+(p:ZMod (p^2))*unitRecip p n):=by
  have he:p ∣ n+p ↔ p ∣ n:=by
    constructor
    · intro h
      obtain ⟨a,ha⟩:=h
      refine ⟨a-1,?_⟩
      cases a with
      | zero => have hp:p.Prime:=Fact.out; simp at ha; omega
      | succ a => rw [Nat.mul_succ] at ha; simp; omega
    · intro h; exact dvd_add h (dvd_refl p)
  by_cases hd:p ∣ n
  · simp [unitFactor,unitRecip,he,hd]
  · simp only [unitFactor,unitRecip,he,hd,if_false,Nat.cast_add]
    have hu:=ZMod.mul_inv_of_unit (n:ZMod (p^2)) (by simpa [unitFactor,hd] using unitFactor_unit p n)
    linear_combination -(p:ZMod (p^2))*hu
def block (p n l:ℕ):ZMod (p^2) := ∏ j ∈ Finset.range l,unitFactor p (n+j)
theorem block_shift (p n l:ℕ) [Fact p.Prime] :
    block p (n+p) l=block p n l*(1+(p:ZMod (p^2))*∑ j ∈ Finset.range l,unitRecip p (n+j)):=by
  unfold block
  calc
    _ = ∏ j ∈ Finset.range l,unitFactor p (n+j)*(1+(p:ZMod (p^2))*unitRecip p (n+j)):=by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show n+p+j=n+j+p by omega,unitFactor_shift]
    _ = _:=by rw [Finset.prod_mul_distrib,first_order_product _ _ (p_square_zero p)]
theorem block_period_of_harmonic (p n l:ℕ) [Fact p.Prime]
    (hh:reduceP p (∑ j ∈ Finset.range l,unitRecip p (n+j))=0) :
    block p (n+p) l=block p n l:=by
  rw [block_shift,kernel_annihilate p _ hh,add_zero,mul_one]
end
end N57.N69.N41
namespace N57.N69.N42
open N57.N21.N31 N57.N35 N57.N69.N41
noncomputable section
theorem dvd_shift (p n:ℕ):p ∣ n+p ↔ p ∣ n:=by
  constructor
  · intro h
    obtain ⟨a,ha⟩:=h
    cases a with
    | zero =>
      have hn:n=0:=by simp at ha; omega
      simp [hn]
    | succ a => exact ⟨a,by rw [Nat.mul_succ] at ha; omega⟩
  · intro h; exact dvd_add h (dvd_refl p)
theorem reduce_unitFactor_shift (p n:ℕ) [Fact p.Prime] :
    reduceP p (unitFactor p (n+p))=reduceP p (unitFactor p n):=by
  rw [unitFactor_shift]
  simp [map_mul,map_add,map_natCast,ZMod.natCast_self]
theorem reduce_unitRecip_shift (p n:ℕ) [Fact p.Prime] :
    reduceP p (unitRecip p (n+p))=reduceP p (unitRecip p n):=by
  by_cases hd:p ∣ n
  · simp [unitRecip,dvd_shift,hd]
  · have h1:IsUnit (n:ZMod (p^2)):=by simpa [unitFactor,hd] using unitFactor_unit p n
    have h2:IsUnit ((n+p:ℕ):ZMod (p^2)):=by simpa [unitFactor,dvd_shift,hd] using unitFactor_unit p (n+p)
    simp only [unitRecip,dvd_shift,hd,if_false]
    rw [reduce_inv p _ h2,reduce_inv p _ h1]
    simp [map_natCast]
theorem window_sum {R:Type*} [AddCommMonoid R] (f:ℕ → R) (n l:ℕ) :
    (∑ j ∈ Finset.range (l+1), f (n+1+j))+f n =
      (∑ j ∈ Finset.range (l+1), f (n+j))+f (n+l+1):=by
  rw [Finset.sum_range_succ (f:=fun j => f (n+1+j)),Finset.sum_range_succ' (f:=fun j => f (n+j))]
  simp only [Nat.add_zero,show n+1+l=n+l+1 by omega]
  have he:(∑ j ∈ Finset.range l,f (n+1+j))=(∑ j ∈ Finset.range l,f (n+(j+1))):=by
    apply Finset.sum_congr rfl; intro j hj; congr 1; omega
  rw [he]; ac_rfl
theorem window_prod {R:Type*} [CommMonoid R] (f:ℕ → R) (n l:ℕ) :
    (∏ j ∈ Finset.range (l+1), f (n+1+j))*f n =
      (∏ j ∈ Finset.range (l+1), f (n+j))*f (n+l+1):=by
  rw [Finset.prod_range_succ (f:=fun j => f (n+1+j)),Finset.prod_range_succ' (f:=fun j => f (n+j))]
  simp only [Nat.add_zero,show n+1+l=n+l+1 by omega]
  have he:(∏ j ∈ Finset.range l,f (n+1+j))=(∏ j ∈ Finset.range l,f (n+(j+1))):=by
    apply Finset.prod_congr rfl; intro j hj; congr 1; omega
  rw [he]; ac_rfl
theorem recip_window_zero (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (∑ j ∈ Finset.range p,unitRecip p (n+j))=0:=by
  simp only [map_sum]
  induction n with
  | zero =>
    simp only [Nat.zero_add]
    rw [show Finset.range p=Finset.range (2*h+1) from congrArg Finset.range hh.symm,Finset.sum_range_succ']
    simp only [unitRecip,dvd_zero,if_true,map_zero,add_zero,zero_add]
    have he:(∑ j ∈ Finset.range (2*h),reduceP p (if p ∣ j+1 then 0 else ((j+1:ℕ):ZMod (p^2))⁻¹))=N57.N69.N37.harmonic p (2*h):=by
      unfold N57.N69.N37.harmonic
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j+1<p:=by have:=Finset.mem_range.mp hj; omega
      have hn:¬p ∣ j+1:=fun hd => by have:=Nat.le_of_dvd (show 0<j+1 by omega) hd; omega
      rw [if_neg hn,reduce_inv p _ (small_square_unit p _ hj' (by omega)),map_natCast]
    rw [he]
    exact N57.N69.N37.harmonic_full_zero p h hh hp
  | succ n ih =>
    have he:=window_sum (fun j => reduceP p (unitRecip p j)) n (2*h)
    rw [show n+2*h+1=n+p by omega,hh,reduce_unitRecip_shift p n,ih,zero_add] at he
    exact add_right_cancel (he.trans (zero_add _).symm)
theorem block_reduce_base (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (block p 0 p)=-1:=by
  unfold block
  simp only [map_prod,Nat.zero_add]
  rw [show Finset.range p=Finset.range (2*h+1) from congrArg Finset.range hh.symm,Finset.prod_range_succ']
  simp only [unitFactor,dvd_zero,if_true,map_one,mul_one,one_mul]
  have he:(∏ j ∈ Finset.range (2*h), reduceP p (if p ∣ j+1 then 1 else ((j+1:ℕ):ZMod (p^2)))) = ((2*h).factorial:ZMod p):=by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j+1<p:=by have:=Finset.mem_range.mp hj; omega
    have hn:¬p ∣ j+1:=fun hd => by have:=Nat.le_of_dvd (show 0<j+1 by omega) hd; omega
    rw [if_neg hn,map_natCast]
  rw [he,show 2*h=p-1 by omega]
  exact ZMod.wilsons_lemma p
theorem block_reduce (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (block p n p)=-1:=by
  induction n with
  | zero => exact block_reduce_base p h hp hh
  | succ n ih =>
    have he:=window_prod (fun j => reduceP p (unitFactor p j)) n (2*h)
    rw [show n+2*h+1=n+p by omega,hh,reduce_unitFactor_shift p n] at he
    have he' : reduceP p (block p (n+1) p)*reduceP p (unitFactor p n)=reduceP p (block p n p)*reduceP p (unitFactor p n):=by
      simpa [block,map_prod] using he
    have hu:reduceP p (unitFactor p n) ≠ 0:=((unitFactor_unit p n).map (reduceP p)).ne_zero
    exact (mul_right_cancel₀ hu he').trans ih
theorem gammaNat_add (p n l:ℕ) :
    gammaNat p (n+l)=(-1:ZMod (p^2))^l*gammaNat p n*block p n l:=by
  induction l with
  | zero => simp [block]
  | succ l ih =>
    rw [show n+(l+1)=n+l+1 by omega,gammaNat_step,ih]
    unfold block
    simp only [Finset.prod_range_succ,pow_succ (-1:ZMod (p^2)) l]
    ring
def gammaBlock (p n:ℕ):ZMod (p^2) := -block p n p
theorem gammaBlock_reduce (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (gammaBlock p n)=1:=by rw [gammaBlock,map_neg,block_reduce p h n hp hh,neg_neg]
theorem gammaBlock_period (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaBlock p (n+p)=gammaBlock p n:=by
  unfold gammaBlock
  rw [block_period_of_harmonic p n p (recip_window_zero p h n hp hh)]
theorem gammaNat_shift (p h n:ℕ) [Fact p.Prime] (hh:2*h+1=p) :
    gammaNat p (n+p)=gammaNat p n*gammaBlock p n:=by
  rw [gammaNat_add]
  have hs:(-1:ZMod (p^2))^p = -1:=by
    calc
      _ = (-1:ZMod (p^2))^(2*h+1):=congrArg (fun t:ℕ => (-1:ZMod (p^2))^t) hh.symm
      _ = _:=by rw [pow_add,pow_mul]; norm_num
  rw [hs]; unfold gammaBlock; ring
theorem gammaNat_iter (p h n t:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p*t)=gammaNat p n*(gammaBlock p n)^t:=by
  have hb (t:ℕ):gammaBlock p (n+p*t)=gammaBlock p n:=by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,gammaBlock_period p h _ hp hh,ih]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,gammaNat_shift p h _ hh,ih,hb t,pow_succ (gammaBlock p n) t]
    ring
theorem nilpotent_pow' {R:Type*} [CommRing R] (x:R) (hx:x^2=0) (t:ℕ) :
    (1+x)^t=1+(t:R)*x:=by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ,ih]; push_cast; linear_combination (t:R)*hx
theorem gammaNat_linear (p h n t:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p*t)=gammaNat p n*(1+(t:ZMod (p^2))*(gammaBlock p n-1)):=by
  have hz:reduceP p (gammaBlock p n-1)=0:=by rw [map_sub,gammaBlock_reduce p h n hp hh,map_one,sub_self]
  obtain ⟨z,hz'⟩:=N57.N69.N37.kernel_factor p _ hz
  have hnil:(gammaBlock p n-1)^2=0:=by rw [hz',mul_pow,p_square_zero,zero_mul]
  rw [gammaNat_iter p h n t hp hh]
  have he:=nilpotent_pow' (gammaBlock p n-1) hnil t
  rw [show 1+(gammaBlock p n-1)=gammaBlock p n by ring] at he
  rw [he]
theorem gammaNat_period (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p^2)=gammaNat p n:=by
  rw [show n+p^2=n+p*p by rw [pow_two],gammaNat_linear p h n p hp hh]
  have hz:reduceP p (gammaBlock p n-1)=0:=by rw [map_sub,gammaBlock_reduce p h n hp hh,map_one,sub_self]
  rw [kernel_annihilate p _ hz,add_zero,mul_one]
end
end N57.N69.N42
namespace N57.N69.N44
open N57.N21.N31 N57.N69.N41 N57.N69.N42
noncomputable section
def reflSign (p:ℕ):ℕ → ZMod (p^2)
  | 0 => -1
  | n+1 => reflSign p n*(if p ∣ n then 1 else -1)
theorem mirror_unit (p n:ℕ) [Fact p.Prime] (hn:n ≤ p^2) :
    unitFactor p (p^2-n)=(if p ∣ n then 1 else -1)*unitFactor p n:=by
  have ha:(p^2-n:ℕ)+n=p^2:=by omega
  have hb:=congrArg (fun x:ℕ => (x:ZMod (p^2))) ha
  push_cast at hb
  rw [p_square_zero] at hb
  have hc:=congrArg (fun x:ℕ => (x:ZMod p)) ha
  push_cast at hc
  simp at hc
  have hd:p ∣ p^2-n ↔ p ∣ n:=by
    rw [←ZMod.natCast_eq_zero_iff (p^2-n) p,←ZMod.natCast_eq_zero_iff n p]
    constructor <;> intro hz <;> rw [hz] at hc <;> simpa using hc
  by_cases h:p ∣ n
  · simp [unitFactor,h,hd]
  · simp only [unitFactor,hd,h,if_false,neg_one_mul]
    linear_combination hb
theorem gamma_reflection_nat (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (hn:n ≤ p^2+1):gammaNat p n*gammaNat p (p^2+1-n)=reflSign p n:=by
  induction n with
  | zero =>
    rw [show p^2+1-0=1+p^2 by omega,gammaNat_period p h 1 hp hh]
    simp [gammaNat,unitFactor,reflSign]
  | succ n ih =>
    have hn' : n ≤ p^2:=by omega
    have hrec:=ih (by omega)
    have hr:p^2+1-n=(p^2-n)+1:=by omega
    rw [hr,gammaNat_step,mirror_unit p n hn'] at hrec
    rw [gammaNat_step,show p^2+1-(n+1)=p^2-n by omega,reflSign]
    have hs:(if p ∣ n then (1:ZMod (p^2)) else -1)^2=1:=by split <;> ring
    calc
      _ = (gammaNat p n*(-gammaNat p (p^2-n)*((if p ∣ n then 1 else -1)*unitFactor p n)))*(if p ∣ n then 1 else -1):=by
        linear_combination (gammaNat p n*gammaNat p (p^2-n)*unitFactor p n)*hs
      _ = _:=by rw [hrec]
theorem reflSign_small (p n:ℕ) (hp:0<p) (hn:0<n) (hl:n ≤ p) :
    reflSign p n=(-1:ZMod (p^2))^n:=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz:n=0
    · subst n; simp [reflSign]
    · have hd:¬p ∣ n:=fun hd => by have:=Nat.le_of_dvd (by omega:0<n) hd; omega
      rw [reflSign,if_neg hd,ih (by omega) (by omega)]
      exact (pow_succ (-1:ZMod (p^2)) n).symm
end
end N57.N69.N44
namespace N57.N69.N45
open N57.N21.N31 N57.N69.N41 N57.N69.N42 N57.N69.N44
noncomputable section
def gammaR (p:ℕ) (x:ZMod (p^2)):ZMod (p^2):=gammaNat p x.val
def unitR (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)):ZMod (p^2) :=
  if reduceP p x = 0 then 1 else x
theorem gammaNat_mod (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p n=gammaNat p (n%(p^2)):=by
  have ht (t:ℕ):gammaNat p (n%(p^2)+p^2*t)=gammaNat p (n%(p^2)):=by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show n%(p^2)+p^2*(t+1)=n%(p^2)+p^2*t+p^2 by ring,gammaNat_period p h _ hp hh,ih]
  calc
    _ = gammaNat p (n%(p^2)+p^2*(n/(p^2))):=by rw [Nat.mod_add_div]
    _ = _:=ht _
theorem gammaR_nat (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaR p (n:ZMod (p^2))=gammaNat p n:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  unfold gammaR
  rw [ZMod.val_natCast]
  exact (gammaNat_mod p h n hp hh).symm
theorem gammaR_unit (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)):IsUnit (gammaR p x) :=
  gammaNat_unit p x.val
theorem unitR_nat (p n:ℕ) [Fact p.Prime]:unitR p (n:ZMod (p^2))=unitFactor p n:=by
  unfold unitR unitFactor
  have hz:reduceP p (n:ZMod (p^2))=0 ↔ p ∣ n:=by
    simpa only [map_natCast] using (ZMod.natCast_eq_zero_iff n p)
  by_cases hd:p ∣ n
  · rw [if_pos (hz.mpr hd),if_pos hd]
  · rw [if_neg (fun h => hd (hz.mp h)),if_neg hd]
theorem gammaR_step (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaR p (x+1)=-gammaR p x*unitR p x:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hx:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  calc
    _ = gammaR p ((x.val+1:ℕ):ZMod (p^2)):=by rw [Nat.cast_add,Nat.cast_one,hx]
    _ = gammaNat p (x.val+1):=gammaR_nat p h _ hp hh
    _ = -gammaNat p x.val*unitFactor p x.val:=gammaNat_step p _
    _ = _:=by rw [←gammaR_nat p h x.val hp hh,←unitR_nat p x.val,hx]
end
end N57.N69.N45
namespace N57.N69.N46
open N57.N21.N31 N57.N69.N41 N57.N69.N45
noncomputable section
theorem gamma_endpoint (p h m:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (x:ZMod (p^2)) :
    gammaR p (x+(m:ZMod (p^2))) = (-1:ZMod (p^2))^m*gammaR p x*
      (∏ j ∈ Finset.range m, unitR p (x+(j:ZMod (p^2)))):=by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,←add_assoc,gammaR_step p h hp hh,ih,
      pow_succ (-1:ZMod (p^2)) m,Finset.prod_range_succ]
    ring
theorem gamma_endpoint_ratio (p h m:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (x:ZMod (p^2)) :
    (∏ j ∈ Finset.range m, unitR p (x+(j:ZMod (p^2)))) =
      (-1:ZMod (p^2))^m*gammaR p (x+(m:ZMod (p^2)))*(gammaR p x)⁻¹:=by
  rw [gamma_endpoint p h m hp hh]
  have hu:=ZMod.mul_inv_of_unit _ (gammaR_unit p x)
  have hs:((-1:ZMod (p^2))^m)^2=1:=by rw [←pow_mul, Nat.mul_comm m 2,pow_mul (-1:ZMod (p^2)) 2 m]; simp
  calc
    _ = ((-1:ZMod (p^2))^m)^2*(gammaR p x*(gammaR p x)⁻¹)*
      (∏ j ∈ Finset.range m, unitR p (x+(j:ZMod (p^2)))):=by rw [hs,hu,one_mul,one_mul]
    _ = _:=by ring
end
end N57.N69.N46
namespace N57.N69.N52.N15
open N57.N21.N31 N57.N69.N41 N57.N69.N45 N57.N69.N46
noncomputable section
def uprod (p m:ℕ) [Fact p.Prime] (x:ZMod (p^2)):ZMod (p^2) :=
  ∏ j ∈ Finset.range m, unitR p (x+(j:ZMod (p^2)))
def GN (p:ℕ) (v a b c:ZMod (p^2)):ZMod (p^2) :=
  gammaR p (1+v*a)*gammaR p (1+a-b)*gammaR p (1+a-c)*gammaR p (1+v*a-b-c)
def GD (p:ℕ) (v a b c:ZMod (p^2)):ZMod (p^2) :=
  gammaR p (1+a)*gammaR p (1+v*a-b)*gammaR p (1+v*a-c)*gammaR p (1+a-b-c)
def G (p:ℕ) (v a b c:ZMod (p^2)):ZMod (p^2):=GN p v a b c*(GD p v a b c)⁻¹
theorem GD_unit (p:ℕ) [Fact p.Prime] (v a b c:ZMod (p^2)):IsUnit (GD p v a b c):=by
  unfold GD
  exact (((gammaR_unit p (1+a)).mul (gammaR_unit p (1+v*a-b))).mul
    (gammaR_unit p (1+v*a-c))).mul (gammaR_unit p (1+a-b-c))
theorem G_swap (p:ℕ) (v a b c:ZMod (p^2)):G p v a b c=G p v a c b:=by
  have hn:GN p v a b c=GN p v a c b:=by
    unfold GN; rw [show 1+v*a-b-c=1+v*a-c-b by ring]; ring
  have hd:GD p v a b c=GD p v a c b:=by
    unfold GD; rw [show 1+a-b-c=1+a-c-b by ring]; ring
  unfold G; rw [hn,hd]
theorem G_cross_first (p h m:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (v a c:ZMod (p^2)) :
    G p v a (-(m:ZMod (p^2))) c * uprod p m (1+v*a) * uprod p m (1+a-c) =
      uprod p m (1+a)*uprod p m (1+v*a-c):=by
  let b:ZMod (p^2) := -(m:ZMod (p^2))
  let A:=1+a
  let B:=1+v*a-c
  let C:=1+v*a
  let D:=1+a-c
  have he (x:ZMod (p^2)):=gamma_endpoint p h m hp hh x
  have hn:GN p v a b c=gammaR p C*gammaR p (A+(m:ZMod (p^2)))*gammaR p D*gammaR p (B+(m:ZMod (p^2))):=by
    unfold GN; dsimp [A,B,C,D,b]
    rw [show 1+a- -(m:ZMod (p^2))=1+a+m by ring,show 1+v*a- -(m:ZMod (p^2))-c=1+v*a-c+m by ring]
  have hd:GD p v a b c=gammaR p A*gammaR p (C+(m:ZMod (p^2)))*gammaR p B*gammaR p (D+(m:ZMod (p^2))):=by
    unfold GD; dsimp [A,B,C,D,b]
    rw [show 1+v*a- -(m:ZMod (p^2))=1+v*a+m by ring,show 1+a- -(m:ZMod (p^2))-c=1+a-c+m by ring]
  have hx:GN p v a b c*uprod p m C*uprod p m D=GD p v a b c*uprod p m A*uprod p m B:=by
    rw [hn,hd,he A,he B,he C,he D]
    unfold uprod; ring
  have hu:=ZMod.mul_inv_of_unit _ (GD_unit p v a b c)
  change G p v a b c*uprod p m C*uprod p m D=uprod p m A*uprod p m B
  unfold G
  linear_combination (GD p v a b c)⁻¹*hx+uprod p m A*uprod p m B*hu
theorem G_cross_central (p h r:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (v b c:ZMod (p^2)) (hv:2*v=1) :
    G p v (-(2*(r:ZMod (p^2)))) b c * uprod p r (1-2*(r:ZMod (p^2))-b)*uprod p r (1-2*(r:ZMod (p^2))-c) =
      uprod p r (1-2*(r:ZMod (p^2)))*uprod p r (1-2*(r:ZMod (p^2))-b-c):=by
  let a:ZMod (p^2) := -(2*(r:ZMod (p^2)))
  let A:=1-2*(r:ZMod (p^2))
  let B:=A-b-c
  let C:=A-b
  let D:=A-c
  have ha:v*a=-(r:ZMod (p^2)):=by dsimp [a]; linear_combination -(r:ZMod (p^2))*hv
  have h1:1+v*a=A+(r:ZMod (p^2)):=by rw [ha]; dsimp [A]; ring
  have h2:1+a-b=C:=by dsimp [a,C,A]; ring
  have h3:1+a-c=D:=by dsimp [a,D,A]; ring
  have h4:1+v*a-b-c=B+(r:ZMod (p^2)):=by rw [ha]; dsimp [B,A]; ring
  have h5:1+a=A:=by dsimp [a,A]; ring
  have h6:1+v*a-b=C+(r:ZMod (p^2)):=by rw [ha]; dsimp [C,A]; ring
  have h7:1+v*a-c=D+(r:ZMod (p^2)):=by rw [ha]; dsimp [D,A]; ring
  have h8:1+a-b-c=B:=by dsimp [a,B,A]; ring
  have hn:GN p v a b c=gammaR p (A+(r:ZMod (p^2)))*gammaR p C*gammaR p D*gammaR p (B+(r:ZMod (p^2))):=by
    unfold GN; rw [h4,h2,h3,h1]
  have hd:GD p v a b c=gammaR p A*gammaR p (C+(r:ZMod (p^2)))*gammaR p (D+(r:ZMod (p^2)))*gammaR p B:=by
    unfold GD; rw [h8,h6,h7,h5]
  have he (x:ZMod (p^2)):=gamma_endpoint p h r hp hh x
  have hx:GN p v a b c*uprod p r C*uprod p r D=GD p v a b c*uprod p r A*uprod p r B:=by
    rw [hn,hd,he A,he B,he C,he D]
    unfold uprod; ring
  have hu:=ZMod.mul_inv_of_unit _ (GD_unit p v a b c)
  change G p v a b c*uprod p r C*uprod p r D=uprod p r A*uprod p r B
  unfold G
  linear_combination (GD p v a b c)⁻¹*hx+uprod p r A*uprod p r B*hu
theorem scaled_unit_factor (p:ℕ) [Fact p.Prime] (k x:ZMod (p^2)) (z:ℤ)
    (he:(z:ZMod (p^2))=k*x) (hz:(z:ZMod p)≠0):k*unitR p x=(z:ZMod (p^2)):=by
  have hx:reduceP p x≠0:=by
    intro hn
    have h:=congrArg (reduceP p) he
    simp only [map_intCast,map_mul,hn,mul_zero] at h
    exact hz h
  rw [unitR,if_neg hx,he]
theorem scale_full (p m:ℕ) [Fact p.Prime] (k x:ZMod (p^2)) (f:ℕ→ℤ)
    (he:∀ j < m, (f j:ZMod (p^2))=k*(x+(j:ZMod (p^2)))) (hz:∀ j < m, (f j:ZMod p)≠0) :
    (∏ j ∈ Finset.range m, (f j:ZMod (p^2)))=k^m*uprod p m x:=by
  calc
    _ = ∏ j ∈ Finset.range m, k*unitR p (x+(j:ZMod (p^2))):=by
      apply Finset.prod_congr rfl
      intro j hj
      exact (scaled_unit_factor p k (x+(j:ZMod (p^2))) (f j) (he j (Finset.mem_range.mp hj)) (hz j (Finset.mem_range.mp hj))).symm
    _ = _:=by unfold uprod; rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
theorem scale_erased (p m z:ℕ) [Fact p.Prime] (k x:ZMod (p^2)) (f:ℕ→ℤ)
    (hzm:z < m) (hz0:reduceP p (x+(z:ZMod (p^2)))=0)
    (he:∀ j < m, (f j:ZMod (p^2))=k*(x+(j:ZMod (p^2)))) (hz:∀ j < m, j≠z → (f j:ZMod p)≠0) :
    k*(∏ j ∈ (Finset.range m).erase z, (f j:ZMod (p^2)))=k^m*uprod p m x:=by
  classical
  let g:ℕ→ZMod (p^2):=fun j => k*unitR p (x+(j:ZMod (p^2)))
  have hprod:(∏ j ∈ Finset.range m,g j)=k^m*uprod p m x:=by
    unfold g uprod; rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  have hval:g z=k:=by
    change k*unitR p (x+(z:ZMod (p^2)))=k
    rw [unitR,if_pos hz0,mul_one]
  have hrest:(∏ j ∈ (Finset.range m).erase z,g j)=∏ j ∈ (Finset.range m).erase z,(f j:ZMod (p^2)):=by
    apply Finset.prod_congr rfl; intro j hj
    obtain ⟨hne,hj'⟩:=Finset.mem_erase.mp hj
    exact scaled_unit_factor p k (x+(j:ZMod (p^2))) (f j) (he j (Finset.mem_range.mp hj')) (hz j (Finset.mem_range.mp hj') hne)
  have hh:=Finset.prod_erase_mul (Finset.range m) g (Finset.mem_range.mpr hzm)
  rw [hval,hrest,hprod] at hh
  simpa only [mul_comm] using hh
theorem fraction_cross (p:ℕ) (N D G:ZMod (p^2)) (hu:IsUnit D) (he:N=12*D*G):N*D⁻¹=12*G:=by
  have h:=ZMod.mul_inv_of_unit _ hu
  linear_combination D⁻¹*he+12*G*h
end
end N57.N69.N52.N15
namespace N57.N69.N52.N11
open N57.N21.N31 N57.N39 N57.N69.N44 N57.N69.N46 N57.N69.N50 N57.N69.N52.N15 N57.N69.N45
noncomputable section
theorem numeratorA_unit (p m s j:ℕ) (hp:3<p) (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hj:j < m) :
    ¬ (p:ℤ) ∣ 9-2*(p:ℤ)+6*(j:ℤ):=by
  rintro ⟨q,hq⟩
  have hlo : -2*(p:ℤ)<9-2*(p:ℤ)+6*(j:ℤ):=by omega
  have hhi:9-2*(p:ℤ)+6*(j:ℤ)<2*(p:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hqlo : -1≤q:=by
    by_contra! hn
    have hh:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤-2-q by omega)
    nlinarith
  have hqhi:q≤1:=by
    by_contra! hn
    have hh:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤q-2 by omega)
    nlinarith
  have he:q= -1 ∨ q=0 ∨ q=1:=by omega
  rcases he with rfl|rfl|rfl <;> simp at hq <;> rcases hs with rfl|rfl <;> omega
theorem numeratorB_unit (p m s j:ℕ) (hp:3<p) (h4:p%4=1) (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hj:j < m) :
    ¬ (p:ℤ) ∣ 15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ):=by
  rintro ⟨q,hq⟩
  have hlo:2*(p:ℤ)<15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hhi:15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ)<6*(p:ℤ):=by rcases hs with rfl|rfl <;> omega
  have hqlo:3≤q:=by
    by_contra! hn
    have hh:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤2-q by omega)
    nlinarith
  have hqhi:q≤5:=by
    by_contra! hn
    have hh:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤q-6 by omega)
    nlinarith
  have he:q=3 ∨ q=4 ∨ q=5:=by omega
  rcases he with rfl|rfl|rfl <;> (try norm_num at hq) <;> rcases hs with rfl|rfl <;> omega
theorem first_to_gamma (p h m s:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (h4:p%4=1)
    (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hmh:m≤h)
    (v w:ZMod (p^2)) (hv:2*v=1) (hw:3*w=1) :
    Fsquare p h (-(p:ZMod (p^2))*w)=12*G p v (v-(p:ZMod (p^2))*w) (-(m:ZMod (p^2))) (((s:ZMod (p^2))-(p:ZMod (p^2)))*w):=by
  let P:ZMod (p^2):=p
  let a:=v-P*w
  let c:=((s:ZMod (p^2))-P)*w
  let A:=1+a
  let B:=1+v*a-c
  let C:=1+v*a
  let D:=1+a-c
  have ha:6*A=9-2*P:=by
    dsimp [A,a]; linear_combination 3*hv-2*P*hw
  have hb:12*B=15-4*(s:ZMod (p^2))+2*P:=by
    dsimp [B,a,c]
    linear_combination 3*(2*v+1)*hv-2*P*(3*w)*hv-2*P*hw-4*((s:ZMod (p^2))-P)*hw
  have hc:12*C=15-2*P:=by
    dsimp [C,a]; linear_combination 3*(2*v+1)*hv-2*P*(3*w)*hv-2*P*hw
  have hd:6*D=9-2*(s:ZMod (p^2)):=by
    dsimp [D,a,c]; linear_combination 3*hv-2*(s:ZMod (p^2))*hw
  let fA:ℕ→ℤ:=fun j => 9-2*(p:ℤ)+6*(j:ℤ)
  let fB:ℕ→ℤ:=fun j => 15-4*(s:ℤ)+2*(p:ℤ)+12*(j:ℤ)
  let fC:ℕ→ℤ:=fun j => 15-2*(p:ℤ)+12*(j:ℤ)
  let fD:ℕ→ℤ:=fun j => 9-2*(s:ℤ)+6*(j:ℤ)
  have hA:=scale_full p m 6 A fA (by intro j hj; dsimp [fA]; push_cast; change 9-2*P+6*(j:ZMod (p^2))=6*(A+(j:ZMod (p^2))); linear_combination -ha) (by
    intro j hj hz; exact numeratorA_unit p m s j hp hs hm hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  have hB:=scale_full p m 12 B fB (by intro j hj; dsimp [fB]; push_cast; change 15-4*(s:ZMod (p^2))+2*P+12*(j:ZMod (p^2))=12*(B+(j:ZMod (p^2))); linear_combination -hb) (by
    intro j hj hz; exact numeratorB_unit p m s j hp h4 hs hm hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  have hD:=scale_full p m 6 D fD (by intro j hj; dsimp [fD]; push_cast; linear_combination -hd) (by
    intro j hj hz; exact split_denB p m s j hp hs hm hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  obtain ⟨hslot,hslot'⟩:=split_slot p m s hp h4 hs hm
  have hslotC:reduceP p (C+(splitSlot p:ZMod (p^2)))=0:=by
    have he:(12:ZMod (p^2))*(C+(splitSlot p:ZMod (p^2)))=P:=by
      have ht:=congrArg (fun z:ℤ => (z:ZMod (p^2))) hslot'
      push_cast at ht
      change 15-2*P+12*(splitSlot p:ZMod (p^2))=P at ht
      linear_combination hc+ht
    have hz:=congrArg (reduceP p) he
    simp only [map_mul,map_ofNat,show reduceP p P=0 by dsimp [P]; simp] at hz
    have h12:(12:ZMod p)≠0:=by
      have h2:(2:ZMod p)≠0:=by intro h; have:=Nat.le_of_dvd (by decide:0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
      have h3:(3:ZMod p)≠0:=by intro h; have:=Nat.le_of_dvd (by decide:0<3) ((ZMod.natCast_eq_zero_iff 3 p).mp h); omega
      rw [show (12:ZMod p)=2*2*3 by ring]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
    exact (mul_eq_zero.mp hz).resolve_left h12
  have hC:=scale_erased p m (splitSlot p) 12 C fC hslot hslotC (by intro j hj; dsimp [fC]; push_cast; change 15-2*P+12*(j:ZMod (p^2))=12*(C+(j:ZMod (p^2))); linear_combination -hc) (by
    intro j hj hne hz; exact hne (split_denA_unique p m s j hp h4 hs hm hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)))
  have hN:(splitNum p m s:ZMod (p^2))=6^m*12^m*uprod p m A*uprod p m B:=by
    unfold splitNum; push_cast
    have hA' := hA
    have hB' := hB
    dsimp [fA] at hA'
    dsimp [fB] at hB'
    push_cast at hA' hB'
    rw [hA',hB']; ring
  have hden:12*(splitDen p m s:ZMod (p^2))=6^m*12^m*uprod p m C*uprod p m D:=by
    unfold splitDen; push_cast
    have hC' := hC
    have hD' := hD
    dsimp [fC] at hC'
    dsimp [fD] at hD'
    push_cast at hC' hD'
    rw [←mul_assoc,hC',hD']; ring
  have hG:=G_cross_first p h m hp hh v a c
  change G p v a (-(m:ZMod (p^2))) c*uprod p m C*uprod p m D=uprod p m A*uprod p m B at hG
  have hcross:(splitNum p m s:ZMod (p^2))=12*(splitDen p m s:ZMod (p^2))*G p v a (-(m:ZMod (p^2))) c:=by
    rw [hN,hden]; linear_combination -(6:ZMod (p^2))^m*12^m*hG
  have hu:=unit_of_reduce_nonzero p _ (split_den_nonzero p m s hp h4 hs hm)
  have hshift:6*(-P*w)=((-2*(p:ℤ)):ZMod (p^2)):=by push_cast; change 6*(-P*w)= -2*P; linear_combination -2*P*hw
  change Fsquare p h (-P*w)=12*G p v a (-(m:ZMod (p^2))) c
  rw [split_first_square p h m s hp hh h4 hs hm hmh _ hshift]
  exact fraction_cross p _ _ _ hu hcross
end
end N57.N69.N52.N11
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N6.N40
open N57.N71.N23 N57.N71.N24
noncomputable section
def shiftedQ (k:ℕ) (d:ℚ):ℚ :=
  rise (1/2+d) k*rise (1/3+d) k*rise (2/3+d) k /
    ((k.factorial:ℚ)*rise (5/6) k*rise (7/6) k)
def FQ (p h:ℕ) (d:ℚ):ℚ:=(p:ℚ)*∑ k ∈ Finset.range (h+1), shiftedQ k d
theorem first_params (p m s:ℕ) (hp:p%2=1) (hs:s=1 ∨ s=2)
    (hm:p=3*m+3-s) :
    admissible (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3):=by
  unfold admissible
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hz:(9:ℤ)-2*(p:ℤ)+6*(j:ℤ)=0:=by
      exact_mod_cast (show (9:ℚ)-2*(p:ℚ)+6*(j:ℚ)=0 by linarith [hj])
    omega
  · intro j hj
    have hz:(15:ℤ)-2*(p:ℤ)+12*(j:ℤ)=0:=by
      exact_mod_cast (show (15:ℚ)-2*(p:ℚ)+12*(j:ℚ)=0 by linarith [hj])
    omega
  · intro j hj
    have hz:(9:ℤ)-2*(s:ℤ)+6*(j:ℤ)=0:=by
      exact_mod_cast (show (9:ℚ)-2*(s:ℚ)+6*(j:ℚ)=0 by linarith [hj])
    omega
theorem first_term (p m s k:ℕ) (hs:s=1 ∨ s=2) (hm:p=3*m+3-s) (hp:3 < p) :
    shiftedQ k (-(p:ℚ)/3)=termD (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3) m k:=by
  have hmQ:(p:ℚ)=3*(m:ℚ)+3-(s:ℚ):=by
    have ht:p+s=3*m+3:=by omega
    have hc:=congrArg (fun n:ℕ => (n:ℚ)) ht
    push_cast at hc; linarith
  rcases hs with rfl | rfl
  · norm_num at hmQ
    unfold shiftedQ termD
    have h0:(1/2:ℚ)+(-(p:ℚ)/3)=1/2-(p:ℚ)/3:=by ring
    have h1:(2/3:ℚ)+(-(p:ℚ)/3)=-(m:ℚ):=by linarith
    have h2:(1/3:ℚ)+(-(p:ℚ)/3)=((1:ℚ)-(p:ℚ))/3:=by ring
    have h3:1+(1/2-(p:ℚ)/3)+(m:ℚ)=5/6:=by linarith
    have h4' : 1+(1/2-(p:ℚ)/3)-((((1:ℕ):ℚ)-(p:ℚ))/3)=7/6:=by norm_num <;> ring
    rw [h0,h1,h2,h3,h4'] <;> ring
  · norm_num at hmQ
    unfold shiftedQ termD
    have h0:(1/2:ℚ)+(-(p:ℚ)/3)=1/2-(p:ℚ)/3:=by ring
    have h1:(1/3:ℚ)+(-(p:ℚ)/3)=-(m:ℚ):=by linarith
    have h2:(2/3:ℚ)+(-(p:ℚ)/3)=((2:ℚ)-(p:ℚ))/3:=by ring
    have h3:1+(1/2-(p:ℚ)/3)+(m:ℚ)=7/6:=by linarith
    have h4' : 1+(1/2-(p:ℚ)/3)-((((2:ℕ):ℚ)-(p:ℚ))/3)=5/6:=by norm_num <;> ring
    rw [h0,h1,h2,h3,h4'] <;> ring
theorem first_dixon_exact (p h m s:ℕ) (hp:3 < p) (ho:p%2=1) (hs:s=1 ∨ s=2)
    (hm:p=3*m+3-s) (hmh:m ≤ h) :
    FQ p h (-(p:ℚ)/3)=(p:ℚ)*productD (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3) m:=by
  unfold FQ
  congr 1
  calc
    _ = ∑ k ∈ Finset.range (h+1),termD (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3) m k:=by
      apply Finset.sum_congr rfl; intro k hk
      exact first_term p m s k hs hm hp
    _ = sumD (1/2-(p:ℚ)/3) (((s:ℚ)-(p:ℚ))/3) m:=by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hnot
      apply termD_zero
      by_contra! he
      exact hnot (Finset.mem_range.mpr (by omega))
    _ = _:=dixon_terminating _ _ (first_params p m s ho hs hm) m
theorem six_rise (a:ℚ) (n:ℕ):(6:ℚ)^n*rise a n=∏ j ∈ Finset.range n,(6*a+6*(j:ℚ)):=by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [pow_succ,rise_succ,Finset.prod_range_succ,←ih]; ring
theorem shiftedQ_cleared (k:ℕ) (d:ℚ) :
    shiftedQ k d=
      (∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*d)*(6*(j:ℚ)+2+6*d)*(6*(j:ℚ)+4+6*d)) /
        (6^k*(k.factorial:ℚ)*(∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7))):=by
  have he (a:ℚ):(∏ j ∈ Finset.range k,(6*a+6*(j:ℚ)))=(6:ℚ)^k*rise a k:=(six_rise a k).symm
  have hN:(∏ j ∈ Finset.range k,(6*(j:ℚ)+3+6*d)*(6*(j:ℚ)+2+6*d)*(6*(j:ℚ)+4+6*d))=
      ((6:ℚ)^k*rise (1/2+d) k)*((6:ℚ)^k*rise (1/3+d) k)*((6:ℚ)^k*rise (2/3+d) k):=by
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    congr 1
    · congr 1
      · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
      · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
    · rw [←he]; apply Finset.prod_congr rfl; intro j hj; ring
  have hD:(∏ j ∈ Finset.range k,(6*(j:ℚ)+5)*(6*(j:ℚ)+7))=
      ((6:ℚ)^k*rise (5/6) k)*((6:ℚ)^k*rise (7/6) k):=by
    rw [Finset.prod_mul_distrib]
    congr 1 <;> rw [←he] <;> apply Finset.prod_congr rfl <;> intro j hj <;> ring
  have h5:=rise_nonzero (5/6) k (fun j _ => by positivity)
  have h7:=rise_nonzero (7/6) k (fun j _ => by positivity)
  have hf:(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have h6:(6:ℚ)^k≠0:=pow_ne_zero _ (by norm_num)
  unfold shiftedQ
  rw [hN,hD]
  field_simp [h5,h7,hf,h6] <;> ring
end
end N6.N40
namespace N6.N42
open N57.N71.N23 N57.N71.N24 Polynomial
noncomputable section
theorem rise_add' (a:ℚ) (n m:ℕ):rise a (n+m)=rise a n*rise (a+n) m:=by
  induction m with
  | zero => simp [rise]
  | succ m ih => rw [show n+(m+1)=(n+m)+1 by omega,rise_succ,ih,rise_succ]; push_cast <;> ring
def omitRise (a:ℚ) (m j:ℕ):ℚ:=rise a j*rise (a+j+1) (m-j-1)
theorem rise_omit (a:ℚ) (m j:ℕ) (hj:j < m):rise a m=(a+j)*omitRise a m j:=by
  have hm:m=(j+1)+(m-j-1):=by omega
  calc
    _ = rise a ((j+1)+(m-j-1)):=by rw [←hm]
    _ = _:=by rw [rise_add',rise_succ]; unfold omitRise; push_cast <;> ring
def clearSum (a c:ℚ) (m:ℕ):ℚ :=
  ∑ k ∈ Finset.range (m+1), rise (-(m:ℚ)) k*rise a k*rise c k/(k.factorial:ℚ)*
    rise (1+a+m+k) (m-k)*rise (1+a-c+k) (m-k)
theorem clearSum_eq (a c:ℚ) (m:ℕ) (h1:rise (1+a+m) m ≠ 0) (h2:rise (1+a-c) m ≠ 0) :
    clearSum a c m=sumD a c m*rise (1+a+m) m*rise (1+a-c) m:=by
  unfold clearSum sumD
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m:=by have:=Finset.mem_range.mp hk; omega
  have hA:rise (1+a+m) m=rise (1+a+m) k*rise (1+a+m+k) (m-k):=by
    simpa [Nat.add_sub_of_le hk'] using rise_add' (1+a+m) k (m-k)
  have hB:rise (1+a-c) m=rise (1+a-c) k*rise (1+a-c+k) (m-k):=by
    simpa [Nat.add_sub_of_le hk'] using rise_add' (1+a-c) k (m-k)
  have ha:rise (1+a+m) k ≠ 0:=by intro hz; apply h1; rw [hA,hz,zero_mul]
  have hb:rise (1+a-c) k ≠ 0:=by intro hz; apply h2; rw [hB,hz,zero_mul]
  have hf:(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  unfold termD
  rw [hA,hB]
  field_simp [hf,ha,hb] <;> ring
def riseP (a:Polynomial ℚ) (n:ℕ):Polynomial ℚ := ∏ j ∈ Finset.range n, (a+C (j:ℚ))
theorem eval_riseP (x:ℚ) (a:Polynomial ℚ) (n:ℕ):(riseP a n).eval x=rise (a.eval x) n:=by
  simp [riseP,rise,Polynomial.eval_prod,Polynomial.eval_add]
def omitP (a:Polynomial ℚ) (m j:ℕ):Polynomial ℚ:=riseP a j*riseP (a+C (j:ℚ)+1) (m-j-1)
theorem eval_omitP (x:ℚ) (a:Polynomial ℚ) (m j:ℕ):(omitP a m j).eval x=omitRise (a.eval x) m j:=by
  simp [omitP,omitRise,eval_riseP,Polynomial.eval_add,Polynomial.eval_mul]
def clearP (c:ℚ) (m:ℕ):Polynomial ℚ :=
  ∑ k ∈ Finset.range (m+1), C (rise (-(m:ℚ)) k*rise c k/(k.factorial:ℚ))*riseP X k*
    riseP (1+X+C (m:ℚ)+C (k:ℚ)) (m-k)*riseP (1+X-C c+C (k:ℚ)) (m-k)
theorem eval_clearP (x c:ℚ) (m:ℕ):(clearP c m).eval x=clearSum x c m:=by
  unfold clearP clearSum
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,eval_riseP,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one]
  apply Finset.sum_congr rfl
  intro k hk
  ring
theorem regularized_dixon (a c:ℚ) (m u v:ℕ) (hu:u < m) (hv:v < m) (hr:u+1=2*(v+1)) :
    clearSum a c m*omitRise (1+a/2) m v =
      2*omitRise (1+a) m u*rise (1+a/2-c) m*rise (1+a+m) m:=by
  let P:Polynomial ℚ:=clearP c m*omitP (1+C (1/2)*X) m v
  let Q:Polynomial ℚ:=2*omitP (1+X) m u*riseP (1+C (1/2)*X-C c) m*riseP (1+X+C (m:ℚ)) m
  have hP (x:ℚ):P.eval x=clearSum x c m*omitRise (1+x/2) m v:=by
    simp only [P,Polynomial.eval_mul,eval_clearP,eval_omitP,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_X]
    rw [show (1:ℚ)/2*x=x/2 by ring]
  have hQ (x:ℚ):Q.eval x=2*omitRise (1+x) m u*rise (1+x/2-c) m*rise (1+x+m) m:=by
    simp only [Q,Polynomial.eval_mul,eval_omitP,eval_riseP,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_natCast]
    rw [show (1:ℚ)/2*x=x/2 by ring] <;> norm_num
  have he:P=Q:=by
    apply Polynomial.eq_of_infinite_eval_eq
    let f:ℕ → ℚ:=fun n => (n:ℚ)+|c|+1
    have hf:Function.Injective f:=by
      intro n l hh
      dsimp [f] at hh
      have ht:(n:ℚ)=(l:ℚ):=by linarith
      exact_mod_cast ht
    apply (Set.infinite_range_of_injective hf).mono
    rintro x ⟨n,rfl⟩
    change P.eval (f n)=Q.eval (f n)
    rw [hP,hQ]
    have hpos:0 < f n:=by dsimp [f]; positivity
    have hpc:c < f n:=by dsimp [f]; linarith [le_abs_self c, Nat.cast_nonneg (α:=ℚ) n]
    have ha:admissible (f n) c:=by
      refine ⟨?_,?_,?_⟩ <;> intro j hj <;> linarith [Nat.cast_nonneg (α:=ℚ) j]
    have hA:=rise_nonzero (1+f n+m) m (fun j _ hz => by linarith [Nat.cast_nonneg (α:=ℚ) m,Nat.cast_nonneg (α:=ℚ) j])
    have hB:=rise_nonzero (1+f n-c) m (fun j _ => ha.2.2 j)
    have hC:=rise_nonzero (1+f n/2) m (fun j _ => ha.2.1 j)
    have hrel:(1+f n+(u:ℚ))=2*(1+f n/2+(v:ℚ)):=by
      have ht:(u:ℚ)+1=2*((v:ℚ)+1):=by exact_mod_cast hr
      linarith
    have hn:(1+f n/2+(v:ℚ))≠0:=ha.2.1 v
    have hO:omitRise (1+f n/2) m v ≠ 0:=by
      intro hz; apply hC; rw [rise_omit _ _ _ hv,hz,mul_zero]
    rw [clearSum_eq _ _ _ hA hB,dixon_terminating _ _ ha]
    unfold productD
    rw [rise_omit (1+f n) m u hu, rise_omit (1+f n/2) m v hv,hrel]
    have hO' : omitRise (1+f n*(1/2)) m v ≠ 0:=by
      rw [show f n*(1/2:ℚ)=f n/2 by ring]
      exact hO
    have hO'' : omitRise (1+f n*(2:ℚ)⁻¹) m v ≠ 0:=by simpa only [one_div] using hO'
    field_simp [hB,hn,hO,hO',hO''] <;> ring_nf <;>
      (first | linear_combination (omitRise (1+f n) m u * rise (1+f n*(1/2)-c) m) * (mul_inv_cancel₀ hO') | linear_combination (omitRise (1+f n) m u * rise (1+f n*(2:ℚ)⁻¹-c) m) * (mul_inv_cancel₀ hO''))
  rw [←hP,←hQ,he]
theorem even_central_regularized (r m:ℕ) (c:ℚ) (hr:0 < r) (hm:2*r ≤ m) :
    clearSum (-(2*r:ℚ)) c m*omitRise (1-(r:ℚ)) m (r-1) =
      2*omitRise (1-(2*r:ℚ)) m (2*r-1)*rise (1-(r:ℚ)-c) m*rise (1-(2*r:ℚ)+m) m:=by
  have he:=regularized_dixon (-(2*r:ℚ)) c m (2*r-1) (r-1) (by omega) (by omega) (by omega)
  have h:(1:ℚ)+(-(2*r:ℚ))/2=1-(r:ℚ):=by ring
  rw [h] at he
  simpa only [sub_eq_add_neg,add_assoc] using he
end
end N6.N42
namespace N6.N47.N74
open N57.N71.N23 N57.N71.N24 N6.N42
noncomputable section
theorem rise_one_factorial (n:ℕ):rise 1 n=(n.factorial:ℚ):=by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [rise_succ,ih,Nat.factorial_succ] <;> push_cast <;> ring
theorem rise_neg_self (n:ℕ):rise (-(n:ℚ)) n=(-1:ℚ)^n*(n.factorial:ℚ):=by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_shift,show -(n.succ:ℚ)+1=-(n:ℚ) by push_cast; ring,ih,Nat.factorial_succ,pow_succ]
    push_cast <;> ring
theorem omit_neg_factorial (n t:ℕ) (hn:0 < n) :
    omitRise (1-(n:ℚ)) (n+t) (n-1)=(-1:ℚ)^(n-1)*((n-1).factorial:ℚ)*(t.factorial:ℚ):=by
  have hcast:((n-1:ℕ):ℚ)=(n:ℚ)-1:=by rw [Nat.cast_sub (show 1 ≤ n by omega)] <;> norm_num
  unfold omitRise
  rw [show 1-(n:ℚ)+((n-1:ℕ):ℚ)+1=1 by rw [hcast]; ring]
  rw [show 1-(n:ℚ)= -((n-1:ℕ):ℚ) by rw [hcast]; ring, rise_neg_self]
  rw [show n+t-(n-1)-1=t by omega,rise_one_factorial]
theorem rise_factorial_shift (t r:ℕ) :
    (t.factorial:ℚ)*rise (1+(t:ℚ)) r=((t+r).factorial:ℚ):=by
  rw [←rise_one_factorial t,←rise_add',rise_one_factorial]
theorem even_omit_ratio (r t:ℕ) (hr:0 < r) :
    2*omitRise (1-(2*r:ℚ)) (2*r+t) (2*r-1) * (r.factorial:ℚ)*rise (1+(t:ℚ)) r =
      (-1:ℚ)^r*((2*r).factorial:ℚ)*omitRise (1-(r:ℚ)) (2*r+t) (r-1):=by
  have h2r:0 < 2*r:=by omega
  have h₁:=omit_neg_factorial (2*r) t h2r
  push_cast at h₁
  rw [h₁,show 2*r+t=r+(r+t) by omega,omit_neg_factorial r (r+t) hr]
  have hfact₁:((2*r).factorial:ℚ)=(2*(r:ℚ))*((2*r-1).factorial:ℚ):=by
    have he:2*r=(2*r-1)+1:=by omega
    conv_lhs => rw [he,Nat.factorial_succ]
    have he' : ((2*r-1+1:ℕ):ℚ)=2*(r:ℚ):=by exact_mod_cast he.symm
    rw [Nat.cast_mul,he']
  have hfact₂:(r.factorial:ℚ)=(r:ℚ)*((r-1).factorial:ℚ):=by
    have he:r=(r-1)+1:=by omega
    conv_lhs => rw [he,Nat.factorial_succ]
    have he' : ((r-1+1:ℕ):ℚ)=(r:ℚ):=by exact_mod_cast he.symm
    rw [Nat.cast_mul,he']
  have hs:(-1:ℚ)^(2*r-1)=(-1:ℚ)^r*(-1:ℚ)^(r-1):=by
    rw [←pow_add]; congr 1 <;> omega
  rw [hs,hfact₁,hfact₂]
  have hprod:=rise_factorial_shift t r
  rw [Nat.add_comm t r] at hprod
  linear_combination (2*((-1:ℚ)^r)*((-1:ℚ)^(r-1))*((2*r-1).factorial:ℚ)*(r:ℚ)*((r-1).factorial:ℚ))*hprod
theorem rise_rectangle (x:ℚ) (m r:ℕ) :
    rise x m*rise (x+m) r=rise x r*rise (x+r) m:=by
  rw [←rise_add',←rise_add',Nat.add_comm m r]
theorem even_negative_parameter (r t:ℕ) (c:ℚ) (hr:0 < r)
    (hb:rise (1-(2*r:ℚ)-c) (2*r+t) ≠ 0) :
    sumD (-(2*r:ℚ)) c (2*r+t) =
      (-1:ℚ)^r*((2*r).factorial:ℚ)/((r.factorial:ℚ)*rise (1+(t:ℚ)) r)*
      (rise (1+(t:ℚ)-c) r/rise (1-(2*r:ℚ)-c) r):=by
  let m:=2*r+t
  let x:ℚ:=1-(2*r:ℚ)-c
  have hA:(1:ℚ)+(-(2*r:ℚ))+(m:ℚ)=1+(t:ℚ):=by dsimp [m] <;> push_cast <;> ring
  have hB:(1:ℚ)+(-(2*r:ℚ))-c=x:=by dsimp [x]; ring
  have hC:1-(r:ℚ)-c=x+(r:ℚ):=by dsimp [x]; ring
  have hD:1-(2*r:ℚ)+(m:ℚ)=1+(t:ℚ):=by dsimp [m] <;> push_cast <;> ring
  have hE:x+(m:ℚ)=1+(t:ℚ)-c:=by dsimp [x,m] <;> push_cast <;> ring
  have hpos:∀ n:ℕ, rise (1+(t:ℚ)) n ≠ 0:=by
    intro n; apply rise_nonzero; intro j hj; positivity
  have hx:rise x r ≠ 0:=by
    intro hz; apply hb
    change rise x m=0
    have he:m=r+(r+t):=by dsimp [m]; omega
    conv_lhs => rw [he,rise_add',hz,zero_mul]
  have ho:omitRise (1-(r:ℚ)) m (r-1) ≠ 0:=by
    have he:m=r+(r+t):=by dsimp [m]; omega
    rw [he,omit_neg_factorial r (r+t) hr]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) (by positivity)
  have hrF:(r.factorial:ℚ) ≠ 0:=by positivity
  have h:=even_central_regularized r m c hr (by dsimp [m]; omega)
  rw [clearSum_eq _ _ _ (by rw [hA]; exact hpos m) (by rw [hB]; exact hb),hA,hB,hC,hD] at h
  have hrect:=rise_rectangle x m r
  rw [hE] at hrect
  have hcancel:sumD (-(2*r:ℚ)) c m * rise x m * omitRise (1-(r:ℚ)) m (r-1) =
      2*omitRise (1-(2*r:ℚ)) m (2*r-1)*rise (x+(r:ℚ)) m:=by
    apply mul_left_cancel₀ (hpos m)
    linear_combination h
  have hratio:=even_omit_ratio r t hr
  change 2*omitRise (1-(2*r:ℚ)) m (2*r-1)*(r.factorial:ℚ)*rise (1+(t:ℚ)) r = _ at hratio
  change sumD (-(2*r:ℚ)) c m = ((-1:ℚ)^r*((2*r).factorial:ℚ)/((r.factorial:ℚ)*rise (1+(t:ℚ)) r))*(rise (1+(t:ℚ)-c) r/rise x r)
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hrF (hpos r)) hx)).2
  have hb' : rise x m ≠ 0:=hb
  apply mul_left_cancel₀ (mul_ne_zero hb' ho)
  calc
    _ = (sumD (-(2*r:ℚ)) c m * rise x m * omitRise (1-(r:ℚ)) m (r-1))*((r.factorial:ℚ)*rise (1+(t:ℚ)) r*rise x r):=by ring
    _ = (2*omitRise (1-(2*r:ℚ)) m (2*r-1)*(r.factorial:ℚ)*rise (1+(t:ℚ)) r)*(rise x r*rise (x+(r:ℚ)) m):=by rw [hcancel]; ring
    _ = ((-1:ℚ)^r*((2*r).factorial:ℚ)*omitRise (1-(r:ℚ)) m (r-1))*(rise x m*rise (1+(t:ℚ)-c) r):=by rw [hratio,←hrect]
    _ = _:=by ring
end
end N6.N47.N74
namespace N6.N48.N74
open N57.N71.N23 N57.N71.N24 N6.N42 N6.N47.N74 Polynomial
noncomputable section
def evenSum (r:ℕ) (b c:ℚ):ℚ := ∑ k ∈ Finset.range (2*r+1),
  rise (-(2*r:ℚ)) k*rise b k*rise c k/((k.factorial:ℚ)*rise (1-(2*r:ℚ)-b) k*rise (1-(2*r:ℚ)-c) k)
theorem rise_neg_zero (n k:ℕ) (hk:n < k):rise (-(n:ℚ)) k=0:=by
  unfold rise
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
  ring
theorem even_test (r t:ℕ) (c:ℚ) (hr:0 < r) :
    evenSum r (-((2*r+t:ℕ):ℚ)) c=sumD (-(2*r:ℚ)) c (2*r+t):=by
  unfold evenSum sumD
  calc
    _ = ∑ k ∈ Finset.range (2*r+1), termD (-(2*r:ℚ)) c (2*r+t) k:=by
      apply Finset.sum_congr rfl; intro k hk
      unfold termD
      push_cast
      ring_nf
    _ = _:=by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hn
      have hk' : 2*r < k:=by by_contra! h; exact hn (Finset.mem_range.mpr (by omega))
      have hz:=rise_neg_zero (2*r) k hk'
      push_cast at hz
      simp [termD,hz]
def centralClearP (r:ℕ) (c:ℚ):Polynomial ℚ :=
  ∑ k ∈ Finset.range (2*r+1), C (rise (-(2*r:ℚ)) k*rise c k/(k.factorial:ℚ)*rise (1-(2*r:ℚ)-c+k) (2*r-k))*
    riseP X k*riseP (C (1-(2*r:ℚ)+(k:ℚ))-X) (2*r-k)
theorem centralClear_eval (r:ℕ) (b c:ℚ) (hb:rise (1-(2*r:ℚ)-b) (2*r) ≠ 0)
    (hc:rise (1-(2*r:ℚ)-c) (2*r) ≠ 0) :
    (centralClearP r c).eval b=evenSum r b c*rise (1-(2*r:ℚ)-b) (2*r)*rise (1-(2*r:ℚ)-c) (2*r):=by
  unfold centralClearP evenSum
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,eval_riseP,Polynomial.eval_X,Polynomial.eval_sub,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k hk
  have hle:k ≤ 2*r:=by have:=Finset.mem_range.mp hk; omega
  let B:=1-(2*r:ℚ)-b
  let D:=1-(2*r:ℚ)-c
  have hB:rise B (2*r)=rise B k*rise (B+k) (2*r-k):=by simpa only [Nat.add_sub_of_le hle] using rise_add' B k (2*r-k)
  have hD:rise D (2*r)=rise D k*rise (D+k) (2*r-k):=by simpa only [Nat.add_sub_of_le hle] using rise_add' D k (2*r-k)
  have hb' : rise B k ≠ 0:=by intro hz; apply hb; change rise B (2*r)=0; rw [hB,hz,zero_mul]
  have hc' : rise D k ≠ 0:=by intro hz; apply hc; change rise D (2*r)=0; rw [hD,hz,zero_mul]
  have he:1-(2*r:ℚ)+(k:ℚ)-b=B+k:=by dsimp [B]; ring
  rw [he]
  change _=rise (-(2*r:ℚ)) k*rise b k*rise c k/((k.factorial:ℚ)*rise B k*rise D k)*rise B (2*r)*rise D (2*r)
  rw [hB,hD]
  have hf:(k.factorial:ℚ)≠0:=by positivity
  field_simp [hf,hb',hc'] <;> (dsimp [D]; ring)
theorem even_general (r:ℕ) (b c:ℚ) (hr:0 < r)
    (hc:∀ j:ℕ, 1-(2*r:ℚ)-c+j ≠ 0)
    (hb:rise (1-(2*r:ℚ)-b) (2*r) ≠ 0) :
    evenSum r b c = (-1:ℚ)^r*((2*r).factorial:ℚ)/((r.factorial:ℚ)*rise (1-(2*r:ℚ)-b) r)*
      (rise (1-(2*r:ℚ)-b-c) r/rise (1-(2*r:ℚ)-c) r):=by
  let x:=1-(2*r:ℚ)-c
  let Y:Polynomial ℚ:=C (1-(2*r:ℚ))-X
  let P:=centralClearP r c * C (r.factorial:ℚ)*riseP Y r*C (rise x r)
  let Q:=C ((-1:ℚ)^r*((2*r).factorial:ℚ))*riseP (Y-C c) r*riseP Y (2*r)*C (rise x (2*r))
  have hc' (n:ℕ):rise x n ≠ 0:=rise_nonzero x n (fun j _ => hc j)
  have hfac:(r.factorial:ℚ) ≠ 0:=by positivity
  have heval (z:ℚ) (hz:rise (1-(2*r:ℚ)-z) (2*r) ≠ 0) :
      P.eval z = evenSum r z c*rise (1-(2*r:ℚ)-z) (2*r)*rise x (2*r)*(r.factorial:ℚ)*rise (1-(2*r:ℚ)-z) r*rise x r:=by
    simp only [P,Y,Polynomial.eval_mul,Polynomial.eval_C,eval_riseP,Polynomial.eval_sub,Polynomial.eval_X,centralClear_eval r z c hz (hc' _)] <;> rfl
  have qeval (z:ℚ):Q.eval z = (-1:ℚ)^r*((2*r).factorial:ℚ)*rise (1-(2*r:ℚ)-z-c) r*rise (1-(2*r:ℚ)-z) (2*r)*rise x (2*r):=by
    simp only [Q,Y,Polynomial.eval_mul,Polynomial.eval_C,eval_riseP,Polynomial.eval_sub,Polynomial.eval_X]
  have he:P=Q:=by
    apply Polynomial.eq_of_infinite_eval_eq
    let f:ℕ → ℚ:=fun t => -((2*r+t:ℕ):ℚ)
    have hf:Function.Injective f:=by intro i j hij; dsimp [f] at hij; push_cast at hij; exact_mod_cast (show (i:ℚ)=(j:ℚ) by linarith)
    apply (Set.infinite_range_of_injective hf).mono
    rintro z ⟨t,rfl⟩
    have ht:1-(2*r:ℚ)-f t=1+(t:ℚ):=by dsimp [f]; push_cast; ring
    have hpos (n:ℕ):rise (1+(t:ℚ)) n≠0:=rise_nonzero _ _ (fun j _ => by positivity)
    change P.eval (f t) = Q.eval (f t)
    rw [heval _ (by rw [ht]; exact hpos _),qeval,ht]
    have h:=even_test r t c hr
    change evenSum r (f t) c = _ at h
    have hneg:=even_negative_parameter r t c hr (hc' _)
    change sumD (-(2*r:ℚ)) c (2*r+t) = (-1:ℚ)^r*((2*r).factorial:ℚ)/((r.factorial:ℚ)*rise (1+(t:ℚ)) r)*(rise (1+(t:ℚ)-c) r/rise x r) at hneg
    rw [h,hneg]
    field_simp [hfac,hpos r,hc' r] <;> ring
  have hb' : rise (1-(2*r:ℚ)-b) r≠0:=by
    intro hz; apply hb
    conv_lhs => rw [show 2*r=r+r by omega,rise_add',hz,zero_mul]
  have hh:=congrArg (Polynomial.eval b) he
  rw [heval _ hb,qeval] at hh
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hfac hb') (hc' r))).2
  apply mul_left_cancel₀ (mul_ne_zero hb (hc' (2*r)))
  linear_combination hh
theorem even_split_specialization (p r:ℕ) (hr:0 < r) (hp:p=4*r+1) :
    (p:ℚ)*evenSum r (1/3-(p:ℚ)/2) (2/3-(p:ℚ)/2)=
      (p:ℚ)*((-1:ℚ)^r*((2*r).factorial:ℚ)/(r.factorial:ℚ))*rise (((p:ℚ)+1)/2) r / (rise (7/6) r*rise (5/6) r):=by
  have hq:(p:ℚ)=4*(r:ℚ)+1:=by exact_mod_cast hp
  have hb:(1:ℚ)-2*(r:ℚ)-(1/3-(p:ℚ)/2)=7/6:=by linarith
  have hc:(1:ℚ)-2*(r:ℚ)-(2/3-(p:ℚ)/2)=5/6:=by linarith
  have hd:(1:ℚ)-2*(r:ℚ)-(1/3-(p:ℚ)/2)-(2/3-(p:ℚ)/2)=((p:ℚ)+1)/2:=by linarith
  have hn:rise (7/6) (2*r) ≠ 0:=rise_nonzero _ _ (fun j _ => by positivity)
  have he:=even_general r (1/3-(p:ℚ)/2) (2/3-(p:ℚ)/2) hr (fun j => by rw [hc]; positivity) (by rw [hb]; exact hn)
  rw [hb,hc] at he
  have hd' : (7/6:ℚ)-(2/3-(p:ℚ)/2)=((p:ℚ)+1)/2:=by ring
  rw [hd'] at he
  rw [he]
  have h1:rise (7/6) r ≠ 0:=rise_nonzero _ _ (fun j _ => by positivity)
  have h2:rise (5/6) r ≠ 0:=rise_nonzero _ _ (fun j _ => by positivity)
  have hf:(r.factorial:ℚ) ≠ 0:=by positivity
  field_simp [h1,h2,hf] <;> ring
end
end N6.N48.N74
namespace N57.N69.N58.N50
open N57.N21.N31 N57.N39 N57.N71.N40 N57.N69.N41 N57.N69.N42 N57.N69.N44
noncomputable section
def centralNum (p r:ℕ):ℤ:=(-1:ℤ)^r*((2*r).factorial:ℤ)*6^r*
  (∏ j ∈ Finset.range r, (3*((p:ℤ)+1)+6*(j:ℤ)))
def centralDen (p r:ℕ):ℕ:=r.factorial*shortProgression p r
theorem central_hit (p r:ℕ) [Fact p.Prime] (hp:3 < p) (hr:p=4*r+1):hasHit p r:=by
  have hprime:p.Prime:=Fact.out
  have h3:p%3≠0:=by
    intro hz
    rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero hz:3∣p) with he|he <;> omega
  have h6:p%6=1 ∨ p%6=5:=by omega
  rcases h6 with h6|h6
  · exact ⟨(p-7)/6,by omega,Or.inr (by omega)⟩
  · exact ⟨(p-5)/6,by omega,Or.inl (by omega)⟩
theorem central_den_unit (p r:ℕ) [Fact p.Prime] (hp:3 < p) (hr:p=4*r+1) :
    IsUnit (centralDen p r:ZMod (p^2)):=by
  have hu:=dixonDen_unit p (2*r) r hp (by omega) (by omega)
  have he:dixonDen p r=6^r*centralDen p r:=by unfold dixonDen centralDen shortProgression; ring
  rw [he,Nat.cast_mul,Nat.cast_pow] at hu
  first | exact isUnit_of_mul_isUnit_right hu | exact?
theorem central_den_nonzero (p r:ℕ):centralDen p r≠0:=by
  intro hz
  have he:dixonDen p r=6^r*centralDen p r:=by unfold dixonDen centralDen shortProgression; ring
  rw [hz,mul_zero] at he
  exact denominator_nonzero p r he
theorem central_exact (p r:ℕ) (hr:0 < r) (hp:p=4*r+1) :
    FQ p (2*r) (-(p:ℚ)/2)=
      (p:ℚ)*((-1:ℚ)^r*((2*r).factorial:ℚ)/(r.factorial:ℚ))*
       N57.N71.N23.rise (((p:ℚ)+1)/2) r /
       (N57.N71.N23.rise (7/6) r*N57.N71.N23.rise (5/6) r):=by
  have hh:2*(2*r)+1=p:=by omega
  unfold FQ
  simp_rw [central_shift_term p (2*r) _ hh]
  have he:(∑ k ∈ Finset.range (2*r+1), N57.N71.N25.centralTerm (2*r) (1/3-(p:ℚ)/2) (2/3-(p:ℚ)/2) k)=N6.N48.N74.evenSum r (1/3-(p:ℚ)/2) (2/3-(p:ℚ)/2):=by
    unfold N6.N48.N74.evenSum
    apply Finset.sum_congr rfl; intro k hk
    unfold N57.N71.N25.centralTerm
    push_cast <;> rfl
  rw [he]
  exact N6.N48.N74.even_split_specialization p r hr hp
open N57.N71.N23 in
theorem central_fraction (p r:ℕ) [Fact p.Prime] (hp:3 < p) (hr:p=4*r+1) :
    FQ p (2*r) (-(p:ℚ)/2)=(centralNum p r:ℚ)/(centralDen p r:ℚ):=by
  have hhit:=central_hit p r hp hr
  have hstrip:=progression_strip p r
  rw [if_pos hhit] at hstrip
  have hs:(fullProgression r:ℚ)=(p:ℚ)*(shortProgression p r:ℚ):=by exact_mod_cast hstrip
  have h1:(6:ℚ)^r*rise ((p+1:ℚ)/2) r =
      ((∏ j ∈ Finset.range r, (3*((p:ℤ)+1)+6*(j:ℤ)):ℤ):ℚ):=by
    rw [show rise ((p+1:ℚ)/2) r=N57.N71.N23.rise ((p+1:ℚ)/2) r from rfl,N57.N71.N40.six_rise]
    push_cast
    apply Finset.prod_congr rfl; intro j hj; ring
  have h2:(6:ℚ)^r*rise (7/6) r*((6:ℚ)^r*rise (5/6) r)=(fullProgression r:ℚ):=by
    rw [show rise (7/6) r=N57.N71.N23.rise (7/6) r from rfl,
        show rise (5/6) r=N57.N71.N23.rise (5/6) r from rfl,N57.N71.N40.six_rise,N57.N71.N40.six_rise]
    unfold fullProgression
    push_cast
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j hj; ring
  rw [central_exact p r (by omega) hr]
  unfold centralNum centralDen
  push_cast
  push_cast at h1
  rw [←h1]
  have hA:rise (7/6) r≠0:=N57.N71.N23.rise_nonzero _ _ (fun j _ => by positivity)
  have hB:rise (5/6) r≠0:=N57.N71.N23.rise_nonzero _ _ (fun j _ => by positivity)
  have hC:(shortProgression p r:ℚ)≠0:=by
    intro hz
    have hz' : shortProgression p r=0:=by exact_mod_cast hz
    apply central_den_nonzero p r
    simp [centralDen,hz']
  have hF:(r.factorial:ℚ)≠0:=by positivity
  have hhprod:(p:ℚ)*(shortProgression p r:ℚ)=(6:ℚ)^r*(6:ℚ)^r*rise (7/6) r*rise (5/6) r:=by
    linear_combination -hs-h2
  calc
    _ = ((p:ℚ)*(-1:ℚ)^r*((2*r).factorial:ℚ)*rise (((p:ℚ)+1)/2) r)/((r.factorial:ℚ)*rise (7/6) r*rise (5/6) r):=by field_simp [hA,hB,hF] <;> ring
    _ = _:=by
      apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hF hA) hB) (mul_ne_zero hF hC)).2
      linear_combination (-1:ℚ)^r*((2*r).factorial:ℚ)*rise (((p:ℚ)+1)/2) r*(r.factorial:ℚ)*hhprod
theorem central_square (p r:ℕ) [Fact p.Prime] (hp:3 < p) (hr:p=4*r+1)
    (d:ZMod (p^2)) (hd:6*d=((-3*(p:ℤ)):ZMod (p^2))) :
    Fsquare p (2*r) d=(centralNum p r:ZMod (p^2))*(centralDen p r:ZMod (p^2))⁻¹:=by
  have hq:FQ p (2*r) (((-3*(p:ℤ):ℤ):ℚ)/6)=(centralNum p r:ℚ)/((centralDen p r:ℤ):ℚ):=by
    push_cast
    rw [show (-3*(p:ℚ))/6=-(p:ℚ)/2 by ring]
    exact central_fraction p r hp hr
  have hz:(centralDen p r:ℤ)≠0:=by exact_mod_cast central_den_nonzero p r
  have hu:IsUnit ((centralDen p r:ℤ):ZMod (p^2)):=by simpa using central_den_unit p r hp hr
  simpa using dixon_fraction_transfer p (2*r) hp (by omega) (-3*(p:ℤ)) (centralNum p r) (centralDen p r:ℤ) d (by push_cast at hd ⊢; exact hd) hz hu hq
end
end N57.N69.N58.N50
namespace N57.N69.N58.N52.N4
open N57.N21.N31 N57.N35 N57.N39 N57.N69.N41 N57.N69.N58.N50 N57.N69.N45 N57.N69.N52.N15
noncomputable section
theorem factorial_window {R:Type*} [CommRing R] (n k:ℕ) :
    (n.factorial:R)*(∏ j ∈ Finset.range k, ((n: R)+(j:R)+1))=((n+k).factorial:R):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,←mul_assoc,ih,show n+(k+1)=n+k+1 by omega,Nat.factorial_succ]
    push_cast; ring
theorem negative_window (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) :
    2*(r.factorial:ZMod (p^2))*uprod p r (1-2*(r:ZMod (p^2))) = (-1:ZMod (p^2))^r*((2*r).factorial:ZMod (p^2)):=by
  have hprod:uprod p r (1-2*(r:ZMod (p^2)))=(-1:ZMod (p^2))^r*∏ j ∈ Finset.range r,((r:ZMod (p^2))+(j:ZMod (p^2))):=by
    unfold uprod
    rw [←Finset.prod_range_reflect (fun j:ℕ => unitR p (1-2*(r:ZMod (p^2))+(j:ZMod (p^2)))) r]
    calc
      _ = ∏ j ∈ Finset.range r, (-1:ZMod (p^2))*((r:ZMod (p^2))+(j:ZMod (p^2))):=by
        apply Finset.prod_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have he:1-2*(r:ZMod (p^2))+((r-1-j:ℕ):ZMod (p^2))=-((r:ZMod (p^2))+(j:ZMod (p^2))):=by
          rw [Nat.cast_sub (by omega:j≤r-1),Nat.cast_sub (by omega:1≤r),Nat.cast_one]; ring
        rw [he]
        have hz:reduceP p (-((r:ZMod (p^2))+(j:ZMod (p^2))))≠0:=by
          simp only [map_neg,map_add,map_natCast,neg_ne_zero]
          intro hh
          have he:((r+j:ℕ):ZMod p)=0:=by push_cast; exact hh
          have:=Nat.le_of_dvd (by omega:0<r+j) ((ZMod.natCast_eq_zero_iff (r+j) p).mp he)
          omega
        rw [unitR,if_neg hz]; ring
      _ = _:=by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  have hw:=factorial_window (R:=ZMod (p^2)) (r-1) r
  rw [show r-1+r=2*r-1 by omega] at hw
  have hprod' : (∏ j ∈ Finset.range r,(((r-1:ℕ):ZMod (p^2))+(j:ZMod (p^2))+1))=∏ j ∈ Finset.range r,((r:ZMod (p^2))+(j:ZMod (p^2))):=by
    apply Finset.prod_congr rfl; intro j hj
    rw [Nat.cast_sub (by omega:1≤r),Nat.cast_one]; ring
  rw [hprod'] at hw
  have hf (n:ℕ) (hn:0<n):(n.factorial:ZMod (p^2))=(n:ZMod (p^2))*((n-1).factorial:ZMod (p^2)):=by
    conv_lhs => rw [show n=n-1+1 by omega,Nat.factorial_succ]
    push_cast; rw [Nat.cast_sub (by omega:1≤n),Nat.cast_one]; ring
  rw [hprod,hf r hr,hf (2*r) (by omega)]
  push_cast
  linear_combination 2*(r:ZMod (p^2))*(-1:ZMod (p^2))^r*hw
theorem central_scale (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) (w:ZMod (p^2)) (hw:6*w=1) :
    6*(shortProgression p r:ZMod (p^2))=6^r*6^r*uprod p r (7*w)*uprod p r (5*w):=by
  classical
  have h6u:IsUnit (6:ZMod (p^2)):=⟨⟨6,w,hw,by rw [mul_comm]; exact hw⟩,rfl⟩
  have h6:(6:ZMod p)≠0:=by
    have he:=congrArg (reduceP p) hw
    simp only [map_mul,map_ofNat,map_one] at he
    intro hz; rw [hz,zero_mul] at he; exact zero_ne_one he
  have hlocal (j:ℕ) (hj:j < r) (t:ℕ) (ht:t=5 ∨ t=7) :
      6*unitR p ((t:ZMod (p^2))*w+(j:ZMod (p^2)))=if 6*j+t=p then 6 else ((6*j+t:ℕ):ZMod (p^2)):=by
    have he:6*((t:ZMod (p^2))*w+(j:ZMod (p^2)))=((6*j+t:ℕ):ZMod (p^2)):=by push_cast; linear_combination (t:ZMod (p^2))*hw
    have he' := congrArg (reduceP p) he
    simp only [map_mul,map_ofNat,map_natCast] at he'
    by_cases hz:6*j+t=p
    · rw [if_pos hz]
      have hh:reduceP p ((t:ZMod (p^2))*w+(j:ZMod (p^2)))=0:=by
        rw [hz,ZMod.natCast_self] at he'
        exact (mul_eq_zero.mp he').resolve_left h6
      rw [unitR,if_pos hh,mul_one]
    · rw [if_neg hz]
      have hn:reduceP p ((t:ZMod (p^2))*w+(j:ZMod (p^2)))≠0:=by
        intro h
        rw [h,mul_zero] at he'
        have hd:=(ZMod.natCast_eq_zero_iff (6*j+t) p).mp he'.symm
        have ht' := denominator_progressions p (2*r) r j (by omega) (by omega) (by omega) (by omega) hj
        rcases ht with rfl|rfl
        · exact hz (ht'.1 hd)
        · exact hz (ht'.2 hd)
      rw [unitR,if_neg hn,he]
  have hscale (k:ℕ) (hk:k≤r) :
      (if hasHit p k then (6:ZMod (p^2)) else 1)*(shortProgression p k:ZMod (p^2)) =
        (6:ZMod (p^2))^k*6^k*uprod p k (7*w)*uprod p k (5*w):=by
    induction k with
    | zero => simp [hasHit,shortProgression,uprod]
    | succ k ih =>
      have h5:=hlocal k (by omega) 5 (Or.inl rfl)
      have h7:=hlocal k (by omega) 7 (Or.inr rfl)
      have hstep:(shortProgression p (k+1):ZMod (p^2))=(shortProgression p k:ZMod (p^2))*(stripP p (6*k+5):ZMod (p^2))*(stripP p (6*k+7):ZMod (p^2)):=by
        unfold shortProgression; rw [Finset.prod_range_succ]; push_cast; ring
      have hu (x:ZMod (p^2)):uprod p (k+1) x=uprod p k x*unitR p (x+(k:ZMod (p^2))):=by unfold uprod; rw [Finset.prod_range_succ]
      rw [hstep,hit_succ]
      simp only [hu]
      have h:=ih (by omega)
      calc
        _ = ((6:ZMod (p^2))^k*6^k*uprod p k (7*w)*uprod p k (5*w))*(6*unitR p (7*w+(k:ZMod (p^2))))*(6*unitR p (5*w+(k:ZMod (p^2)))):=by
          norm_num only [Nat.cast_ofNat] at h5 h7
          rw [←h,h5,h7]
          by_cases hhit:hasHit p k
          · obtain ⟨j,hj,hj'⟩:=hhit
            have h5' : 6*k+5≠p:=fun ht => by have:=unique_hit p j k hj' (Or.inl ht); omega
            have h7' : 6*k+7≠p:=fun ht => by have:=unique_hit p j k hj' (Or.inr ht); omega
            simp [show hasHit p k from ⟨j,hj,hj'⟩,stripP,h5',h7'] <;> ring
          · by_cases h5' : 6*k+5=p
            · have h7' : 6*k+7≠p:=by omega
              simp [hhit,stripP,h5',h7'] <;> ring
            · by_cases h7' : 6*k+7=p
              · simp [hhit,stripP,h5',h7'] <;> ring
              · simp [hhit,stripP,h5',h7'] <;> ring
        _ = _:=by simp only [pow_succ (6:ZMod (p^2)) k]; ring
  have hh:=hscale r (le_refl r)
  rw [if_pos (central_hit p r (by omega) hp)] at hh
  exact hh
theorem central_to_gamma (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (v w:ZMod (p^2)) (hv:2*v=1) (hw:6*w=1) :
    Fsquare p (2*r) (-(p:ZMod (p^2))*v)=12*G p v (-(2*(r:ZMod (p^2)))) (2*w-(p:ZMod (p^2))*v) (4*w-(p:ZMod (p^2))*v):=by
  let P:ZMod (p^2):=p
  let a:ZMod (p^2) := -(2*(r:ZMod (p^2)))
  let b:=2*w-P*v
  let c:=4*w-P*v
  let y:=(P+1)*v
  have hP:P=4*(r:ZMod (p^2))+1:=by
    have he:=congrArg (fun n:ℕ => (n:ZMod (p^2))) hp
    push_cast at he
    exact he
  have hvP:P*v=2*(r:ZMod (p^2))+v:=by linear_combination v*hP+2*(r:ZMod (p^2))*hv
  have hvw:v=3*w:=by linear_combination 3*w*hv-v*hw
  have hC:1-2*(r:ZMod (p^2))-b=7*w:=by dsimp [b]; linear_combination hvP+hvw-hw
  have hD:1-2*(r:ZMod (p^2))-c=5*w:=by dsimp [c]; linear_combination hvP+hvw-hw
  have hy:1-2*(r:ZMod (p^2))-b-c=y:=by dsimp [b,c,y]; linear_combination hvP-hw
  let f:ℕ→ℤ:=fun j => 3*((p:ℤ)+1)+6*(j:ℤ)
  have hY:=scale_full p r 6 y f (by
    intro j hj; dsimp [f,y]; push_cast
    change 3*(P+1)+6*(j:ZMod (p^2))=6*((P+1)*v+(j:ZMod (p^2)))
    linear_combination -3*(P+1)*hv) (by
    intro j hj hz
    have h2:(2:ZMod p)≠0:=by intro h; have:=Nat.le_of_dvd (by decide:0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
    have h3:(3:ZMod p)≠0:=by intro h; have:=Nat.le_of_dvd (by decide:0<3) ((ZMod.natCast_eq_zero_iff 3 p).mp h); omega
    dsimp [f] at hz; push_cast at hz; rw [ZMod.natCast_self] at hz
    have hh:((2*j+1:ℕ):ZMod p)=0:=by
      apply (mul_eq_zero.mp (show (3:ZMod p)*((2*j+1:ℕ):ZMod p)=0 by push_cast; linear_combination hz)).resolve_left h3
    have:=Nat.le_of_dvd (by omega:0<2*j+1) ((ZMod.natCast_eq_zero_iff (2*j+1) p).mp hh)
    omega)
  have hN:(centralNum p r:ZMod (p^2))=(-1:ZMod (p^2))^r*((2*r).factorial:ZMod (p^2))*6^r*6^r*uprod p r y:=by
    unfold centralNum; push_cast
    have hY' := hY
    dsimp [f] at hY'
    push_cast at hY'
    rw [hY']; ring
  have hden:=central_scale p r hp hr w hw
  have hD' : 6*(centralDen p r:ZMod (p^2))=(r.factorial:ZMod (p^2))*6^r*6^r*uprod p r (7*w)*uprod p r (5*w):=by
    unfold centralDen; push_cast; linear_combination (r.factorial:ZMod (p^2))*hden
  have hA:=negative_window p r hp hr
  have hG:=G_cross_central p (2*r) r (by omega) (by omega) v b c hv
  rw [hC,hD] at hG
  have hy' : 7*w-c=y:=by linear_combination hy-hC
  rw [hy'] at hG
  have hcross:(centralNum p r:ZMod (p^2))=12*(centralDen p r:ZMod (p^2))*G p v a b c:=by
    rw [hN]
    calc
      _ = (2*(r.factorial:ZMod (p^2))*uprod p r (1-2*(r:ZMod (p^2))))*6^r*6^r*uprod p r y:=by rw [hA]
      _ = 2*((r.factorial:ZMod (p^2))*6^r*6^r*uprod p r (7*w)*uprod p r (5*w))*G p v a b c:=by
        linear_combination -2*(r.factorial:ZMod (p^2))*6^r*6^r*hG
      _ = _:=by rw [←hD']; ring
  have hshift:6*(-P*v)=((-3*(p:ℤ)):ZMod (p^2)):=by push_cast; change 6*(-P*v)= -3*P; linear_combination -3*P*hv
  change Fsquare p (2*r) (-P*v)=12*G p v a b c
  rw [central_square p r (by omega) hp _ hshift]
  exact fraction_cross p _ _ _ (central_den_unit p r (by omega) hp) hcross
end
end N57.N69.N58.N52.N4
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N69.N63.N42
open N57.N21.N31 N57.N35 N57.N69.N41
noncomputable section
theorem dvd_shift (p n:ℕ):p ∣ n+p ↔ p ∣ n:=by
  constructor
  · intro h
    obtain ⟨a,ha⟩:=h
    cases a with
    | zero =>
      have hn:n=0:=by simp at ha; omega
      simp [hn]
    | succ a => exact ⟨a,by rw [Nat.mul_succ] at ha; omega⟩
  · intro h; exact dvd_add h (dvd_refl p)
theorem reduce_unitFactor_shift (p n:ℕ) [Fact p.Prime] :
    reduceP p (unitFactor p (n+p))=reduceP p (unitFactor p n):=by
  rw [unitFactor_shift]
  simp [map_mul,map_add,map_natCast,ZMod.natCast_self]
theorem reduce_unitRecip_shift (p n:ℕ) [Fact p.Prime] :
    reduceP p (unitRecip p (n+p))=reduceP p (unitRecip p n):=by
  by_cases hd:p ∣ n
  · simp [unitRecip,dvd_shift,hd]
  · have h1:IsUnit (n:ZMod (p^2)):=by simpa [unitFactor,hd] using unitFactor_unit p n
    have h2:IsUnit ((n+p:ℕ):ZMod (p^2)):=by simpa [unitFactor,dvd_shift,hd] using unitFactor_unit p (n+p)
    simp only [unitRecip,dvd_shift,hd,if_false]
    rw [reduce_inv p _ h2,reduce_inv p _ h1]
    simp [map_natCast]
theorem window_sum {R:Type*} [AddCommMonoid R] (f:ℕ → R) (n l:ℕ) :
    (∑ j ∈ Finset.range (l+1), f (n+1+j))+f n =
      (∑ j ∈ Finset.range (l+1), f (n+j))+f (n+l+1):=by
  rw [Finset.sum_range_succ (f:=fun j => f (n+1+j)),Finset.sum_range_succ' (f:=fun j => f (n+j))]
  simp only [Nat.add_zero,show n+1+l=n+l+1 by omega]
  have he:(∑ j ∈ Finset.range l,f (n+1+j))=(∑ j ∈ Finset.range l,f (n+(j+1))):=by
    apply Finset.sum_congr rfl; intro j hj; congr 1; omega
  rw [he]; ac_rfl
theorem window_prod {R:Type*} [CommMonoid R] (f:ℕ → R) (n l:ℕ) :
    (∏ j ∈ Finset.range (l+1), f (n+1+j))*f n =
      (∏ j ∈ Finset.range (l+1), f (n+j))*f (n+l+1):=by
  rw [Finset.prod_range_succ (f:=fun j => f (n+1+j)),Finset.prod_range_succ' (f:=fun j => f (n+j))]
  simp only [Nat.add_zero,show n+1+l=n+l+1 by omega]
  have he:(∏ j ∈ Finset.range l,f (n+1+j))=(∏ j ∈ Finset.range l,f (n+(j+1))):=by
    apply Finset.prod_congr rfl; intro j hj; congr 1; omega
  rw [he]; ac_rfl
theorem recip_window_zero (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (∑ j ∈ Finset.range p,unitRecip p (n+j))=0:=by
  simp only [map_sum]
  induction n with
  | zero =>
    simp only [Nat.zero_add]
    rw [show Finset.range p=Finset.range (2*h+1) from congrArg Finset.range hh.symm,Finset.sum_range_succ']
    simp only [unitRecip,dvd_zero,if_true,map_zero,add_zero,zero_add]
    have he:(∑ j ∈ Finset.range (2*h),reduceP p (if p ∣ j+1 then 0 else ((j+1:ℕ):ZMod (p^2))⁻¹))=N57.N37.harmonic p (2*h):=by
      unfold N57.N37.harmonic
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j+1<p:=by have:=Finset.mem_range.mp hj; omega
      have hn:¬p ∣ j+1:=fun hd => by have:=Nat.le_of_dvd (show 0<j+1 by omega) hd; omega
      rw [if_neg hn,reduce_inv p _ (small_square_unit p _ hj' (by omega)),map_natCast]
    rw [he]
    exact N57.N37.harmonic_full_zero p h hh hp
  | succ n ih =>
    have he:=window_sum (fun j => reduceP p (unitRecip p j)) n (2*h)
    rw [show n+2*h+1=n+p by omega,hh,reduce_unitRecip_shift p n,ih,zero_add] at he
    exact add_right_cancel (he.trans (zero_add _).symm)
theorem block_reduce_base (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (block p 0 p)=-1:=by
  unfold block
  simp only [map_prod,Nat.zero_add]
  rw [show Finset.range p=Finset.range (2*h+1) from congrArg Finset.range hh.symm,Finset.prod_range_succ']
  simp only [unitFactor,dvd_zero,if_true,map_one,mul_one,one_mul]
  have he:(∏ j ∈ Finset.range (2*h), reduceP p (if p ∣ j+1 then 1 else ((j+1:ℕ):ZMod (p^2)))) = ((2*h).factorial:ZMod p):=by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j+1<p:=by have:=Finset.mem_range.mp hj; omega
    have hn:¬p ∣ j+1:=fun hd => by have:=Nat.le_of_dvd (show 0<j+1 by omega) hd; omega
    rw [if_neg hn,map_natCast]
  rw [he,show 2*h=p-1 by omega]
  exact ZMod.wilsons_lemma p
theorem block_reduce (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (block p n p)=-1:=by
  induction n with
  | zero => exact block_reduce_base p h hp hh
  | succ n ih =>
    have he:=window_prod (fun j => reduceP p (unitFactor p j)) n (2*h)
    rw [show n+2*h+1=n+p by omega,hh,reduce_unitFactor_shift p n] at he
    have he' : reduceP p (block p (n+1) p)*reduceP p (unitFactor p n)=reduceP p (block p n p)*reduceP p (unitFactor p n):=by
      simpa [block,map_prod] using he
    have hu:reduceP p (unitFactor p n) ≠ 0:=((unitFactor_unit p n).map (reduceP p)).ne_zero
    exact (mul_right_cancel₀ hu he').trans ih
theorem gammaNat_add (p n l:ℕ) :
    gammaNat p (n+l)=(-1:ZMod (p^2))^l*gammaNat p n*block p n l:=by
  induction l with
  | zero => simp [block]
  | succ l ih =>
    rw [show n+(l+1)=n+l+1 by omega,gammaNat_step,ih]
    unfold block
    simp only [Finset.prod_range_succ,pow_succ (-1:ZMod (p^2)) l]
    ring
def gammaBlock (p n:ℕ):ZMod (p^2) := -block p n p
theorem gammaBlock_reduce (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (gammaBlock p n)=1:=by rw [gammaBlock,map_neg,block_reduce p h n hp hh,neg_neg]
theorem gammaBlock_period (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaBlock p (n+p)=gammaBlock p n:=by
  unfold gammaBlock
  rw [block_period_of_harmonic p n p (recip_window_zero p h n hp hh)]
theorem gammaNat_shift (p h n:ℕ) [Fact p.Prime] (hh:2*h+1=p) :
    gammaNat p (n+p)=gammaNat p n*gammaBlock p n:=by
  rw [gammaNat_add]
  have hs:(-1:ZMod (p^2))^p = -1:=by
    calc
      _ = (-1:ZMod (p^2))^(2*h+1):=congrArg (fun t:ℕ => (-1:ZMod (p^2))^t) hh.symm
      _ = _:=by rw [pow_add,pow_mul]; norm_num
  rw [hs]; unfold gammaBlock; ring
theorem gammaNat_iter (p h n t:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p*t)=gammaNat p n*(gammaBlock p n)^t:=by
  have hb (t:ℕ):gammaBlock p (n+p*t)=gammaBlock p n:=by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,gammaBlock_period p h _ hp hh,ih]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,gammaNat_shift p h _ hh,ih,hb t,pow_succ (gammaBlock p n) t]
    ring
theorem nilpotent_pow' {R:Type*} [CommRing R] (x:R) (hx:x^2=0) (t:ℕ) :
    (1+x)^t=1+(t:R)*x:=by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ,ih]; push_cast; linear_combination (t:R)*hx
theorem gammaNat_linear (p h n t:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p*t)=gammaNat p n*(1+(t:ZMod (p^2))*(gammaBlock p n-1)):=by
  have hz:reduceP p (gammaBlock p n-1)=0:=by rw [map_sub,gammaBlock_reduce p h n hp hh,map_one,sub_self]
  obtain ⟨z,hz'⟩:=N57.N37.kernel_factor p _ hz
  have hnil:(gammaBlock p n-1)^2=0:=by rw [hz',mul_pow,p_square_zero,zero_mul]
  rw [gammaNat_iter p h n t hp hh]
  have he:=nilpotent_pow' (gammaBlock p n-1) hnil t
  rw [show 1+(gammaBlock p n-1)=gammaBlock p n by ring] at he
  rw [he]
theorem gammaNat_period (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p^2)=gammaNat p n:=by
  rw [show n+p^2=n+p*p by rw [pow_two],gammaNat_linear p h n p hp hh]
  have hz:reduceP p (gammaBlock p n-1)=0:=by rw [map_sub,gammaBlock_reduce p h n hp hh,map_one,sub_self]
  rw [kernel_annihilate p _ hz,add_zero,mul_one]
end
end N57.N69.N63.N42
namespace N57.N69.N63.N44
open N57.N21.N31 N57.N69.N41 N57.N69.N63.N42
noncomputable section
def reflSign (p:ℕ):ℕ → ZMod (p^2)
  | 0 => -1
  | n+1 => reflSign p n*(if p ∣ n then 1 else -1)
theorem mirror_unit (p n:ℕ) [Fact p.Prime] (hn:n ≤ p^2) :
    unitFactor p (p^2-n)=(if p ∣ n then 1 else -1)*unitFactor p n:=by
  have ha:(p^2-n:ℕ)+n=p^2:=by omega
  have hb:=congrArg (fun x:ℕ => (x:ZMod (p^2))) ha
  push_cast at hb
  rw [p_square_zero] at hb
  have hc:=congrArg (fun x:ℕ => (x:ZMod p)) ha
  push_cast at hc
  simp at hc
  have hd:p ∣ p^2-n ↔ p ∣ n:=by
    rw [←ZMod.natCast_eq_zero_iff (p^2-n) p,←ZMod.natCast_eq_zero_iff n p]
    constructor <;> intro hz <;> rw [hz] at hc <;> simpa using hc
  by_cases h:p ∣ n
  · simp [unitFactor,h,hd]
  · simp only [unitFactor,hd,h,if_false,neg_one_mul]
    linear_combination hb
theorem gamma_reflection_nat (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (hn:n ≤ p^2+1):gammaNat p n*gammaNat p (p^2+1-n)=reflSign p n:=by
  induction n with
  | zero =>
    rw [show p^2+1-0=1+p^2 by omega,gammaNat_period p h 1 hp hh]
    simp [gammaNat,unitFactor,reflSign]
  | succ n ih =>
    have hn' : n ≤ p^2:=by omega
    have hrec:=ih (by omega)
    have hr:p^2+1-n=(p^2-n)+1:=by omega
    rw [hr,gammaNat_step,mirror_unit p n hn'] at hrec
    rw [gammaNat_step,show p^2+1-(n+1)=p^2-n by omega,reflSign]
    have hs:(if p ∣ n then (1:ZMod (p^2)) else -1)^2=1:=by split <;> ring
    calc
      _ = (gammaNat p n*(-gammaNat p (p^2-n)*((if p ∣ n then 1 else -1)*unitFactor p n)))*(if p ∣ n then 1 else -1):=by
        linear_combination (gammaNat p n*gammaNat p (p^2-n)*unitFactor p n)*hs
      _ = _:=by rw [hrec]
theorem reflSign_small (p n:ℕ) (hp:0<p) (hn:0<n) (hl:n ≤ p) :
    reflSign p n=(-1:ZMod (p^2))^n:=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz:n=0
    · subst n; simp [reflSign]
    · have hd:¬p ∣ n:=fun hd => by have:=Nat.le_of_dvd (by omega:0<n) hd; omega
      rw [reflSign,if_neg hd,ih (by omega) (by omega)]
      exact (pow_succ (-1:ZMod (p^2)) n).symm
end
end N57.N69.N63.N44
namespace N57.N69.N63.N45
open N57.N21.N31 N57.N69.N41 N57.N69.N63.N42 N57.N69.N63.N44
noncomputable section
def gammaR (p:ℕ) (x:ZMod (p^2)):ZMod (p^2):=gammaNat p x.val
def unitR (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)):ZMod (p^2) :=
  if reduceP p x = 0 then 1 else x
theorem gammaNat_mod (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p n=gammaNat p (n%(p^2)):=by
  have ht (t:ℕ):gammaNat p (n%(p^2)+p^2*t)=gammaNat p (n%(p^2)):=by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show n%(p^2)+p^2*(t+1)=n%(p^2)+p^2*t+p^2 by ring,gammaNat_period p h _ hp hh,ih]
  calc
    _ = gammaNat p (n%(p^2)+p^2*(n/(p^2))):=by rw [Nat.mod_add_div]
    _ = _:=ht _
theorem gammaR_nat (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaR p (n:ZMod (p^2))=gammaNat p n:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  unfold gammaR
  rw [ZMod.val_natCast]
  exact (gammaNat_mod p h n hp hh).symm
theorem gammaR_unit (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)):IsUnit (gammaR p x) :=
  gammaNat_unit p x.val
theorem unitR_nat (p n:ℕ) [Fact p.Prime]:unitR p (n:ZMod (p^2))=unitFactor p n:=by
  unfold unitR unitFactor
  have hz:reduceP p (n:ZMod (p^2))=0 ↔ p ∣ n:=by
    simpa only [map_natCast] using (ZMod.natCast_eq_zero_iff n p)
  by_cases hd:p ∣ n
  · rw [if_pos (hz.mpr hd),if_pos hd]
  · rw [if_neg (fun h => hd (hz.mp h)),if_neg hd]
theorem gammaR_step (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaR p (x+1)=-gammaR p x*unitR p x:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hx:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  calc
    _ = gammaR p ((x.val+1:ℕ):ZMod (p^2)):=by rw [Nat.cast_add,Nat.cast_one,hx]
    _ = gammaNat p (x.val+1):=gammaR_nat p h _ hp hh
    _ = -gammaNat p x.val*unitFactor p x.val:=gammaNat_step p _
    _ = _:=by rw [←gammaR_nat p h x.val hp hh,←unitR_nat p x.val,hx]
theorem reflSign_period (p h n:ℕ) (hp:3 < p) (hh:2*h+1=p):reflSign p (n+p)=reflSign p n:=by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [reflSign_small p p (by omega) (by omega) (le_refl p),reflSign]
    calc
      (-1:ZMod (p^2))^p = (-1:ZMod (p^2))^(2*h+1):=congrArg (fun z:ℕ => (-1:ZMod (p^2))^z) hh.symm
      _ = -1:=by
        rw [pow_succ (-1:ZMod (p^2)) (2*h),pow_mul (-1:ZMod (p^2)) 2 h]
        simp
  | succ n ih =>
    have he:p ∣ n+p ↔ p ∣ n:=by
      constructor
      · rintro ⟨a,ha⟩
        cases a with
        | zero => simp at ha; omega
        | succ a => refine ⟨a,?_⟩; rw [Nat.mul_succ] at ha; omega
      · intro hd; exact dvd_add hd (dvd_refl p)
    rw [show n+1+p=(n+p)+1 by omega,reflSign,reflSign,ih]
    by_cases hd:p ∣ n
    · rw [if_pos (he.mpr hd),if_pos hd]
    · rw [if_neg (fun h => hd (he.mp h)),if_neg hd]
theorem reflSign_mod (p h n:ℕ) (hp:3 < p) (hh:2*h+1=p):reflSign p n=reflSign p (n%p):=by
  have ht (t:ℕ):reflSign p (n%p+p*t)=reflSign p (n%p):=by
    induction t with
    | zero => simp
    | succ t ih => rw [show n%p+p*(t+1)=n%p+p*t+p by ring,reflSign_period p h _ hp hh,ih]
  calc
    _ = reflSign p (n%p+p*(n/p)):=by rw [Nat.mod_add_div]
    _ = _:=ht _
theorem gammaR_reflection (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaR p x*gammaR p (1-x)=reflSign p (x.val%p):=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hn:x.val<p^2:=ZMod.val_lt x
  have hx:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have hy:((p^2+1-x.val:ℕ):ZMod (p^2))=1-x:=by
    rw [Nat.cast_sub (by omega:x.val ≤ p^2+1),Nat.cast_add,Nat.cast_one,Nat.cast_pow,p_square_zero,zero_add,hx]
  rw [←hy,gammaR_nat p h _ hp hh]
  unfold gammaR
  rw [gamma_reflection_nat p h _ hp hh (by omega),reflSign_mod p h _ hp hh]
end
end N57.N69.N63.N45
namespace N57.N69.N63.N45
open N57.N21.N31 N57.N69.N41 N57.N69.N63.N42 N57.N69.N63.N44
noncomputable section
def third (p:ℕ):ZMod (p^2):=(3:ZMod (p^2))⁻¹
def gammaTriple (p:ℕ) (x:ZMod (p^2)):ZMod (p^2) :=
  gammaR p (x*third p)*gammaR p ((x+1)*third p)*gammaR p ((x+2)*third p)
def gammaTriplication (p:ℕ) (x:ZMod (p^2)):ZMod (p^2):=gammaTriple p x*(gammaR p x)⁻¹
theorem third_mul (p:ℕ) [Fact p.Prime] (hp:3 < p):3*third p=1:=by
  unfold third
  apply ZMod.mul_inv_of_unit
  simpa using small_square_unit p 3 hp (by decide)
theorem unitR_third (p:ℕ) [Fact p.Prime] (hp:3 < p) (x:ZMod (p^2)) :
    unitR p (x*third p)=unitR p x*(if reduceP p x=0 then 1 else third p):=by
  have ht:=congrArg (reduceP p) (third_mul p hp)
  simp only [map_mul,map_one] at ht
  have hn:reduceP p (third p)≠0:=by intro hz; rw [hz,mul_zero] at ht; exact zero_ne_one ht
  have he:reduceP p (x*third p)=0 ↔ reduceP p x=0:=by
    rw [map_mul,mul_eq_zero]; simp [hn]
  unfold unitR
  by_cases hx:reduceP p x=0
  · simp only [if_pos (he.mpr hx),if_pos hx,mul_one]
  · simp only [if_neg (fun h => hx (he.mp h)),if_neg hx]
theorem gammaTriple_step (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaTriple p (x+1)=-gammaTriple p x*unitR p (x*third p):=by
  have ht:=third_mul p hp
  have he:(x+1+2)*third p=x*third p+1:=by linear_combination ht
  unfold gammaTriple
  rw [he, gammaR_step p h hp hh (x*third p)]
  have ha:x+1+1=x+2:=by ring
  rw [ha]
  ring
theorem gammaTriplication_step (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaTriplication p (x+1)=gammaTriplication p x*(if reduceP p x=0 then 1 else third p):=by
  let c:ZMod (p^2):=if reduceP p x=0 then 1 else third p
  have hu:=ZMod.mul_inv_of_unit _ (gammaR_unit p (x+1))
  have hv:=ZMod.mul_inv_of_unit _ (gammaR_unit p x)
  have hT:gammaTriple p (x+1)=-gammaTriple p x*(unitR p x*c):=by
    rw [gammaTriple_step p h hp hh,unitR_third p hp] <;> rfl
  change gammaTriplication p (x+1)=gammaTriplication p x*c
  unfold gammaTriplication
  calc
    _ = gammaTriple p (x+1)*(gammaR p (x+1))⁻¹*(gammaR p x*(gammaR p x)⁻¹):=by rw [hv,mul_one]
    _ = gammaTriple p x*(gammaR p x)⁻¹*c*(gammaR p (x+1)*(gammaR p (x+1))⁻¹):=by
      calc
        _ = (-gammaTriple p x*(unitR p x*c))*(gammaR p (x+1))⁻¹*(gammaR p x*(gammaR p x)⁻¹):=by rw [hT]
        _ = gammaTriple p x*(gammaR p x)⁻¹*c*((-gammaR p x*unitR p x)*(gammaR p (x+1))⁻¹):=by ring
        _ = _:=by rw [←gammaR_step p h hp hh x]
    _ = _:=by rw [hu,mul_one]
def unitCount (p:ℕ):ℕ → ℕ
  | 0 => 0
  | n+1 => unitCount p n + (if p ∣ n then 0 else 1)
theorem gammaTriplication_nat (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaTriplication p (n:ZMod (p^2))=gammaTriplication p 0*third p^(unitCount p n):=by
  induction n with
  | zero => simp [unitCount]
  | succ n ih =>
    rw [Nat.cast_succ,gammaTriplication_step p h hp hh,ih,unitCount]
    have hz:reduceP p (n:ZMod (p^2))=0 ↔ p ∣ n:=by
      simpa only [map_natCast] using (ZMod.natCast_eq_zero_iff n p)
    by_cases hd:p ∣ n
    · rw [if_pos (hz.mpr hd),if_pos hd] <;> simp
    · simp only [if_neg (fun h => hd (hz.mp h)),if_neg hd,pow_succ (third p) (unitCount p n)] <;> ring
end
end N57.N69.N63.N45
namespace N57.N69.N63.N50.N67
open N57.N21.N31 N57.N37 N57.N69.N41 N57.N69.N63.N42 N57.N69.N63.N45
noncomputable section
def gammaDelta (p:ℕ) (x:ZMod (p^2)):ZMod (p^2):=gammaBlock p x.val-1
theorem gammaDelta_reduce (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    reduceP p (gammaDelta p x)=0:=by rw [gammaDelta,map_sub,gammaBlock_reduce p h _ hp hh,map_one,sub_self]
theorem gammaR_linear (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x t:ZMod (p^2)) :
    gammaR p (x+(p:ZMod (p^2))*t)=gammaR p x*(1+t*gammaDelta p x):=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hx:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have ht:(t.val:ZMod (p^2))=t:=ZMod.natCast_zmod_val t
  have he:((x.val+p*t.val:ℕ):ZMod (p^2))=x+(p:ZMod (p^2))*t:=by push_cast; rw [hx,ht]
  rw [←he,gammaR_nat p h _ hp hh,gammaNat_linear p h _ _ hp hh,ht]
  rfl
theorem gammaR_inv_linear (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x t:ZMod (p^2)) :
    (gammaR p (x+(p:ZMod (p^2))*t))⁻¹=(gammaR p x)⁻¹*(1-t*gammaDelta p x):=by
  let b:=gammaDelta p x
  have hb:b*b=0:=kernel_mul_zero p b b (gammaDelta_reduce p h hp hh x) (gammaDelta_reduce p h hp hh x)
  have hu:=ZMod.mul_inv_of_unit _ (gammaR_unit p x)
  have hv:=ZMod.mul_inv_of_unit _ (gammaR_unit p (x+(p:ZMod (p^2))*t))
  have hm:gammaR p (x+(p:ZMod (p^2))*t)*((gammaR p x)⁻¹*(1-t*b))=1:=by
    rw [gammaR_linear p h hp hh]
    change gammaR p x*(1+t*b)*((gammaR p x)⁻¹*(1-t*b))=1
    calc
      _ = (gammaR p x*(gammaR p x)⁻¹)*(1-t^2*(b*b)):=by ring
      _ = 1:=by rw [hu,hb,mul_zero,sub_zero,mul_one]
  calc
    _ = (gammaR p (x+(p:ZMod (p^2))*t))⁻¹*1:=by ring
    _ = (gammaR p (x+(p:ZMod (p^2))*t))⁻¹*(gammaR p (x+(p:ZMod (p^2))*t)*((gammaR p x)⁻¹*(1-t*b))):=by rw [hm]
    _ = (gammaR p (x+(p:ZMod (p^2))*t)*(gammaR p (x+(p:ZMod (p^2))*t))⁻¹)*((gammaR p x)⁻¹*(1-t*b)):=by ring
    _ = _:=by rw [hv,one_mul]
theorem kernel_product (p:ℕ) [Fact p.Prime] (b:ℕ → ZMod (p^2)) (hb:∀ j, reduceP p (b j)=0)
    (t:ZMod (p^2)) (n:ℕ) :
    (∏ j ∈ Finset.range n, (1+t*b j))=1+t*∑ j ∈ Finset.range n,b j:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,Finset.sum_range_succ]
    have hz:reduceP p (∑ j ∈ Finset.range n,b j)=0:=by simp [map_sum,hb]
    have hnil:=kernel_mul_zero p _ _ hz (hb n)
    linear_combination t^2*hnil
def gammaFactor (p:ℕ) (inv:Bool) (x:ZMod (p^2)):ZMod (p^2):=if inv then (gammaR p x)⁻¹ else gammaR p x
def factorDelta (p:ℕ) (inv:Bool) (x:ZMod (p^2)):ZMod (p^2):=if inv then -gammaDelta p x else gammaDelta p x
theorem gammaFactor_linear (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (inv:Bool) (x t:ZMod (p^2)) :
    gammaFactor p inv (x+(p:ZMod (p^2))*t)=gammaFactor p inv x*(1+t*factorDelta p inv x):=by
  cases inv <;> simp only [gammaFactor,factorDelta,Bool.false_eq_true,if_false,if_true]
  · exact gammaR_linear p h hp hh x t
  · rw [gammaR_inv_linear p h hp hh]; ring
def gammaRatio (p n:ℕ) (inv:ℕ → Bool) (x a:ℕ → ZMod (p^2)) (t:ZMod (p^2)):ZMod (p^2) :=
    ∏ j ∈ Finset.range n, gammaFactor p (inv j) (x j+(p:ZMod (p^2))*(t*a j))
theorem gammaRatio_linear (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (inv:ℕ → Bool) (x a:ℕ → ZMod (p^2)) (t:ZMod (p^2)) :
    gammaRatio p n inv x a t=gammaRatio p n inv x a 0*(1+t*∑ j ∈ Finset.range n, a j*factorDelta p (inv j) (x j)):=by
  let b:ℕ → ZMod (p^2):=fun j => a j*factorDelta p (inv j) (x j)
  have hb (j:ℕ):reduceP p (b j)=0:=by
    unfold b factorDelta
    cases inv j <;> simp [map_mul,map_neg,gammaDelta_reduce p h hp hh]
  have he:∀ j:ℕ, gammaFactor p (inv j) (x j+(p:ZMod (p^2))*(t*a j))=
      gammaFactor p (inv j) (x j)*(1+t*b j):=by
    intro j; rw [gammaFactor_linear p h hp hh]; dsimp [b]; ring
  unfold gammaRatio
  simp_rw [he]
  rw [Finset.prod_mul_distrib,kernel_product p b hb]
  simp [b]
theorem gammaRatio_interpolation (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (inv:ℕ → Bool) (x a:ℕ → ZMod (p^2)) (t u:ZMod (p^2)) (htu:3*t=2*u) :
    3*gammaRatio p n inv x a t-2*gammaRatio p n inv x a u=gammaRatio p n inv x a 0:=by
  rw [gammaRatio_linear p h n hp hh inv x a t,gammaRatio_linear p h n hp hh inv x a u]
  linear_combination gammaRatio p n inv x a 0*(∑ j ∈ Finset.range n,a j*factorDelta p (inv j) (x j))*htu
end
end N57.N69.N63.N50.N67
namespace N57.N69.N63.N52.N15
open N57.N21.N31 N57.N69.N41 N57.N69.N63.N45
noncomputable section
def uprod (p m:ℕ) [Fact p.Prime] (x:ZMod (p^2)):ZMod (p^2) :=
  ∏ j ∈ Finset.range m, unitR p (x+(j:ZMod (p^2)))
def GN (p:ℕ) (v a b c:ZMod (p^2)):ZMod (p^2) :=
  gammaR p (1+v*a)*gammaR p (1+a-b)*gammaR p (1+a-c)*gammaR p (1+v*a-b-c)
def GD (p:ℕ) (v a b c:ZMod (p^2)):ZMod (p^2) :=
  gammaR p (1+a)*gammaR p (1+v*a-b)*gammaR p (1+v*a-c)*gammaR p (1+a-b-c)
def G (p:ℕ) (v a b c:ZMod (p^2)):ZMod (p^2):=GN p v a b c*(GD p v a b c)⁻¹
theorem GD_unit (p:ℕ) [Fact p.Prime] (v a b c:ZMod (p^2)):IsUnit (GD p v a b c):=by
  unfold GD
  exact (((gammaR_unit p (1+a)).mul (gammaR_unit p (1+v*a-b))).mul
    (gammaR_unit p (1+v*a-c))).mul (gammaR_unit p (1+a-b-c))
theorem G_swap (p:ℕ) (v a b c:ZMod (p^2)):G p v a b c=G p v a c b:=by
  have hn:GN p v a b c=GN p v a c b:=by
    unfold GN; rw [show 1+v*a-b-c=1+v*a-c-b by ring]; ring
  have hd:GD p v a b c=GD p v a c b:=by
    unfold GD; rw [show 1+a-b-c=1+a-c-b by ring]; ring
  unfold G; rw [hn,hd]
end
end N57.N69.N63.N52.N15
namespace N57.N69.N63.N54.N3
open N57.N21.N31 N57.N69.N63.N45 N57.N69.N63.N50.N67 N57.N69.N63.N52.N15
noncomputable section
def args (p:ℕ) (v a b c:ZMod (p^2)):ℕ → ZMod (p^2)
  | 0 => 1+v*a
  | 1 => 1+a-b
  | 2 => 1+a-c
  | 3 => 1+v*a-b-c
  | 4 => 1+a
  | 5 => 1+v*a-b
  | 6 => 1+v*a-c
  | _ => 1+a-b-c
def slopes (p:ℕ) (v:ZMod (p^2)):ℕ → ZMod (p^2)
  | 0 => v
  | 1 => 0
  | 2 => 0
  | 3 => v-2
  | 4 => 1
  | 5 => v-1
  | 6 => v-1
  | _ => -1
def inverted (j:ℕ):Bool:=decide (4≤j)
theorem ratio_as_G (p:ℕ) [Fact p.Prime] (v a b c t:ZMod (p^2)) :
    gammaRatio p 8 inverted (args p v a b c) (slopes p v) t =
      G p v (a+(p:ZMod (p^2))*t) (b+(p:ZMod (p^2))*t) (c+(p:ZMod (p^2))*t):=by
  let P:ZMod (p^2):=p
  let A:=a+P*t
  let B:=b+P*t
  let C:=c+P*t
  have h0:args p v a b c 0+P*(t*slopes p v 0)=1+v*A:=by
    change 1+v*a+P*(t*(v))=1+v*(a+P*t)
    ring
  have h1:args p v a b c 1+P*(t*slopes p v 1)=1+A-B:=by
    change 1+a-b+P*(t*(0))=1+(a+P*t)-(b+P*t)
    ring
  have h2:args p v a b c 2+P*(t*slopes p v 2)=1+A-C:=by
    change 1+a-c+P*(t*(0))=1+(a+P*t)-(c+P*t)
    ring
  have h3:args p v a b c 3+P*(t*slopes p v 3)=1+v*A-B-C:=by
    change 1+v*a-b-c+P*(t*(v-2))=1+v*(a+P*t)-(b+P*t)-(c+P*t)
    ring
  have h4:args p v a b c 4+P*(t*slopes p v 4)=1+A:=by
    change 1+a+P*(t*(1))=1+(a+P*t)
    ring
  have h5:args p v a b c 5+P*(t*slopes p v 5)=1+v*A-B:=by
    change 1+v*a-b+P*(t*(v-1))=1+v*(a+P*t)-(b+P*t)
    ring
  have h6:args p v a b c 6+P*(t*slopes p v 6)=1+v*A-C:=by
    change 1+v*a-c+P*(t*(v-1))=1+v*(a+P*t)-(c+P*t)
    ring
  have h7:args p v a b c 7+P*(t*slopes p v 7)=1+A-B-C:=by
    change 1+a-b-c+P*(t*(-1))=1+(a+P*t)-(b+P*t)-(c+P*t)
    ring
  have hD:=ZMod.mul_inv_of_unit _ (GD_unit p v A B C)
  have hx:gammaRatio p 8 inverted (args p v a b c) (slopes p v) t * GD p v A B C = GN p v A B C:=by
    change (∏ j ∈ Finset.range 8, gammaFactor p (inverted j) (args p v a b c j+P*(t*slopes p v j)))*GD p v A B C=GN p v A B C
    simp only [Finset.prod_range_succ,Finset.prod_range_zero,one_mul,h0,h1,h2,h3,h4,h5,h6,h7]
    norm_num [inverted,gammaFactor]
    unfold GN GD
    have hA:=ZMod.mul_inv_of_unit _ (gammaR_unit p (1+A))
    have hB:=ZMod.mul_inv_of_unit _ (gammaR_unit p (1+v*A-B))
    have hC:=ZMod.mul_inv_of_unit _ (gammaR_unit p (1+v*A-C))
    have hE:=ZMod.mul_inv_of_unit _ (gammaR_unit p (1+A-B-C))
    calc
      _ = (gammaR p (1+v*A)*gammaR p (1+A-B)*gammaR p (1+A-C)*gammaR p (1+v*A-B-C))*
          ((gammaR p (1+A)*(gammaR p (1+A))⁻¹)*(gammaR p (1+v*A-B)*(gammaR p (1+v*A-B))⁻¹)*
            (gammaR p (1+v*A-C)*(gammaR p (1+v*A-C))⁻¹)*(gammaR p (1+A-B-C)*(gammaR p (1+A-B-C))⁻¹)):=by ring
      _ = _:=by rw [hA,hB,hC,hE]; ring
  change gammaRatio p 8 inverted (args p v a b c) (slopes p v) t=G p v A B C
  unfold G
  calc
    _ = (gammaRatio p 8 inverted (args p v a b c) (slopes p v) t * GD p v A B C)*(GD p v A B C)⁻¹:=by rw [mul_assoc,hD,mul_one]
    _ = _:=by rw [hx]
theorem G_interpolation (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (v a b c t u:ZMod (p^2)) (htu:3*t=2*u) :
    3*G p v (a+(p:ZMod (p^2))*t) (b+(p:ZMod (p^2))*t) (c+(p:ZMod (p^2))*t)-
    2*G p v (a+(p:ZMod (p^2))*u) (b+(p:ZMod (p^2))*u) (c+(p:ZMod (p^2))*u)=G p v a b c:=by
  have h:=gammaRatio_interpolation p h 8 hp hh inverted (args p v a b c) (slopes p v) t u htu
  rw [ratio_as_G,ratio_as_G,ratio_as_G] at h
  simpa only [mul_zero,add_zero] using h
theorem interpolate_two_values (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (v a b c t u F0 F1 F2:ZMod (p^2)) (htu:3*t=2*u)
    (H:3*F1-2*F2=F0)
    (H1:F1=12*G p v (a+(p:ZMod (p^2))*t) (b+(p:ZMod (p^2))*t) (c+(p:ZMod (p^2))*t))
    (H2:F2=12*G p v (a+(p:ZMod (p^2))*u) (b+(p:ZMod (p^2))*u) (c+(p:ZMod (p^2))*u)) :
    F0=12*G p v a b c:=by
  have hg:=G_interpolation p h hp hh v a b c t u htu
  linear_combination -H+3*H1-2*H2+12*hg
theorem split_shift_adapter (p r m s:ℕ) [Fact p.Prime] (hr:0<r)
    (hp:p=4*r+1) (hs:s=1 ∨ s=2) (hm:p=3*m+3-s)
    (w F0 F1 F2:ZMod (p^2)) (hw:12*w=1)
    (H:3*F1-2*F2=F0)
    (H1:F1=12*G p (6*w) (6*w-(p:ZMod (p^2))*(4*w)) (-(m:ZMod (p^2))) (((s:ZMod (p^2))-(p:ZMod (p^2)))*(4*w)))
    (H2:F2=12*G p (6*w) (-(2*(r:ZMod (p^2)))) (4*w-(p:ZMod (p^2))*(6*w)) (8*w-(p:ZMod (p^2))*(6*w))) :
    F0=12*G p (6*w) (6*w) (4*w) (8*w):=by
  let P:ZMod (p^2):=p
  have ht:3*(-4*w)=2*(-6*w):=by ring
  have ha:6*w-P*(4*w)=6*w+P*(-4*w):=by ring
  have hfirst:F1=12*G p (6*w) (6*w+P*(-4*w)) (4*w+P*(-4*w)) (8*w+P*(-4*w)):=by
    change F1=12*G p (6*w) (6*w-P*(4*w)) (-(m:ZMod (p^2))) (((s:ZMod (p^2))-P)*(4*w)) at H1
    rw [H1,ha]
    rcases hs with rfl|rfl
    · have hP:P=3*(m:ZMod (p^2))+2:=by
        have hc:=congrArg (fun n:ℕ => (n:ZMod (p^2))) (show p=3*m+2 by omega)
        push_cast at hc
        exact hc
      have hb:((1:ZMod (p^2))-P)*(4*w)=4*w+P*(-4*w):=by ring
      have hc : -(m:ZMod (p^2))=8*w+P*(-4*w):=by linear_combination 4*w*hP+(m:ZMod (p^2))*hw
      try norm_num only [Nat.cast_one]
      rw [hb,hc,G_swap p (6*w) (6*w+P*(-4*w)) (8*w+P*(-4*w)) (4*w+P*(-4*w))]
    · have hP:P=3*(m:ZMod (p^2))+1:=by
        have hc:=congrArg (fun n:ℕ => (n:ZMod (p^2))) (show p=3*m+1 by omega)
        push_cast at hc
        exact hc
      have hb : -(m:ZMod (p^2))=4*w+P*(-4*w):=by linear_combination 4*w*hP+(m:ZMod (p^2))*hw
      have hc:((2:ZMod (p^2))-P)*(4*w)=8*w+P*(-4*w):=by ring
      try norm_num only [Nat.cast_ofNat]
      rw [hb,hc]
  have hP:P=4*(r:ZMod (p^2))+1:=by
    have hc:=congrArg (fun n:ℕ => (n:ZMod (p^2))) hp
    push_cast at hc
    exact hc
  have hcentral : -(2*(r:ZMod (p^2)))=6*w+P*(-6*w):=by linear_combination 6*w*hP+2*(r:ZMod (p^2))*hw
  have hsecond:F2=12*G p (6*w) (6*w+P*(-6*w)) (4*w+P*(-6*w)) (8*w+P*(-6*w)):=by
    change F2=12*G p (6*w) (-(2*(r:ZMod (p^2)))) (4*w-P*(6*w)) (8*w-P*(6*w)) at H2
    rw [H2,hcentral,show 4*w-P*(6*w)=4*w+P*(-6*w) by ring,show 8*w-P*(6*w)=8*w+P*(-6*w) by ring]
  exact interpolate_two_values p (2*r) (by omega) (by omega) (6*w) (6*w) (4*w) (8*w) (-4*w) (-6*w) F0 F1 F2 ht H hfirst hsecond
end
end N57.N69.N63.N54.N3
namespace N57.N69.N55.N17
noncomputable section
open N57.N39 N57.N69.N52.N15 N57.N69.N63.N54.N3
theorem actual_F_gamma (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (w:ZMod (p^2)) (hw:12*w=1) :
    Fsquare p (2*r) 0=12*G p (6*w) (6*w) (4*w) (8*w):=by
  have hp' : 3<p:=by omega
  have hh:2*(2*r)+1=p:=by omega
  have h3:p%3≠0:=by
    intro hz
    have hd:3∣p:=Nat.dvd_of_mod_eq_zero hz
    have he:=(Nat.dvd_prime (Fact.out:p.Prime)).mp hd
    omega
  let m:=p/3
  let s:=3-p%3
  have hs:s=1 ∨ s=2:=by dsimp [s]; omega
  have hm:p=3*m+3-s:=by dsimp [m,s]; omega
  have hmh:m≤2*r:=by dsimp [m]; omega
  let d:ZMod (p^2) := -(p:ZMod (p^2))*(4*w)
  let e:ZMod (p^2) := -(p:ZMod (p^2))*(6*w)
  have hz:=N57.N21.N31.p_square_zero p
  have hd:d^2=0:=by change (-(p:ZMod (p^2))*(4*w))^2=0; linear_combination (4*w)^2*hz
  have he:e^2=0:=by change (-(p:ZMod (p^2))*(6*w))^2=0; linear_combination (6*w)^2*hz
  have hde:3*d=2*e:=by change 3*(-(p:ZMod (p^2))*(4*w))=2*(-(p:ZMod (p^2))*(6*w)); ring
  have H:=dixon_interpolation p (2*r) d e hd he hde
  have H1:=N57.N69.N52.N11.first_to_gamma p (2*r) m s hp' hh (by omega) hs hm hmh (6*w) (4*w) (by linear_combination hw) (by linear_combination hw)
  have H2:=N57.N69.N58.N52.N4.central_to_gamma p r hr hp (6*w) (2*w) (by linear_combination hw) (by linear_combination hw)
  have H1' : Fsquare p (2*r) d=12*G p (6*w) (6*w-(p:ZMod (p^2))*(4*w)) (-(m:ZMod (p^2))) (((s:ZMod (p^2))-(p:ZMod (p^2)))*(4*w)):=H1
  have H2' : Fsquare p (2*r) e=12*G p (6*w) (-(2*(r:ZMod (p^2)))) (4*w-(p:ZMod (p^2))*(6*w)) (8*w-(p:ZMod (p^2))*(6*w)):=by
    change Fsquare p (2*r) e=12*G p (6*w) (-(2*(r:ZMod (p^2)))) (2*(2*w)-(p:ZMod (p^2))*(6*w)) (4*(2*w)-(p:ZMod (p^2))*(6*w)) at H2
    rw [show 2*(2*w)=4*w by ring,show 4*(2*w)=8*w by ring] at H2
    exact H2
  exact split_shift_adapter p r m s hr hp hs hm w (Fsquare p (2*r) 0) (Fsquare p (2*r) d) (Fsquare p (2*r) e) hw H H1' H2'
end
end N57.N69.N55.N17
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N73.N49.N67
open N57.N21.N31 N57.N69.N41 N57.N69.N63.N42 N57.N69.N63.N45
noncomputable section
theorem count_small (p n:ℕ) (hp:0 < p) (hn:0 < n) (hl:n ≤ p):unitCount p n=n-1:=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz:n=0
    · subst n; simp [unitCount]
    · have hd:¬p ∣ n:=by
        intro hd; have:=Nat.le_of_dvd (show 0 < n by omega) hd; omega
      rw [unitCount,if_neg hd,ih (by omega) (by omega)]
      omega
theorem count_shift (p n:ℕ) (hp:0 < p):unitCount p (n+p)=unitCount p n+(p-1):=by
  induction n with
  | zero => simpa [unitCount] using count_small p p hp hp (le_refl p)
  | succ n ih =>
    rw [show n+1+p=n+p+1 by omega,unitCount,unitCount,ih]
    have he:=dvd_shift p n
    by_cases hd:p ∣ n
    · simp only [if_pos hd,if_pos (he.mpr hd),Nat.add_zero]
    · simp only [if_neg hd,if_neg (fun h => hd (he.mp h))]; omega
theorem count_blocks (p q s:ℕ) (hp:0 < p):unitCount p (p*q+s)=q*(p-1)+unitCount p s:=by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p*(q+1)+s=(p*q+s)+p by ring,count_shift p _ hp,ih]
    rw [Nat.add_mul]
    simp only [one_mul] <;> omega
theorem count_quarter (p r:ℕ) (hr:0 < r) (hp:p=4*r+1) :
    unitCount p (p*(3*r)+(3*r+1))=3*p*r:=by
  rw [count_blocks p (3*r) (3*r+1) (by omega),count_small p (3*r+1) (by omega) (by omega) (by omega)]
  have he:p-1=4*r:=by omega
  rw [he,show 3*r+1-1=3*r by omega,hp]
  ring
theorem triplication_quarter (p r:ℕ) [Fact p.Prime] (hr:0 < r) (hp:p=4*r+1)
    (v:ZMod (p^2)) (hv:4*v=1) :
    gammaTriplication p v=gammaTriplication p 0*third p^(3*p*r):=by
  let n:=p*(3*r)+(3*r+1)
  have hn:4*n=3*p^2+1:=by dsimp [n]; rw [hp]; ring
  have hc:=congrArg (fun x:ℕ => (x:ZMod (p^2))) hn
  push_cast at hc
  rw [p_square_zero,mul_zero,zero_add] at hc
  have hvn:(n:ZMod (p^2))=v:=by linear_combination v*hc-(n:ZMod (p^2))*hv
  rw [←hvn,gammaTriplication_nat p (2*r) n (by omega) (by omega)]
  change _ = _
  rw [show unitCount p n=3*p*r from count_quarter p r hr hp]
end
end N57.N73.N49.N67
open scoped BigOperators
namespace N57.N73.N53.N5
variable {R:Type*} [CommRing R]
theorem gamma_final_cross (U J t g1 g2 g3 g5 g6 g7 g9 g10 g11 s1 s2 s3 s5 sq:R)
    (hU:U*g6^2*g11*g7= -g3^2*g2*g10)
    (hJ:J*g9^2=g6)
    (hT:g1*g5*g9=s3*t*g3)
    (h1:g1*g11=s1) (h2:g2*g10=s2) (h5:g5*g7=s5)
    (hq:g3*g9=sq) (h6:g6^2= -1)
    (hs1:s1^2=1) (hs5:s5^2=1) (hsq:sq^2=1)
    (hu:IsUnit g9):U= -(s1*s2*s3*s5*sq)*t*J^2:=by
  have hU' : U*g11*g7=g3^2*s2:=by
    rw [h6] at hU
    linear_combination -hU+g3^2*h2
  have hA:U*s1*s5*g9=g3^3*s2*s3*t:=by
    calc
      _ = U*(g1*g11)*(g5*g7)*g9:=by rw [h1,h5]
      _ = (U*g11*g7)*(g1*g5*g9):=by ring
      _ = _:=by rw [hU',hT]; ring
  have hB:U*s1*s5*g9^4=s2*s3*t*sq:=by
    calc
      _ = (U*s1*s5*g9)*g9^3:=by ring
      _ = s2*s3*t*(g3*g9)^3:=by rw [hA]; ring
      _ = _:=by rw [hq,pow_succ sq 2,hsq,one_mul]
  have hJ' : J^2*g9^4= -1:=by
    calc
      _ = (J*g9^2)^2:=by ring
      _ = _:=by rw [hJ,h6]
  have hC:U*g9^4=s1*s2*s3*s5*sq*t:=by
    calc
      _ = (U*s1*s5*g9^4)*(s1*s5):=by
        calc
          _ = U*g9^4*(s1^2*s5^2):=by rw [hs1,hs5,one_mul,mul_one]
          _ = _:=by ring
      _ = _:=by rw [hB]; ring
  have hz:(U+(s1*s2*s3*s5*sq)*t*J^2)*g9^4=0:=by
    linear_combination hC+(s1*s2*s3*s5*sq)*t*hJ'
  obtain ⟨u,hu'⟩:=hu.pow 4
  rw [←hu'] at hz
  have hh:=congrArg (fun x:R => x*(↑u⁻¹:R)) hz
  have he:U+(s1*s2*s3*s5*sq)*t*J^2=0:=by simpa [mul_assoc] using hh
  linear_combination he
theorem sign_table_one (e:ℕ) :
    (-1:R)^(11*e+1)*(-1:R)^(10*e+1)*(-1:R)^(8*e+1)*(-1:R)^(7*e+1)*(-1:R)^(9*e+1)=(-1:R)^(e+1):=by
  simp only [←pow_add]
  have he:(11*e+1)+(10*e+1)+(8*e+1)+(7*e+1)+(9*e+1)= (e+1)+2*(22*e+2):=by omega
  rw [he,pow_add,pow_mul (-1:R) 2 (22*e+2)]
  simp
theorem sign_table_five (e:ℕ) :
    (-1:R)^(7*e+3)*(-1:R)^(2*e+1)*(-1:R)^(4*e+2)*(-1:R)^(11*e+5)*(-1:R)^(9*e+4)=(-1:R)^(e+1):=by
  simp only [←pow_add]
  have he:(7*e+3)+(2*e+1)+(4*e+2)+(11*e+5)+(9*e+4)= (e+1)+2*(16*e+7):=by omega
  rw [he,pow_add,pow_mul (-1:R) 2 (16*e+7)]
  simp
end N57.N73.N53.N5
namespace N57.N73.N54.N12
open N57.N21.N31 N57.N69.N41 N57.N69.N63.N44 N57.N69.N63.N45 N57.N69.N63.N52.N15
noncomputable section
theorem reflect_at (p h n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (x:ZMod (p^2)) (hn:0<n) (hnp:n≤p) (hx:reduceP p x=(n:ZMod p)) :
    gammaR p x*gammaR p (1-x)=(-1:ZMod (p^2))^n:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hval:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have hr:(x.val:ZMod p)=(n:ZMod p):=by rw [←map_natCast (reduceP p),hval,hx]
  have he:=congrArg ZMod.val hr
  simp only [ZMod.val_natCast] at he
  rw [gammaR_reflection p h hp hh,he,←reflSign_mod p h n hp hh,reflSign_small p n (by omega) hn hnp]
theorem unitR_twelfth (p k:ℕ) [Fact p.Prime] (hp:3<p)
    (w:ZMod (p^2)) (hw:12*w=1) (hk:k=2 ∨ k=3 ∨ k=6) :
    unitR p ((k:ZMod (p^2))*w)=(k:ZMod (p^2))*w:=by
  have h:=congrArg (reduceP p) hw
  simp only [map_mul,map_ofNat,map_one] at h
  have hwn:reduceP p w≠0:=by intro hz; rw [hz,mul_zero] at h; exact zero_ne_one h
  have hk' : (k:ZMod p)≠0:=by
    intro hz
    have hd:=(ZMod.natCast_eq_zero_iff k p).mp hz
    rcases hk with rfl|rfl|rfl
    · have:=Nat.le_of_dvd (by decide:0<2) hd; omega
    · have:=Nat.le_of_dvd (by decide:0<3) hd; omega
    · have hz6:(6:ZMod p)=0:=(ZMod.natCast_eq_zero_iff 6 p).2 hd
      have hz12:(12:ZMod p)=0:=by linear_combination 2*hz6
      rw [hz12,zero_mul] at h
      exact zero_ne_one h
  unfold unitR
  rw [map_mul,map_natCast,if_neg (mul_ne_zero hk' hwn)]
theorem step_cross (p h:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (w U:ZMod (p^2)) (hw:12*w=1) (hU:U=12*G p (6*w) (6*w) (4*w) (8*w)) :
    U*(gammaR p (6*w))^2*gammaR p (11*w)*gammaR p (7*w)=
      -(gammaR p (3*w))^2*gammaR p (2*w)*gammaR p (10*w):=by
  have hg:=ZMod.mul_inv_of_unit _ (GD_unit p (6*w) (6*w) (4*w) (8*w))
  have hc:U*GD p (6*w) (6*w) (4*w) (8*w)=12*GN p (6*w) (6*w) (4*w) (8*w):=by
    rw [hU]; unfold G
    linear_combination 12*GN p (6*w) (6*w) (4*w) (8*w)*hg
  have h1:1+6*w*(6*w)=3*w+1:=by linear_combination 3*w*hw
  have h2:1+6*w-4*w=2*w+1:=by ring
  have h3:1+6*w-8*w=10*w:=by linear_combination -hw
  have h4:1+6*w*(6*w)-4*w-8*w=3*w:=by linear_combination (3*w-1)*hw
  have h5:1+6*w=6*w+1:=by ring
  have h6:1+6*w*(6*w)-4*w=11*w:=by linear_combination (3*w-1)*hw
  have h7:1+6*w*(6*w)-8*w=7*w:=by linear_combination (3*w-1)*hw
  have h8:1+6*w-4*w-8*w=6*w:=by linear_combination -hw
  unfold GN GD at hc
  rw [h4,h7,h6,h3,h2,h1,h5] at hc
  have h8' : 2*w+1-8*w=6*w:=by linear_combination -hw
  rw [h8'] at hc
  rw [gammaR_step p h hp hh (3*w),gammaR_step p h hp hh (2*w),gammaR_step p h hp hh (6*w)] at hc
  have hu2:=unitR_twelfth p 2 hp w hw (Or.inl rfl)
  have hu3:=unitR_twelfth p 3 hp w hw (Or.inr (Or.inl rfl))
  have hu6:=unitR_twelfth p 6 hp w hw (Or.inr (Or.inr rfl))
  norm_num only [Nat.cast_ofNat] at hu2 hu3 hu6
  rw [hu2,hu3,hu6] at hc
  linear_combination -2*hc-(U*(gammaR p (6*w))^2*gammaR p (11*w)*gammaR p (7*w)+(12*w+1)*(gammaR p (3*w))^2*gammaR p (2*w)*gammaR p (10*w))*hw
theorem reflect_scaled (p h k n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (w:ZMod (p^2)) (hw:12*w=1) (hn:0<n) (hnp:n≤p)
    (he:(12*n:ℕ)%p=k%p) :
    gammaR p ((k:ZMod (p^2))*w)*gammaR p (1-(k:ZMod (p^2))*w)=(-1:ZMod (p^2))^n:=by
  have hw' := congrArg (reduceP p) hw
  simp only [map_mul,map_ofNat,map_one] at hw'
  have he' : (12:ZMod p)*(n:ZMod p)=(k:ZMod p):=by
    have h:=congrArg (fun z:ℕ => (z:ZMod p)) he
    have hcast (j:ℕ):((j%p:ℕ):ZMod p)=(j:ZMod p):=by
      have hc:=congrArg (fun n:ℕ => (n:ZMod p)) (Nat.mod_add_div j p)
      push_cast at hc
      rw [ZMod.natCast_self,zero_mul,add_zero] at hc
      exact hc
    rw [hcast,hcast] at h
    push_cast at h
    exact h
  apply reflect_at p h n hp hh _ hn hnp
  rw [map_mul,map_natCast]
  linear_combination (n:ZMod p)*hw'-(reduceP p w)*he'
end
end N57.N73.N54.N12
namespace N57.N73.N54.N0
open N57.N21.N31 N57.N69.N41 N57.N69.N63.N45 N57.N73.N49.N67 N57.N69.N63.N52.N15 N57.N73.N53.N5 N57.N73.N54.N12
noncomputable section
theorem reflection_pair (p h k l n m:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p)
    (w:ZMod (p^2)) (hw:12*w=1) (hkl:k+l=12) (hn:0<n) (hnp:n≤p)
    (he:12*n=m*p+k) :
    gammaR p ((k:ZMod (p^2))*w)*gammaR p ((l:ZMod (p^2))*w)=(-1:ZMod (p^2))^n:=by
  have ht:(12*n)%p=k%p:=by rw [he,Nat.add_mod]; simp
  have heq:1-(k:ZMod (p^2))*w=(l:ZMod (p^2))*w:=by
    have hc:=congrArg (fun j:ℕ => (j:ZMod (p^2))) hkl
    push_cast at hc
    linear_combination -hw-w*hc
  have hr:=reflect_scaled p h k n hp hh w hw hn hnp ht
  rw [heq] at hr
  exact hr
theorem triple_at_quarter (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (w s:ZMod (p^2)) (hw:12*w=1) (hs:gammaR p (4*w)*gammaR p (8*w)=s) :
    gammaR p w*gammaR p (5*w)*gammaR p (9*w)=
      s*third p^(3*p*r)*gammaR p (3*w):=by
  have hthird:third p=4*w:=by
    have ht:=third_mul p (by omega:3<p)
    linear_combination 4*w*ht-third p*hw
  have hq:=triplication_quarter p r hr hp (3*w) (by linear_combination hw)
  have hzero:gammaR p 0=1:=by simp [gammaR,gammaNat]
  have hT0:gammaTriplication p 0=s:=by
    unfold gammaTriplication gammaTriple
    simp only [zero_mul,zero_add,hthird]
    rw [show (1:ZMod (p^2))*(4*w)=4*w by ring,show (2:ZMod (p^2))*(4*w)=8*w by ring,hzero]
    have hinv:(1:ZMod (p^2))⁻¹=1:=by
      simpa only [one_mul] using ZMod.mul_inv_of_unit (1:ZMod (p^2)) isUnit_one
    simp only [one_mul,hinv,mul_one,hs]
  rw [hT0] at hq
  unfold gammaTriplication gammaTriple at hq
  rw [hthird] at hq
  have he1:3*w*(4*w)=w:=by linear_combination w*hw
  have he2:(3*w+1)*(4*w)=5*w:=by linear_combination w*hw
  have he3:(3*w+2)*(4*w)=9*w:=by linear_combination w*hw
  rw [he1,he2,he3] at hq
  have hu:=ZMod.mul_inv_of_unit _ (gammaR_unit p (3*w))
  rw [hthird]
  linear_combination gammaR p (3*w)*hq-(gammaR p w*gammaR p (5*w)*gammaR p (9*w))*hu
theorem sign_sq (p n:ℕ):((-1:ZMod (p^2))^n)^2=1:=by
  rw [←pow_mul,Nat.mul_comm n 2,pow_mul (-1:ZMod (p^2)) 2 n]
  simp
theorem final_one (p r e:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1) (he:p=12*e+1)
    (w U J:ZMod (p^2)) (hw:12*w=1)
    (hU:U=12*G p (6*w) (6*w) (4*w) (8*w))
    (hJ:J=gammaR p (6*w)*((gammaR p (9*w))⁻¹)^2) :
    U=(-1:ZMod (p^2))^e*third p^(3*p*r)*J^2:=by
  have hp' : 3<p:=by omega
  have hh:2*(2*r)+1=p:=by omega
  have h1:=reflection_pair p (2*r) 1 11 (11*e+1) 11 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h1
  have h2:=reflection_pair p (2*r) 2 10 (10*e+1) 10 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h2
  have h3:=reflection_pair p (2*r) 4 8 (8*e+1) 8 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h3
  have h5:=reflection_pair p (2*r) 5 7 (7*e+1) 7 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h5
  have hq:=reflection_pair p (2*r) 3 9 (9*e+1) 9 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at hq
  have h6:=reflection_pair p (2*r) 6 6 (6*e+1) 6 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h6
  have h6' : (gammaR p (6*w))^2=(-1:ZMod (p^2)):=by
    rw [pow_two (gammaR p (6*w)),h6]
    have hx:6*e+1=2*(3*e+0)+1:=by omega
    rw [hx]
    simp only [pow_succ (-1:ZMod (p^2)) (2*(3*e+0)),pow_mul (-1:ZMod (p^2)) 2 (3*e+0),neg_one_sq,one_pow,one_mul]
  have hj:J*(gammaR p (9*w))^2=gammaR p (6*w):=by
    have hu:=ZMod.mul_inv_of_unit _ (gammaR_unit p (9*w))
    calc
      _ = gammaR p (6*w)*(gammaR p (9*w)*(gammaR p (9*w))⁻¹)^2:=by rw [hJ]; ring
      _ = _:=by rw [hu,one_pow,mul_one]
  have hT:=triple_at_quarter p r hr hp w ((-1:ZMod (p^2))^(8*e+1)) hw h3
  have hcross:=step_cross p (2*r) hp' hh w U hw hU
  have hu:=gamma_final_cross U J (third p^(3*p*r))
    (gammaR p w) (gammaR p (2*w)) (gammaR p (3*w)) (gammaR p (5*w)) (gammaR p (6*w))
    (gammaR p (7*w)) (gammaR p (9*w)) (gammaR p (10*w)) (gammaR p (11*w))
    ((-1:ZMod (p^2))^(11*e+1)) ((-1:ZMod (p^2))^(10*e+1)) ((-1:ZMod (p^2))^(8*e+1)) ((-1:ZMod (p^2))^(7*e+1)) ((-1:ZMod (p^2))^(9*e+1))
    hcross hj hT (by simpa only [one_mul] using h1) h2 h5 hq h6'
    (sign_sq p _) (sign_sq p _) (sign_sq p _) (gammaR_unit p (9*w))
  rw [sign_table_one (R:=ZMod (p^2)) e] at hu
  rw [hu]
  simp only [pow_succ (-1:ZMod (p^2)) e]
  ring
theorem final_five (p r e:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1) (he:p=12*e+5)
    (w U J:ZMod (p^2)) (hw:12*w=1)
    (hU:U=12*G p (6*w) (6*w) (4*w) (8*w))
    (hJ:J=gammaR p (6*w)*((gammaR p (9*w))⁻¹)^2) :
    U=(-1:ZMod (p^2))^e*third p^(3*p*r)*J^2:=by
  have hp' : 3<p:=by omega
  have hh:2*(2*r)+1=p:=by omega
  have h1:=reflection_pair p (2*r) 1 11 (7*e+3) 7 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h1
  have h2:=reflection_pair p (2*r) 2 10 (2*e+1) 2 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h2
  have h3:=reflection_pair p (2*r) 4 8 (4*e+2) 4 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h3
  have h5:=reflection_pair p (2*r) 5 7 (11*e+5) 11 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h5
  have hq:=reflection_pair p (2*r) 3 9 (9*e+4) 9 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at hq
  have h6:=reflection_pair p (2*r) 6 6 (6*e+3) 6 hp' hh w hw (by decide) (by omega) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h6
  have h6' : (gammaR p (6*w))^2=(-1:ZMod (p^2)):=by
    rw [pow_two (gammaR p (6*w)),h6]
    have hx:6*e+3=2*(3*e+1)+1:=by omega
    rw [hx]
    simp only [pow_succ (-1:ZMod (p^2)) (2*(3*e+1)),pow_mul (-1:ZMod (p^2)) 2 (3*e+1),neg_one_sq,one_pow,one_mul]
  have hj:J*(gammaR p (9*w))^2=gammaR p (6*w):=by
    have hu:=ZMod.mul_inv_of_unit _ (gammaR_unit p (9*w))
    calc
      _ = gammaR p (6*w)*(gammaR p (9*w)*(gammaR p (9*w))⁻¹)^2:=by rw [hJ]; ring
      _ = _:=by rw [hu,one_pow,mul_one]
  have hT:=triple_at_quarter p r hr hp w ((-1:ZMod (p^2))^(4*e+2)) hw h3
  have hcross:=step_cross p (2*r) hp' hh w U hw hU
  have hu:=gamma_final_cross U J (third p^(3*p*r))
    (gammaR p w) (gammaR p (2*w)) (gammaR p (3*w)) (gammaR p (5*w)) (gammaR p (6*w))
    (gammaR p (7*w)) (gammaR p (9*w)) (gammaR p (10*w)) (gammaR p (11*w))
    ((-1:ZMod (p^2))^(7*e+3)) ((-1:ZMod (p^2))^(2*e+1)) ((-1:ZMod (p^2))^(4*e+2)) ((-1:ZMod (p^2))^(11*e+5)) ((-1:ZMod (p^2))^(9*e+4))
    hcross hj hT (by simpa only [one_mul] using h1) h2 h5 hq h6'
    (sign_sq p _) (sign_sq p _) (sign_sq p _) (gammaR_unit p (9*w))
  rw [sign_table_five (R:=ZMod (p^2)) e] at hu
  rw [hu]
  simp only [pow_succ (-1:ZMod (p^2)) e]
  ring
end
end N57.N73.N54.N0
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N9.N51.N19
open N57.N21.N31 N57.N37 N57.N38 N57.N69.N41 N57.N69.N63.N42 N57.N69.N63.N45 N57.N69.N63.N50.N67
noncomputable section
theorem Hstep (p n:ℕ):Hsq p (n+1)=Hsq p n+((n+1:ℕ):ZMod (p^2))⁻¹:=by
  unfold Hsq; rw [Finset.sum_range_succ]
theorem hstep (p n:ℕ):N57.N37.harmonic p (n+1)=N57.N37.harmonic p n+((n+1:ℕ):ZMod p)⁻¹:=by
  unfold N57.N37.harmonic; rw [Finset.sum_range_succ]
theorem harmonic_reflect (p h n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hn:n≤p-1) :
    N57.N37.harmonic p (p-1-n)=N57.N37.harmonic p n:=by
  induction n with
  | zero => simpa [N57.N37.harmonic,show p-1=2*h by omega] using harmonic_full_zero p h hh hp
  | succ n ih =>
    have ht:=ih (by omega)
    have he:p-1-n=(p-1-(n+1))+1:=by omega
    have hc:((p-1-n:ℕ):ZMod p)=-((n+1:ℕ):ZMod p):=by
      have he' := congrArg (fun k:ℕ => (k:ZMod p)) (show p-1-n+(n+1)=p by omega)
      push_cast at he' ⊢; rw [ZMod.natCast_self] at he'; linear_combination he'
    rw [he,hstep,←he,hc,inv_neg] at ht
    rw [hstep]
    linear_combination ht
theorem gammaBlock_step_unit (p h n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hn:0<n) (hlt:n<p) :
    gammaBlock p (n+1)-gammaBlock p n=(p:ZMod (p^2))*(n:ZMod (p^2))⁻¹:=by
  have hd:¬p∣n:=fun hd => by have:=Nat.le_of_dvd hn hd; omega
  have he:=window_prod (unitFactor p) n (2*h)
  rw [show n+2*h+1=n+p by omega,show 2*h+1=p by omega] at he
  have he' : gammaBlock p (n+1)*unitFactor p n=gammaBlock p n*unitFactor p (n+p):=by
    unfold gammaBlock block; simpa only [neg_mul] using congrArg Neg.neg he
  have hd' : ¬p∣n+p:=fun h => hd ((dvd_shift p n).mp h)
  simp only [unitFactor,if_neg hd,if_neg hd',Nat.cast_add] at he'
  have hu:=ZMod.mul_inv_of_unit (n:ZMod (p^2)) (small_square_unit p n hlt hn)
  have hz:(p:ZMod (p^2))*(gammaBlock p n-1)=0:=kernel_annihilate p _ (by rw [map_sub,gammaBlock_reduce p h n hp hh,map_one,sub_self])
  linear_combination (n:ZMod (p^2))⁻¹*he' + (n:ZMod (p^2))⁻¹*hz - (gammaBlock p (n+1)-gammaBlock p n)*hu
theorem gammaBlock_H (p h n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hn:n<p) :
    gammaBlock p (n+1)-gammaBlock p 1=(p:ZMod (p^2))*Hsq p n:=by
  induction n with
  | zero => simp [Hsq]
  | succ n ih =>
    have ha:=ih (by omega)
    have hb:=gammaBlock_step_unit p h (n+1) hp hh (by omega) hn
    rw [Hstep]
    linear_combination ha+hb
theorem gammaBlock_difference (p h m n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hm:m<p) (hn:n<p) :
    gammaBlock p (m+1)-gammaBlock p (n+1)=(p:ZMod (p^2))*(Hsq p m-Hsq p n):=by
  linear_combination gammaBlock_H p h m hp hh hm - gammaBlock_H p h n hp hh hn
theorem gammaNat_factorial (p n:ℕ) (hp:0<p) (hn:n<p) :
    gammaNat p (n+1)=(-1:ZMod (p^2))^(n+1)*(n.factorial:ZMod (p^2)):=by
  induction n with
  | zero => simp [gammaNat,unitFactor]
  | succ n ih =>
    have hd:¬p∣n+1:=fun hd => by have:=Nat.le_of_dvd (by omega:0<n+1) hd; omega
    rw [gammaNat_step,ih (by omega),unitFactor,if_neg hd,Nat.factorial_succ,Nat.cast_mul,pow_succ (-1:ZMod (p^2)) (n+1)]
    ring
theorem weighted_H (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) :
    (p:ZMod (p^2))*(2*(Hsq p (3*r-1)-Hsq p (2*r-1))+(Hsq p (3*r-1)-Hsq p (r-1)))=
    (p:ZMod (p^2))*(2*(Hsq p r-Hsq p (2*r))-4):=by
  apply sub_eq_zero.mp
  have he:reduceP p (2*(Hsq p (3*r-1)-Hsq p (2*r-1))+(Hsq p (3*r-1)-Hsq p (r-1))-(2*(Hsq p r-Hsq p (2*r))-4))=0:=by
    simp only [map_sub,map_add,map_mul,map_ofNat,reduce_Hsq p (3*r-1) (by omega),reduce_Hsq p (2*r-1) (by omega),reduce_Hsq p (r-1) (by omega),reduce_Hsq p r (by omega),reduce_Hsq p (2*r) (by omega)]
    have hc:=harmonic_reflect p (2*r) r (by omega) (by omega) (by omega)
    rw [show p-1-r=3*r by omega] at hc
    have h1:=hstep p (r-1)
    have h2:=hstep p (2*r-1)
    have h3:=hstep p (3*r-1)
    rw [show r-1+1=r by omega] at h1
    rw [show 2*r-1+1=2*r by omega] at h2
    rw [show 3*r-1+1=3*r by omega] at h3
    have hcast:(4:ZMod p)*(r:ZMod p)=-1:=by
      have ht:=congrArg (fun n:ℕ => (n:ZMod p)) hp
      push_cast at ht; rw [ZMod.natCast_self] at ht; linear_combination -ht
    have hu (k:ℕ) (hk:0<k) (hl:k<p):(k:ZMod p)≠0:=by
      intro hz; have:=Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp hz); omega
    have ha:(r:ZMod p)⁻¹ = -4:=by
      apply (mul_left_cancel₀ (hu r hr (by omega)))
      rw [mul_inv_cancel₀ (hu r hr (by omega))]; linear_combination hcast
    have hb:((2*r:ℕ):ZMod p)⁻¹ = -2:=by
      apply (mul_left_cancel₀ (hu (2*r) (by omega) (by omega)))
      rw [mul_inv_cancel₀ (hu (2*r) (by omega) (by omega))]; push_cast; linear_combination hcast
    have hd:(3:ZMod p)*((3*r:ℕ):ZMod p)⁻¹ = -4:=by
      apply (mul_left_cancel₀ (hu (3*r) (by omega) (by omega)))
      calc
        _ = (3:ZMod p)*(((3*r:ℕ):ZMod p)*((3*r:ℕ):ZMod p)⁻¹):=by ring
        _ = _:=by rw [mul_inv_cancel₀ (hu (3*r) (by omega) (by omega)),mul_one]; push_cast; linear_combination 3*hcast
    rw [ha] at h1; rw [hb] at h2
    linear_combination -3*h3+2*h2+h1+3*hc-hd
  have hz:=kernel_annihilate p _ he
  linear_combination hz
end
end N57.N9.N51.N19
open scoped BigOperators
namespace N57.N9.N47.N68
noncomputable section
open scoped BigOperators
variable {K R:Type*} [Field K] [Fintype K] [CommRing R]
theorem sum_perm (f:K → R) (e:K → K) (he:Function.Bijective e) :
    (∑ x:K, f (e x)) = ∑ x:K, f x:=by
  classical
  let E:=Equiv.ofBijective e he
  change (∑ x:K, f (E x)) = _
  first | exact E.sum_comp f | exact?
theorem sum_translate (f:K → R) (a:K):(∑ x:K, f (x-a)) = ∑ x:K, f x:=by
  apply sum_perm
  constructor
  · intro x y h; linear_combination h
  · intro y; exact ⟨y+a,by ring⟩
theorem sum_scale (f:K → R) (a:K) (ha:a ≠ 0) :
    (∑ x:K, f (a*x)) = ∑ x:K, f x:=by
  apply sum_perm
  constructor
  · intro x y h; exact mul_left_cancel₀ ha h
  · intro y; refine ⟨a⁻¹*y,?_⟩; rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]
def gauss (chi zeta:K → R):R := ∑ x:K, chi x*zeta x
def jacobi (chi:K → R):R := ∑ x:K, chi x*chi (1-x)
theorem jacobi_convolution (chi:K → R) (hm:∀ x y, chi (x*y)=chi x*chi y)
    (hz:chi 0=0) (hs:(∑ x:K, chi x^2)=0) (s:K) :
    (∑ x:K, chi x*chi (s-x)) = chi s^2*jacobi chi:=by
  classical
  by_cases h:s=0
  · subst s
    have he:∀ x:K, chi x*chi (0-x)=chi (-1)*chi x^2:=by
      intro x
      rw [show (0:K)-x=(-1)*x by ring,hm]
      ring
    simp_rw [he]
    rw [←Finset.mul_sum,hs,hz]
    ring
  · rw [←sum_scale (fun x => chi x*chi (s-x)) s h]
    unfold jacobi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    change chi (s*x)*chi (s-s*x)=chi s^2*(chi x*chi (1-x))
    rw [show s-s*x=s*(1-x) by ring,hm,hm]
    ring
theorem gauss_square (chi zeta:K → R)
    (hm:∀ x y, chi (x*y)=chi x*chi y) (hz:chi 0=0)
    (hs:(∑ x:K, chi x^2)=0) (ha:∀ x y, zeta (x+y)=zeta x*zeta y) :
    gauss chi zeta ^ 2 = jacobi chi * gauss (fun x => chi x^2) zeta:=by
  classical
  unfold gauss
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ x:K, ∑ y:K, chi x*chi y*zeta (x+y):=by
      apply Finset.sum_congr rfl; intro x hx
      apply Finset.sum_congr rfl; intro y hy
      rw [ha]; ring
    _ = ∑ x:K, ∑ s:K, chi x*chi (s-x)*zeta s:=by
      apply Finset.sum_congr rfl; intro x hx
      rw [←sum_translate (fun y => chi x*chi y*zeta (x+y)) x]
      apply Finset.sum_congr rfl; intro s hs
      simp only [show x+(s-x)=s by ring]
    _ = ∑ s:K, ∑ x:K, chi x*chi (s-x)*zeta s:=Finset.sum_comm
    _ = _:=by
      apply Finset.sum_congr rfl; intro s hs'
      rw [←Finset.sum_mul,jacobi_convolution chi hm hz hs]
      ring
theorem character_sum_zero (chi:K → R) (hm:∀ x y, chi (x*y)=chi x*chi y)
    (a:K) (ha:a ≠ 0) (hu:IsUnit (chi a-1)):(∑ x:K, chi x)=0:=by
  have h:=sum_scale chi a ha
  simp_rw [hm] at h
  rw [←Finset.mul_sum] at h
  have hz:(chi a-1)*(∑ x:K, chi x)=0:=by linear_combination h
  rcases hu with ⟨u,hu⟩
  rw [←hu] at hz
  have hh:=congrArg (fun x:R => (↑u⁻¹:R)*x) hz
  simpa [←mul_assoc] using hh
theorem cube_sum {I:Type*} (s:Finset I) (f:I → R) (h3:(3:R)=0) :
    (∑ x ∈ s, f x)^3=∑ x ∈ s, f x^3:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,←ih]
    linear_combination (f a^2*(∑ x ∈ s, f x)+f a*(∑ x ∈ s, f x)^2)*h3
theorem gauss_frobenius (chi chib zeta:K → R) (a:K) (ha:a ≠ 0)
    (h3:(3:R)=0) (hc:∀ x, chi x^3=chib x)
    (hz:∀ x, zeta x^3=zeta (a*x))
    (hm:∀ x y, chib (x*y)=chib x*chib y)
    (eta:R) (he:chib a⁻¹=eta):gauss chi zeta ^ 3=eta*gauss chib zeta:=by
  unfold gauss
  rw [cube_sum _ _ h3]
  simp_rw [mul_pow,hc,hz]
  rw [←sum_scale (fun x => chib x*zeta (a*x)) a⁻¹ (inv_ne_zero ha),Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x hx
  change chib (a⁻¹*x)*zeta (a*(a⁻¹*x))=eta*(chib x*zeta x)
  rw [hm,he,←mul_assoc a a⁻¹ x,mul_inv_cancel₀ ha,one_mul]
  ring
theorem gauss_product (chi chib zeta:K → R)
    (hm:∀ x y, chi (x*y)=chi x*chi y)
    (hz:chib 0=0) (hc:∀ y ≠ 0, chi y*chib y=1)
    (hs:(∑ x:K, chi x)=0)
    (ha:∀ x y, zeta (x+y)=zeta x*zeta y) (h0:zeta 0=1)
    (hζ:(∑ x:K, zeta x)=0) :
    gauss chi zeta*gauss chib zeta=chi (-1)*(Fintype.card K:R):=by
  classical
  unfold gauss
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ x:K, ∑ y:K, chi x*chib y*zeta (x+y):=by
      apply Finset.sum_congr rfl; intro x hx
      apply Finset.sum_congr rfl; intro y hy
      rw [ha]; ring
    _ = ∑ y:K, ∑ x:K, chi x*chib y*zeta (x+y):=Finset.sum_comm
    _ = ∑ y:K, ∑ t:K, chi t*zeta ((t+1)*y):=by
      apply Finset.sum_congr rfl; intro y hy
      by_cases hy0:y=0
      · subst y
        simp [hz,h0,hs]
      · rw [←sum_scale (fun x => chi x*chib y*zeta (x+y)) y hy0]
        apply Finset.sum_congr rfl; intro t ht
        change chi (y*t)*chib y*zeta (y*t+y)=chi t*zeta ((t+1)*y)
        rw [hm,show y*t+y=(t+1)*y by ring]
        calc
          _ = (chi y*chib y)*chi t*zeta ((t+1)*y):=by ring
          _ = _:=by rw [hc y hy0,one_mul]
    _ = ∑ t:K, ∑ y:K, chi t*zeta ((t+1)*y):=Finset.sum_comm
    _ = ∑ t:K, if t = -1 then chi t*(Fintype.card K:R) else 0:=by
      apply Finset.sum_congr rfl; intro t ht
      rw [←Finset.mul_sum]
      by_cases he:t = -1
      · subst t
        simp [h0]
      · have hn:t+1 ≠ 0:=by intro h; apply he; linear_combination h
        rw [sum_scale zeta (t+1) hn,hζ,mul_zero,if_neg he]
    _ = _:=by simp
theorem character_sum_zero_domain [IsDomain R] (chi:K → R)
    (hm:∀ x y, chi (x*y)=chi x*chi y) (a:K) (ha:a ≠ 0)
    (hn:chi a ≠ 1):(∑ x:K, chi x)=0:=by
  have h:=sum_scale chi a ha
  simp_rw [hm] at h
  rw [←Finset.mul_sum] at h
  have hz:(chi a-1)*(∑ x:K, chi x)=0:=by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
end
end N57.N9.N47.N68
namespace N57.N9.N48.N72
open N57.N21.N31 N57.N37
noncomputable section
theorem nilpotent_pow {R:Type*} [CommRing R] (a b:R) (hb:b^2=0) (n:ℕ) :
    (a+b)^n=a^n+(n:R)*a^(n-1)*b:=by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ,ih]
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      linear_combination (a^n*((n:R)+1))*hb
theorem same_reduce_pow (p:ℕ) [Fact p.Prime] (x y:ZMod (p^2)) (h:reduceP p x=reduceP p y):x^p=y^p:=by
  have hz:reduceP p (x-y)=0:=by simp [map_sub,h]
  have hsq:(x-y)^2=0:=by simpa only [pow_two] using kernel_mul_zero p (x-y) (x-y) hz hz
  have hp:=kernel_annihilate p (x-y) hz
  calc
    _ = (y+(x-y))^p:=by congr 1 <;> ring
    _ = y^p+(p:ZMod (p^2))*y^(p-1)*(x-y):=nilpotent_pow y (x-y) hsq p
    _ = _:=by rw [mul_comm (p:ZMod (p^2)) (y^(p-1)),mul_assoc,hp,mul_zero,add_zero]
def omegaLift (p:ℕ) (x:ZMod p):ZMod (p^2):=(x.val:ZMod (p^2))^p
theorem omega_reduce (p:ℕ) [Fact p.Prime] (x:ZMod p):reduceP p (omegaLift p x)=x:=by
  letI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
  unfold omegaLift
  rw [map_pow,map_natCast,ZMod.natCast_zmod_val,ZMod.pow_card]
theorem omega_any (p:ℕ) [Fact p.Prime] (z:ZMod (p^2)):omegaLift p (reduceP p z)=z^p:=by
  letI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
  unfold omegaLift
  apply same_reduce_pow p
  rw [map_natCast,ZMod.natCast_zmod_val]
theorem omega_mul (p:ℕ) [Fact p.Prime] (x y:ZMod p):omegaLift p (x*y)=omegaLift p x*omegaLift p y:=by
  letI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
  unfold omegaLift
  rw [←mul_pow]
  apply same_reduce_pow p
  simp only [map_mul,map_natCast,ZMod.natCast_zmod_val]
theorem omega_one (p:ℕ) [Fact p.Prime]:omegaLift p 1=1:=by
  have h:=omega_any p 1
  simpa using h
theorem omega_zero (p:ℕ) [Fact p.Prime]:omegaLift p 0=0:=by
  have hp:p≠0:=(Fact.out:p.Prime).ne_zero
  have h:=omega_any p 0
  simpa [zero_pow hp] using h
theorem omega_pow (p:ℕ) [Fact p.Prime] (x:ZMod p) (n:ℕ):omegaLift p (x^n)=omegaLift p x^n:=by
  induction n with
  | zero => simp [omega_one]
  | succ n ih => simp only [pow_succ,omega_mul,ih]
theorem omega_order (p:ℕ) [Fact p.Prime] (x:ZMod p) (hx:x≠0):omegaLift p x^(p-1)=1:=by
  have he:x^(p-1)=1:=by exact ZMod.pow_card_sub_one_eq_one hx
  rw [←omega_pow,he,omega_one]
theorem square_unit_of_reduce (p:ℕ) [Fact p.Prime] (z:ZMod (p^2)) (hz:reduceP p z ≠ 0):IsUnit z:=by
  have hp:p.Prime:=Fact.out
  letI:NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
  have hv:(z.val:ZMod (p^2))=z:=ZMod.natCast_zmod_val z
  have hn:¬p∣z.val:=by
    intro hd
    apply hz
    rw [←hv,map_natCast]
    exact (ZMod.natCast_eq_zero_iff z.val p).mpr hd
  rw [←hv]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide:0<2)).mpr hn
theorem omega_sum (p n:ℕ) [Fact p.Prime] (hn:0 < n) :
    (∑ x:ZMod p, omegaLift p x^n)=if (p-1)∣n then ((p-1:ℕ):ZMod (p^2)) else 0:=by
  classical
  by_cases hd:(p-1)∣n
  · rw [if_pos hd]
    have hs (x:ZMod p):omegaLift p x^n=if x=0 then 0 else 1:=by
      by_cases hx:x=0
      · simp [hx,omega_zero,zero_pow (Nat.ne_of_gt hn)]
      · obtain ⟨k,hk⟩:=hd
        rw [if_neg hx,hk,pow_mul,omega_order p x hx,one_pow]
    simp_rw [hs]
    have hc:Fintype.card (ZMod p)=p:=ZMod.card p
    let f:ZMod p → ZMod (p^2):=fun x => if x=0 then 0 else 1
    have he:(∑ x:ZMod p, f x)=(∑ x ∈ (Finset.univ.erase 0:Finset (ZMod p)), f x):=by
      have h:=Finset.sum_erase_add (s:=Finset.univ) (f:=f) (Finset.mem_univ (0:ZMod p))
      have hf0:f 0=0:=by simp [f]
      rw [hf0,add_zero] at h
      exact h.symm
    change (∑ x:ZMod p, f x)=_
    rw [he]
    have hf:(∑ x ∈ (Finset.univ.erase 0:Finset (ZMod p)), f x)=∑ _x ∈ (Finset.univ.erase 0:Finset (ZMod p)), (1:ZMod (p^2)):=by
      apply Finset.sum_congr rfl; intro x hx
      simp [f,(Finset.mem_erase.mp hx).1]
    rw [hf]
    simp [Finset.card_erase_of_mem (Finset.mem_univ (0:ZMod p)),hc]
  · rw [if_neg hd]
    have he:¬∀ a:(ZMod p)ˣ, a^n=1:=by
      intro h; apply hd
      simpa [ZMod.card p] using (FiniteField.forall_pow_eq_one_iff (ZMod p) n).mp h
    push_neg at he
    obtain ⟨a,ha⟩:=he
    have ha' : (a:ZMod p)^n≠1:=by
      intro h; apply ha; apply Units.ext; simpa using h
    have ha0:(a:ZMod p)≠0:=Units.ne_zero a
    have hu:IsUnit (omegaLift p (a:ZMod p)^n-1):=by
      apply square_unit_of_reduce p
      simpa only [map_sub,map_pow,map_one,omega_reduce,sub_ne_zero] using ha'
    have h:=N57.N9.N47.N68.sum_scale (fun x:ZMod p => omegaLift p x^n) (a:ZMod p) ha0
    simp_rw [omega_mul,mul_pow] at h
    rw [←Finset.mul_sum] at h
    have hz:(omegaLift p (a:ZMod p)^n-1)*(∑ x:ZMod p, omegaLift p x^n)=0:=by linear_combination h
    rcases hu with ⟨u,hu⟩
    rw [←hu] at hz
    have hh:=congrArg (fun x:ZMod (p^2) => (↑u⁻¹:ZMod (p^2))*x) hz
    simpa [←mul_assoc] using hh
end
end N57.N9.N48.N72
namespace N57.N9.N47.N61
noncomputable section
variable {R:Type*} [CommRing R]
theorem fourth_lift_unique (a b:R) (ha:a^4=1) (hb:b^4=1)
    (hd:(a-b)^2=0) (hu:IsUnit (4*b^3)):a=b:=by
  have h:(4*b^3)*(a-b)=0:=by
    linear_combination ha-hb-((a-b)^2+4*b*(a-b)+6*b^2)*hd
  rcases hu with ⟨u,hu⟩
  rw [←hu] at h
  have hh:=congrArg (fun x:R => (↑u⁻¹:R)*x) h
  apply sub_eq_zero.mp
  simpa [←mul_assoc] using hh
def quarticP (r:ℕ) (v x:R):R:=x^(3*r)*(1-3*v*(x^(4*r)-1))
theorem quarticP_fourth (r:ℕ) (v x:R) (hv:4*v=1)
    (hn:(x^(4*r)-1)^2=0):quarticP r v x ^ 4=1:=by
  let t:=x^(4*r)-1
  have ht:t^2=0:=hn
  have hx:x^(4*r)=1+t:=by dsimp [t]; ring
  have hpow:(x^(3*r))^4=(x^(4*r))^3:=by rw [←pow_mul,←pow_mul]; congr 1 <;> omega
  unfold quarticP
  rw [mul_pow,hpow,show x^(4*r)-1=t by rfl,hx]
  have h1:(1+t)^3=1+3*t:=by linear_combination (t+3)*ht
  have h2:(1-3*v*t)^4=1-12*v*t:=by
    linear_combination (81*v^4*t^2-108*v^3*t+54*v^2)*ht
  rw [h1,h2]
  linear_combination -36*v*ht-3*t*hv
theorem quarticP_nil (r:ℕ) (v x:R) (hr:0 < r) (hx:x^2=0):quarticP r v x=0:=by
  have h:3*r=2+(3*r-2):=by omega
  unfold quarticP
  rw [h,pow_add,hx,zero_mul,zero_mul]
theorem gaussian_root_lift (p A B invA invB inv2:R)
    (hp:A^2+B^2=p) (hp2:p^2=0) (ha:A*invA=1)
    (hb:B*invB=1) (h2:2*inv2=1) :
    let i := -A*invB+p*inv2*invA*invB
    i^2 = -1 ∧ A+B*i=p*inv2*invA:=by
  dsimp
  constructor
  · calc
      _ = A^2*invB^2 - p*(2*inv2)*(A*invA)*invB^2 + p^2*inv2^2*invA^2*invB^2:=by ring
      _ = -1:=by rw [h2,ha,hp2]; linear_combination invB^2*hp - (B*invB+1)*hb
  · linear_combination (-A+p*inv2*invA)*hb
theorem gauss_sign_identity (g gb q J p eps eta:R)
    (hs:g^2=J*q) (hq:q^2=p) (hp:g*gb=eps*p)
    (hf:g^3=eta*gb) (hu:IsUnit p):J^2=eps*eta:=by
  have h:p*(J^2-eps*eta)=0:=by
    calc
      _ = (J*q)^2-eta*(g*gb):=by rw [mul_pow,hq,hp]; ring
      _ = g^4-g*(eta*gb):=by rw [←hs]; ring
      _ = 0:=by rw [←hf]; ring
  rcases hu with ⟨u,hu⟩
  rw [←hu] at h
  have hh:=congrArg (fun x:R => (↑u⁻¹:R)*x) h
  have hz:J^2-eps*eta=0:=by simpa [←mul_assoc] using hh
  exact sub_eq_zero.mp hz
theorem gauss_norm_product (g gb q J Jb p eps:R)
    (hs:g^2=J*q) (hsb:gb^2=Jb*q) (hq:q^2=p)
    (hp:g*gb=eps*p) (he:eps^2=1):p*(J*Jb)=p^2:=by
  calc
    _ = (J*q)*(Jb*q):=by rw [←hq]; ring
    _ = (g*gb)^2:=by rw [←hs,←hsb]; ring
    _ = _:=by rw [hp,mul_pow,he,one_mul]
end
end N57.N9.N47.N61
namespace N57.N9.N48.N1
noncomputable section
open scoped BigOperators
variable {K R:Type*} [Fintype K] [CommRing R]
theorem expanded_sum (w:K → R) (a n:ℕ) :
    (∑ x:K, w x^a*(1-w x)^n)=∑ j ∈ Finset.range (n+1), (-1:R)^j*(n.choose j:R)*(∑ x:K,w x^(a+j)):=by
  classical
  calc
    _ = ∑ x:K, ∑ j ∈ Finset.range (n+1), (-1:R)^j*(n.choose j:R)*w x^(a+j):=by
      apply Finset.sum_congr rfl; intro x hx
      rw [show 1-w x= -w x+1 by ring,add_pow,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      rw [one_pow,neg_pow,pow_add]
      ring
    _ = _:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mul_sum]
theorem exponents_small (r j:ℕ) (hr:0 < r) (hj:j ≤ 3*r):4*r ∣ 3*r+j ↔ j=r:=by
  constructor
  · rintro ⟨a,ha⟩
    have h0:0 < a:=by
      by_contra! hz
      have hzero:a=0:=by omega
      simp [hzero] at ha <;> omega
    have h1:a < 2:=by by_contra! hz; have:=Nat.mul_le_mul_left (4*r) hz; omega
    have:a=1:=by omega
    simp [this] at ha
    omega
  · intro h; subst j; exact ⟨1,by ring⟩
theorem exponents_large (r j:ℕ) (hr:0 < r) (hj:j ≤ 7*r):4*r ∣ 3*r+j ↔ j=r ∨ j=5*r:=by
  constructor
  · rintro ⟨a,ha⟩
    have h0:0 < a:=by
      by_contra! hz
      have hzero:a=0:=by omega
      simp [hzero] at ha <;> omega
    have h1:a < 3:=by by_contra! hz; have:=Nat.mul_le_mul_left (4*r) hz; omega
    interval_cases a <;> simp_all <;> omega
  · rintro (h|h) <;> subst j
    · exact ⟨1,by ring⟩
    · exact ⟨2,by ring⟩
theorem jacobi_binomial (w:K → R) (r:ℕ) (hr:0 < r) (C v:R)
    (hpow:∀ n:ℕ, 0 < n → (∑ x:K,w x^n)=if 4*r ∣ n then C else 0) :
    (∑ x:K, w x^(3*r)*((1-w x)^(3*r)*(1-3*v*((1-w x)^(4*r)-1)))) =
      C*(-1:R)^r*((1+3*v)*((3*r).choose r:R)-3*v*(((7*r).choose r:R)+((7*r).choose (2*r):R))):=by
  classical
  have hsmall:(∑ x:K,w x^(3*r)*(1-w x)^(3*r))=C*(-1:R)^r*((3*r).choose r:R):=by
    rw [expanded_sum]
    have hpw (j:ℕ):=hpow (3*r+j) (by omega)
    simp_rw [hpw]
    calc
      _ = (-1:R)^r*((3*r).choose r:R)*(if 4*r ∣ 3*r+r then C else 0):=by
        apply Finset.sum_eq_single r
        · intro j hj hne
          have hj' : j ≤ 3*r:=by have:=Finset.mem_range.mp hj; omega
          simp [exponents_small r j hr hj',hne]
        · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
      _ = _:=by rw [if_pos ((exponents_small r r hr (by omega)).mpr rfl)]; ring
  have hlarge:(∑ x:K,w x^(3*r)*(1-w x)^(7*r))=C*(-1:R)^r*(((7*r).choose r:R)+((7*r).choose (2*r):R)):=by
    rw [expanded_sum]
    have hpw (j:ℕ):=hpow (3*r+j) (by omega)
    simp_rw [hpw]
    let f:ℕ → R:=fun j => (-1:R)^j*((7*r).choose j:R)*(if 4*r ∣ 3*r+j then C else 0)
    change (∑ j ∈ Finset.range (7*r+1), f j)=_
    have hs:({r,5*r}:Finset ℕ) ⊆ Finset.range (7*r+1):=by intro j hj; simp at hj; rcases hj with hj|hj <;> subst j <;> simp <;> omega
    calc
      _ = ∑ j ∈ ({r,5*r}:Finset ℕ),f j:=by
        symm; apply Finset.sum_subset hs
        intro j hj hn
        have hj' : j ≤ 7*r:=by have:=Finset.mem_range.mp hj; omega
        have hn' : ¬(j=r ∨ j=5*r):=by simpa using hn
        simp [f,exponents_large r j hr hj',hn']
      _ = _:=by
        have hne:r ≠ 5*r:=by omega
        rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton]
        dsimp [f]
        rw [if_pos ((exponents_large r r hr (by omega)).mpr (Or.inl rfl)),if_pos ((exponents_large r (5*r) hr (by omega)).mpr (Or.inr rfl))]
        have hp:(-1:R)^(5*r)=(-1:R)^r:=by
          rw [show 5*r=r+2*(2*r) by omega,pow_add,pow_mul]; simp
        have hsym:(7*r).choose (5*r)=(7*r).choose (2*r):=by
          have ht:=Nat.choose_symm (show 5*r ≤ 7*r by omega)
          simpa only [show 7*r-5*r=2*r by omega] using ht.symm
        rw [hp,hsym]; ring
  calc
    _ = (1+3*v)*(∑ x:K,w x^(3*r)*(1-w x)^(3*r))-3*v*(∑ x:K,w x^(3*r)*(1-w x)^(7*r)):=by
      simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x hx
      rw [show 7*r=3*r+4*r by omega,pow_add]; ring
    _ = _:=by rw [hsmall,hlarge]; ring
end
end N57.N9.N48.N1
namespace N57.N9.N49.N61
open N57.N21.N31 N57.N37 N57.N9.N48.N72 N57.N9.N47.N61
noncomputable section
theorem kernel_square (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)) (hx:reduceP p x=0):x^2=0:=by
  simpa only [pow_two] using kernel_mul_zero p x x hx hx
theorem quartic_lift_comparison (p r:ℕ) [Fact p.Prime] (hr:0 < r) (hp:p=4*r+1)
    (v z:ZMod (p^2)) (hv:4*v=1) :
    quarticP r v z = omegaLift p (reduceP p z)^(3*r):=by
  by_cases hz:reduceP p z=0
  · rw [quarticP_nil r v z hr (kernel_square p z hz),hz,omega_zero,zero_pow (by omega:3*r ≠ 0)]
  · have hf:(reduceP p z)^(4*r)=1:=by
      simpa only [show p-1=4*r by omega] using ZMod.pow_card_sub_one_eq_one hz
    have hd:reduceP p (z^(4*r)-1)=0:=by simp only [map_sub,map_pow,map_one,hf,sub_self]
    have ha:=quarticP_fourth r v z hv (kernel_square p _ hd)
    let b:=omegaLift p (reduceP p z)^(3*r)
    have hb:b^4=1:=by
      change (omegaLift p (reduceP p z)^(3*r))^4=1
      calc
        _ = (omegaLift p (reduceP p z)^(p-1))^3:=by simp only [←pow_mul]; congr 1; omega
        _ = 1:=by rw [omega_order p _ hz,one_pow]
    have hred:reduceP p b=(reduceP p z)^(3*r):=by simp only [b,map_pow,omega_reduce]
    have hred' : reduceP p (quarticP r v z)=(reduceP p z)^(3*r):=by
      simp only [quarticP,map_mul,map_sub,map_pow,map_one,hf,sub_self,mul_zero,sub_zero,mul_one]
    have hnil:(quarticP r v z-b)^2=0:=by
      apply kernel_square p
      rw [map_sub,hred',hred,sub_self]
    have hu:IsUnit b:=square_unit_of_reduce p b (by rw [hred]; exact pow_ne_zero _ hz)
    have h4:IsUnit (4:ZMod (p^2)):=by simpa using small_square_unit p 4 (by omega) (by decide)
    exact fourth_lift_unique _ _ ha hb hnil (h4.mul (hu.pow 3))
theorem lifted_jacobi (p r:ℕ) [Fact p.Prime] (hr:0 < r) (hp:p=4*r+1)
    (v:ZMod (p^2)) (hv:4*v=1) :
    (∑ x:ZMod p, omegaLift p x^(3*r)*omegaLift p (1-x)^(3*r)) =
    ((p-1:ℕ):ZMod (p^2))*(-1:ZMod (p^2))^r*
      ((1+3*v)*((3*r).choose r:ZMod (p^2))-3*v*(((7*r).choose r:ZMod (p^2))+((7*r).choose (2*r):ZMod (p^2)))):=by
  classical
  calc
    _ = ∑ x:ZMod p, omegaLift p x^(3*r)*quarticP r v (1-omegaLift p x):=by
      apply Finset.sum_congr rfl
      intro x hx
      rw [quartic_lift_comparison p r hr hp v _ hv,map_sub,map_one,omega_reduce]
    _ = _:=by
      unfold quarticP
      apply N57.N9.N48.N1.jacobi_binomial _ r hr _ v
      intro n hn
      simpa only [show p-1=4*r by omega] using omega_sum p n hn
end
end N57.N9.N49.N61
open scoped BigOperators
namespace N57.N9.N50.N64
variable {R:Type*} [CommRing R]
theorem weighted_harmonic (P A B C A' B' C' : R)
    (hC:P*C=P*A)
    (ha:P*A'=P*(A+4)) (hb:P*B'=P*(B+2))
    (hc:3*P*C'=P*(3*C+4)) :
    P*(2*(C'-B')+(C'-A'))=P*(2*(A-B)-4):=by
  linear_combination hc - 2*hb-ha+3*hC
theorem jacobi_cleanup (P v w s B C D E A H K A' H' K' : R)
    (hp:P^2=0) (hv:4*v=1) (hw:3*w=1) (hs:s^2=1)
    (hC:C=s*B*(1+P*(A-H)))
    (hD:D=2*w*C*(1+P*(K'-H')))
    (hE:E=w*C*(1+P*(K'-A')))
    (hH:P*(2*(K'-H')+(K'-A'))=P*(2*(A-H)-4)) :
    (P-1)*s*((1+3*v)*C-3*v*(D+E))= -B*(1+2*v*P*(A-H)):=by
  have hde:3*(D+E)=C*(3+P*(2*(K'-H')+(K'-A'))):=by
    rw [hD,hE]
    linear_combination C*(3+P*(2*(K'-H')+(K'-A')))*hw
  have hde' : 3*(D+E)=C*(3+P*(2*(A-H)-4)):=by
    rw [hde,hH]
  calc
    _ = (P-1)*s*((1+3*v)*C-v*(3*(D+E))):=by ring
    _ = (P-1)*s*C*(1-v*(P*(2*(A-H)-4))):=by rw [hde']; ring
    _ = _:=by
      rw [hC]
      have h4:4*v*P=P:=by rw [hv,one_mul]
      calc
        _ = (P-1)*(s^2)*B*(1+P*(A-H))*(1-2*v*P*(A-H)+4*v*P):=by ring
        _ = (P-1)*B*(1+P*(A-H))*(1-2*v*P*(A-H)+P):=by rw [hs,h4]; ring
        _ = -B*(1+P*(A-H)-2*v*P*(A-H)):=by
          linear_combination B*(-2*P*(A-H)^2*v+P*(A-H)+2*(A-H)^2*v-2*(A-H)*v+1)*hp
        _ = _:=by linear_combination B*P*(A-H)*hv
end N57.N9.N50.N64
namespace N57.N9.N50.N18
open N57.N21.N31 N57.N38
noncomputable section
theorem choose_chainQ (m l u:ℕ) (hl:l ≤ m) (hu:u ≤ l) :
    (m.choose l:ℚ)*(l.choose u:ℚ) = (m.choose u:ℚ)*((m-u).choose (l-u):ℚ):=by
  have hfact (n k:ℕ) (hk:k ≤ n):(n.choose k:ℚ)=
      (n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)):=by
    have h:(n.choose k:ℚ)*(k.factorial:ℚ)*((n-k).factorial:ℚ)=(n.factorial:ℚ):=by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
    apply (eq_div_iff (mul_ne_zero (hf k) (hf (n-k)))).2
    linear_combination h
  rw [hfact m l hl,hfact l u hu,hfact m u (by omega),hfact (m-u) (l-u) (by omega),
    show m-u-(l-u)=m-l by omega]
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hf] <;> ring
theorem choose_chain_ring {R:Type*} [CommRing R] (m l u:ℕ) (hl:l ≤ m) (hu:u ≤ l) :
    (m.choose l:R)*(l.choose u:R)=(m.choose u:R)*((m-u).choose (l-u):R):=by
  have h:m.choose l*l.choose u=m.choose u*(m-u).choose (l-u):=by exact_mod_cast choose_chainQ m l u hl hu
  have he:=congrArg (fun n:ℕ => (n:R)) h
  push_cast at he
  exact he
theorem shifted_choose (p a b:ℕ) [Fact p.Prime] (hb:0 < b) (hba:b ≤ a) (ha:a < p) :
    ((p+a-1).choose (a-b):ZMod (p^2)) =
    ((a-1).choose (a-b):ZMod (p^2))*(1+(p:ZMod (p^2))*(Hsq p (a-1)-Hsq p (b-1))):=by
  have h:=choose_chain_ring (R:=ZMod (p^2)) (p+a-1) (a-1) (a-b) (by omega) (by omega)
  rw [show p+a-1-(a-b)=p+(b-1) by omega,show a-1-(a-b)=b-1 by omega,
      show p+a-1=p+(a-1) by omega,rising_choose_linear p (a-1) (by omega),rising_choose_linear p (b-1) (by omega)] at h
  have hz:=p_square_zero p
  rw [show p+a-1=p+(a-1) by omega]
  let X:ZMod (p^2):=((p+(a-1)).choose (a-b):ZMod (p^2))
  let Y:ZMod (p^2):=((a-1).choose (a-b):ZMod (p^2))
  let A:=Hsq p (a-1)
  let B:=Hsq p (b-1)
  change (1+(p:ZMod (p^2))*A)*Y=X*(1+(p:ZMod (p^2))*B) at h
  change X=Y*(1+(p:ZMod (p^2))*(A-B))
  linear_combination -(1-(p:ZMod (p^2))*B)*h+(X*B^2-Y*A*B)*hz
theorem previous_scaled (p r u v:ℕ) [Fact p.Prime] (hr:0 < r) (hp:p=4*r+1)
    (huv:u+v=3) (hv:0 < v) :
    (3:ZMod (p^2))*((3*r-1).choose (u*r):ZMod (p^2))=(v:ZMod (p^2))*((3*r).choose (u*r):ZMod (p^2)):=by
  have h:=Nat.choose_mul_succ_eq (3*r-1) (u*r)
  have hm:u*r+v*r=3*r:=by rw [←Nat.add_mul,huv]
  rw [show 3*r-1+1=3*r by omega,show 3*r-u*r=v*r by omega] at h
  have hc:=congrArg (fun n:ℕ => (n:ZMod (p^2))) h
  push_cast at hc
  have hu:=ZMod.mul_inv_of_unit (r:ZMod (p^2)) (small_square_unit p r (by omega) hr)
  have he:(3:ZMod (p^2))*((3*r-1).choose (u*r):ZMod (p^2))*(r:ZMod (p^2)) =
      (v:ZMod (p^2))*((3*r).choose (u*r):ZMod (p^2))*(r:ZMod (p^2)):=by
    push_cast at hc ⊢
    linear_combination hc
  calc
    _ = (3:ZMod (p^2))*((3*r-1).choose (u*r):ZMod (p^2))*(r:ZMod (p^2))*(r:ZMod (p^2))⁻¹:=by rw [mul_assoc,hu,mul_one]
    _ = _:=by rw [he,mul_assoc,hu,mul_one]
theorem jacobi_choose_D (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0 < r)
    (w:ZMod (p^2)) (hw:3*w=1) :
    ((7*r).choose r:ZMod (p^2))=2*w*((3*r).choose r:ZMod (p^2))*(1+(p:ZMod (p^2))*(Hsq p (3*r-1)-Hsq p (2*r-1))):=by
  have h:=shifted_choose p (3*r) (2*r) (by omega) (by omega) (by omega)
  rw [show p+3*r-1=7*r by omega,show 3*r-2*r=r by omega] at h
  have hprev:=previous_scaled p r 1 2 hr hp (by decide) (by decide)
  simp only [one_mul,Nat.cast_ofNat] at hprev
  have he:((3*r-1).choose r:ZMod (p^2))=2*w*((3*r).choose r:ZMod (p^2)):=by
    linear_combination w*hprev-((3*r-1).choose r:ZMod (p^2))*hw
  rw [he] at h
  exact h
theorem jacobi_choose_E (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0 < r)
    (w:ZMod (p^2)) (hw:3*w=1) :
    ((7*r).choose (2*r):ZMod (p^2))=w*((3*r).choose r:ZMod (p^2))*(1+(p:ZMod (p^2))*(Hsq p (3*r-1)-Hsq p (r-1))):=by
  have h:=shifted_choose p (3*r) r hr (by omega) (by omega)
  rw [show p+3*r-1=7*r by omega,show 3*r-r=2*r by omega] at h
  have hprev:=previous_scaled p r 2 1 hr hp (by decide) (by decide)
  simp only [Nat.cast_one,one_mul] at hprev
  have hs:(3*r).choose (2*r)=(3*r).choose r:=by
    calc
      _ = (3*r).choose (3*r-2*r):=by first | exact Nat.choose_symm (by omega) | exact (Nat.choose_symm (by omega)).symm
      _ = _:=by rw [show 3*r-2*r=r by omega]
  rw [hs] at hprev
  have he:((3*r-1).choose (2*r):ZMod (p^2))=w*((3*r).choose r:ZMod (p^2)):=by
    linear_combination w*hprev-((3*r-1).choose (2*r):ZMod (p^2))*hw
  rw [he] at h
  exact h
theorem jacobi_choose_C (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0 < r) :
    ((3*r).choose r:ZMod (p^2))=(-1:ZMod (p^2))^r*((2*r).choose r:ZMod (p^2))*(1+(p:ZMod (p^2))*(Hsq p r-Hsq p (2*r))):=by
  have hchain:=choose_chain_ring (R:=ZMod (p^2)) (4*r) (2*r) r (by omega) (by omega)
  rw [show 4*r-r=3*r by omega,show 2*r-r=r by omega] at hchain
  have hR:=signed_choose_linear p r (by omega)
  have h2:=signed_choose_linear p (2*r) (by omega)
  rw [show p-1=4*r by omega] at hR h2
  have hsign:(-1:ZMod (p^2))^(2*r)=1:=by rw [pow_mul (-1:ZMod (p^2)) 2 r]; simp
  rw [hsign,mul_one] at h2
  let S:=(-1:ZMod (p^2))^r
  let X:=((3*r).choose r:ZMod (p^2))
  let B:=((2*r).choose r:ZMod (p^2))
  let A:=Hsq p r
  let H:=Hsq p (2*r)
  have he:X*(1-(p:ZMod (p^2))*A)=S*B*(1-(p:ZMod (p^2))*H):=by
    change ((4*r).choose r:ZMod (p^2))*S=1-(p:ZMod (p^2))*A at hR
    change ((4*r).choose (2*r):ZMod (p^2))=1-(p:ZMod (p^2))*H at h2
    change ((4*r).choose (2*r):ZMod (p^2))*B=((4*r).choose r:ZMod (p^2))*X at hchain
    linear_combination -S*hchain-X*hR+S*B*h2
  change X=S*B*(1+(p:ZMod (p^2))*(A-H))
  linear_combination (1+(p:ZMod (p^2))*A)*he+(X*A^2-S*B*A*H)*p_square_zero p
end
end N57.N9.N50.N18
namespace N57.N9.N51.N8
open N57.N21.N31 N57.N37 N57.N38 N57.N69.N41 N57.N69.N63.N42 N57.N69.N63.N45 N57.N69.N63.N50.N67 N57.N9.N51.N19
noncomputable section
theorem gamma_small_delta (p n:ℕ) [Fact p.Prime] (hp:3<p) (hn:n<p) :
    gammaDelta p ((n+1:ℕ):ZMod (p^2))=gammaBlock p (n+1)-1:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hp2:p<p^2:=by nlinarith
  unfold gammaDelta
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:n+1<p^2)]
theorem gamma_binomial (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) (v:ZMod (p^2)) (hv:4*v=1) :
    gammaR p (2*v)*((gammaR p (3*v))⁻¹)^2 =
      -((2*r).choose r:ZMod (p^2))*(1+2*v*(p:ZMod (p^2))*(Hsq p r-Hsq p (2*r))):=by
  have hc:(p:ZMod (p^2))=4*(r:ZMod (p^2))+1:=by
    have he:=congrArg (fun n:ℕ => (n:ZMod (p^2))) hp
    push_cast at he
    exact he
  have hhalf:((2*r+1:ℕ):ZMod (p^2))+(p:ZMod (p^2))*(-2*v)=2*v:=by
    push_cast; linear_combination -2*v*hc-(2*(r:ZMod (p^2))+1)*hv
  have hquarter:((r+1:ℕ):ZMod (p^2))+(p:ZMod (p^2))*(-v)=3*v:=by
    push_cast; linear_combination -v*hc-((r:ZMod (p^2))+1)*hv
  let A:=gammaR p ((r+1:ℕ):ZMod (p^2))
  let B:=gammaR p ((2*r+1:ℕ):ZMod (p^2))
  let D:=gammaDelta p ((r+1:ℕ):ZMod (p^2))
  let E:=gammaDelta p ((2*r+1:ℕ):ZMod (p^2))
  let C:=((2*r).choose r:ZMod (p^2))
  have ha:=gammaR_inv_linear p (2*r) (by omega) (by omega) ((r+1:ℕ):ZMod (p^2)) (-v)
  rw [hquarter] at ha
  have hb:=gammaR_linear p (2*r) (by omega) (by omega) ((2*r+1:ℕ):ZMod (p^2)) (-2*v)
  rw [hhalf] at hb
  change (gammaR p (3*v))⁻¹=A⁻¹*(1-(-v)*D) at ha
  change gammaR p (2*v)=B*(1+(-2*v)*E) at hb
  have hd:reduceP p D=0:=gammaDelta_reduce p (2*r) (by omega) (by omega) _
  have he:reduceP p E=0:=gammaDelta_reduce p (2*r) (by omega) (by omega) _
  have hDD:D^2=0:=by simpa only [pow_two] using kernel_mul_zero p D D hd hd
  have hDE:=kernel_mul_zero p D E hd he
  have hproduct:(1+(-2*v)*E)*(1-(-v)*D)^2=1+2*v*(D-E):=by
    linear_combination (v^2-2*v^3*E)*hDD-4*v^2*hDE
  have hdiff:D-E=(p:ZMod (p^2))*(Hsq p r-Hsq p (2*r)):=by
    unfold D E
    rw [gamma_small_delta p r (by omega) (by omega),gamma_small_delta p (2*r) (by omega) (by omega)]
    linear_combination gammaBlock_difference p (2*r) r (2*r) (by omega) (by omega) (by omega) (by omega)
  have hfact:C*(r.factorial:ZMod (p^2))^2=((2*r).factorial:ZMod (p^2)):=by
    have h:=Nat.choose_mul_factorial_mul_factorial (show r≤2*r by omega)
    rw [show 2*r-r=r by omega] at h
    have h' := congrArg (fun n:ℕ => (n:ZMod (p^2))) h
    push_cast at h'
    dsimp [C]
    linear_combination h'
  have hA:A=(-1:ZMod (p^2))^(r+1)*(r.factorial:ZMod (p^2)):=by
    unfold A
    rw [gammaR_nat p (2*r) _ (by omega) (by omega),gammaNat_factorial p r (by omega) (by omega)]
  have hB:B= -((2*r).factorial:ZMod (p^2)):=by
    unfold B
    rw [gammaR_nat p (2*r) _ (by omega) (by omega),gammaNat_factorial p (2*r) (by omega) (by omega),pow_succ (-1:ZMod (p^2)) (2*r),pow_mul (-1:ZMod (p^2)) 2 r]
    norm_num
  have hs:((-1:ZMod (p^2))^(r+1))^2=1:=by
    rw [←pow_mul,Nat.mul_comm (r+1) 2,pow_mul (-1:ZMod (p^2)) 2 (r+1)]
    simp
  have hA2:A^2=(r.factorial:ZMod (p^2))^2:=by rw [hA,mul_pow,hs,one_mul]
  have hB2:B= -C*A^2:=by rw [hB,hA2]; linear_combination hfact
  have hu:=ZMod.mul_inv_of_unit A (gammaR_unit p _)
  have hbase:B*(A⁻¹)^2 = -C:=by
    rw [hB2]
    calc
      _ = -C*(A*A⁻¹)^2:=by ring
      _ = _:=by rw [hu,one_pow,mul_one]
  rw [ha,hb]
  calc
    _ = B*(A⁻¹)^2*((1+(-2*v)*E)*(1-(-v)*D)^2):=by ring
    _ = -C*(1+2*v*(D-E)):=by rw [hbase,hproduct]
    _ = _:=by rw [hdiff]; dsimp [C]; ring
open N57.N9.N50.N18 N57.N9.N50.N64 N57.N9.N48.N72 N57.N9.N49.N61
theorem lifted_jacobi_clean (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (v w:ZMod (p^2)) (hv:4*v=1) (hw:3*w=1) :
    (∑ x:ZMod p, omegaLift p x^(3*r)*omegaLift p (1-x)^(3*r)) =
      -((2*r).choose r:ZMod (p^2))*(1+2*v*(p:ZMod (p^2))*(Hsq p r-Hsq p (2*r))):=by
  rw [lifted_jacobi p r hr hp v hv,Nat.cast_sub (by omega:1≤p),Nat.cast_one]
  have hs:((-1:ZMod (p^2))^r)^2=1:=by
    rw [←pow_mul,Nat.mul_comm r 2,pow_mul (-1:ZMod (p^2)) 2 r]; simp
  exact jacobi_cleanup (p:ZMod (p^2)) v w ((-1:ZMod (p^2))^r) _ _ _ _ _ _ (Hsq p (3*r)) _ _ _
    (p_square_zero p) hv hw hs (jacobi_choose_C p r hp hr) (jacobi_choose_D p r hp hr w hw)
    (jacobi_choose_E p r hp hr w hw) (weighted_H p r hp hr)
theorem lifted_jacobi_gamma (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (v w:ZMod (p^2)) (hv:4*v=1) (hw:3*w=1) :
    (∑ x:ZMod p, omegaLift p x^(3*r)*omegaLift p (1-x)^(3*r)) = gammaR p (2*v)*((gammaR p (3*v))⁻¹)^2:=by
  rw [gamma_binomial p r hp hr v hv]
  exact lifted_jacobi_clean p r hr hp v w hv hw
end
end N57.N9.N51.N8
namespace N57.N9.N51.N14
open N57.N9.N47.N68
noncomputable section
variable {K:Type*} [Field K]
theorem fourth_cases (i z:K) (hi:i^2 = -1) (hz:z^4=1) :
    z=1 ∨ z=(-1) ∨ z=i ∨ z=-i:=by
  have h:(z^2-1)*(z^2+1)=0:=by linear_combination hz
  rcases mul_eq_zero.mp h with h|h
  · have he:(z-1)*(z+1)=0:=by linear_combination h
    rcases mul_eq_zero.mp he with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (by linear_combination h))
  · have he:(z-i)*(z+i)=0:=by linear_combination h-hi
    rcases mul_eq_zero.mp he with h|h
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
def rootIndex (i z:K):ℕ:=by
  classical
  exact if z=1 then 0 else if z=-1 then 2 else if z=i then 1 else 3
theorem index_lt (i z:K):rootIndex i z<4:=by unfold rootIndex; split <;> first | omega | (split <;> first | omega | (split <;> omega))
theorem root_ne (i:K) (hi:i^2 = -1) (h2:(2:K)≠0):i≠0 ∧ i≠1 ∧ i≠-1 ∧ i≠-i:=by
  have h10:(1:K)≠0:=one_ne_zero
  refine ⟨?_,?_,?_,?_⟩
  · intro h; rw [h] at hi; norm_num at hi
  · intro h
    apply h2
    have he:(1:K)= -1:=by simpa [h] using hi
    linear_combination he
  · intro h
    apply h2
    have he:(1:K)= -1:=by simpa [h] using hi
    linear_combination he
  · intro h
    have hi0:i≠0:=by intro h'; rw [h'] at hi; norm_num at hi
    apply (mul_ne_zero h2 hi0)
    linear_combination h
theorem index_spec (i z:K) (hi:i^2 = -1) (hz:z^4=1):i^(rootIndex i z)=z:=by
  unfold rootIndex
  split
  · rename_i h; simp [h]
  split
  · rename_i h; simp [hi,h]
  split
  · rename_i h; simp [h]
  · rename_i h1 h2 h3
    rcases fourth_cases i z hi hz with h|h|h|h
    · exact (h1 h).elim
    · exact (h2 h).elim
    · exact (h3 h).elim
    · rw [h,show (3:ℕ)=2+1 by decide,pow_add,hi,pow_one]; ring
theorem root_powers_injective (i:K) (hi:i^2 = -1) (h2:(2:K)≠0)
    (a b:ℕ) (ha:a<4) (hb:b<4) (he:i^a=i^b):a=b:=by
  obtain ⟨hi0,hi1,hin1,hineg⟩:=root_ne i hi h2
  have h3:i^3 = -i:=by rw [show (3:ℕ)=2+1 by decide,pow_add,hi,pow_one]; ring
  have h1n:(1:K)≠-1:=by intro h; apply h2; linear_combination h
  have hn1:(-1:K)≠1:=Ne.symm h1n
  have hni1 : -i≠(1:K):=by intro h; apply hin1; linear_combination -h
  have hnin1 : -i≠(-1:K):=by intro h; apply hi1; linear_combination -h
  have h1i:=Ne.symm hi1
  have hn1i:=Ne.symm hin1
  have hiNi:=Ne.symm hineg
  have h1ni:=Ne.symm hni1
  have hn1ni:=Ne.symm hnin1
  interval_cases a <;> interval_cases b <;> simp_all only [pow_zero,pow_one,hi,h3,not_false_eq_true] <;> omega
theorem fourth_pow_mod {R:Type*} [Monoid R] (i:R) (hi:i^4=1) (n:ℕ):i^n=i^(n%4):=by
  calc
    _ = i^(n%4+4*(n/4)):=congrArg (fun t:ℕ => i^t) (Nat.mod_add_div n 4).symm
    _ = _:=by rw [pow_add,pow_mul,hi,one_pow,mul_one]
theorem index_add (i z w:K) (hi:i^2 = -1) (h2:(2:K)≠0) (hz:z^4=1) (hw:w^4=1) :
    rootIndex i (z*w)=(rootIndex i z+rootIndex i w)%4:=by
  have hi4:i^4=1:=by linear_combination (i^2-1)*hi
  have hzw:(z*w)^4=1:=by rw [mul_pow,hz,hw,mul_one]
  apply root_powers_injective i hi h2 _ _ (index_lt _ _) (Nat.mod_lt _ (by decide))
  rw [index_spec _ _ hi hzw,←fourth_pow_mod i hi4,pow_add,index_spec _ _ hi hz,index_spec _ _ hi hw]
def gi:GaussianInt:=⟨0,1⟩
theorem gi_sq:gi^2=(-1:GaussianInt):=by decide
def evalGaussian {R:Type*} [CommRing R] (i:R) (hi:i^2 = -1):GaussianInt →+* R :=
  Zsqrtd.lift ⟨i,by simpa [pow_two] using hi⟩
theorem evalGaussian_gi {R:Type*} [CommRing R] (i:R) (hi:i^2 = -1):evalGaussian i hi gi=i:=by
  unfold evalGaussian
  rw [Zsqrtd.lift_apply_apply]
  simp [gi]
theorem evalGaussian_coords {R:Type*} [CommRing R] (i:R) (hi:i^2 = -1) (a:GaussianInt) :
    evalGaussian i hi a=(a.re:R)+(a.im:R)*i:=by
  exact Zsqrtd.lift_apply_apply _ _
def chi (p r:ℕ) [Fact p.Prime] (i:ZMod p) (x:ZMod p):GaussianInt :=
  if x=0 then 0 else gi^(rootIndex i (x^(3*r)))
theorem chi_zero (p r:ℕ) [Fact p.Prime] (i:ZMod p):chi p r i 0=0:=by simp [chi]
theorem power_four (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (x:ZMod p) (hx:x≠0):(x^(3*r))^4=1:=by
  have he:=ZMod.pow_card_sub_one_eq_one hx
  rw [show p-1=4*r by omega] at he
  calc
    _ = (x^(4*r))^3:=by simp only [←pow_mul]; congr 1; omega
    _ = 1:=by rw [he,one_pow]
theorem chi_eval (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) (i:ZMod p) (hi:i^2 = -1) (x:ZMod p) :
    evalGaussian i hi (chi p r i x)=x^(3*r):=by
  by_cases hx:x=0
  · simp [chi,hx,zero_pow (by omega:3*r≠0)]
  · rw [chi,if_neg hx,map_pow,evalGaussian_gi,index_spec _ _ hi (power_four p r hp x hx)]
theorem chi_mul (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) (i:ZMod p) (hi:i^2 = -1) (x y:ZMod p) :
    chi p r i (x*y)=chi p r i x*chi p r i y:=by
  by_cases hx:x=0
  · simp [chi,hx]
  by_cases hy:y=0
  · simp [chi,hy]
  have h2:(2:ZMod p)≠0:=by
    intro hz; have hd:=(ZMod.natCast_eq_zero_iff 2 p).mp hz
    have:=Nat.le_of_dvd (by decide:0<2) hd; omega
  have hgi4:gi^4=1:=by linear_combination (gi^2-1)*gi_sq
  rw [chi,if_neg (mul_ne_zero hx hy),chi,if_neg hx,chi,if_neg hy,mul_pow,
    index_add _ _ _ hi h2 (power_four p r hp x hx) (power_four p r hp y hy),←fourth_pow_mod gi hgi4,pow_add]
theorem chi_four (p r:ℕ) [Fact p.Prime] (i:ZMod p) (x:ZMod p) (hx:x≠0):chi p r i x^4=1:=by
  have hgi4:gi^4=1:=by linear_combination (gi^2-1)*gi_sq
  rw [chi,if_neg hx,←pow_mul,Nat.mul_comm (rootIndex i (x^(3*r))) 4,pow_mul,hgi4,one_pow]
theorem chi_nontrivial (p r k:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) (hk:0<k) (hk' : k<4)
    (i:ZMod p) (hi:i^2 = -1):∃ x:ZMod p, x≠0 ∧ chi p r i x^k≠1:=by
  have hd:¬(p-1)∣(3*r*k):=by
    intro hd; obtain ⟨a,ha⟩:=hd
    have he:3*k=4*a:=by
      apply Nat.eq_of_mul_eq_mul_left hr
      rw [show r*(3*k)=3*r*k by ring,ha,show p-1=4*r by omega]; ring
    omega
  have he:¬∀ a:(ZMod p)ˣ, a^(3*r*k)=1:=by
    intro h; apply hd
    simpa [ZMod.card p] using (FiniteField.forall_pow_eq_one_iff (ZMod p) (3*r*k)).mp h
  push_neg at he
  obtain ⟨a,ha⟩:=he
  refine ⟨a,Units.ne_zero a,?_⟩
  intro h
  apply ha; apply Units.ext
  have he:=congrArg (evalGaussian i hi) h
  rw [map_pow,map_one,chi_eval p r hp hr i hi,←pow_mul] at he
  simpa using he
theorem chi_sum (p r k:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) (hk:0<k) (hk' : k<4)
    (i:ZMod p) (hi:i^2 = -1):(∑ x:ZMod p, chi p r i x^k)=0:=by
  obtain ⟨a,ha,hn⟩:=chi_nontrivial p r k hp hr hk hk' i hi
  apply character_sum_zero_domain (fun x:ZMod p => chi p r i x^k) _ a ha hn
  intro x y; rw [chi_mul p r hp hr i hi,mul_pow]
end
end N57.N9.N51.N14
namespace N57.N9.N53.N75
open N57.N21.N31 N57.N9.N47.N61 N57.N9.N47.N68 N57.N9.N48.N72 N57.N9.N49.N61 N57.N9.N51.N14 N57.N9.N51.N8 N57.N69.N63.N45
noncomputable section
theorem reduce_root (p:ℕ) [Fact p.Prime] (i:ZMod (p^2)) (hi:i^2= -1) :
    (reduceP p i)^2= -1:=by
  simpa only [map_pow,map_neg,map_one] using congrArg (reduceP p) hi
theorem reduce_eval (p:ℕ) [Fact p.Prime] (i:ZMod (p^2)) (hi:i^2= -1) (z:GaussianInt) :
    reduceP p (evalGaussian i hi z)=evalGaussian (reduceP p i) (reduce_root p i hi) z:=by
  simp only [evalGaussian_coords,map_add,map_mul,map_intCast]
theorem chi_lift (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod (p^2)) (hi:i^2= -1) (x:ZMod p) :
    evalGaussian i hi (chi p r (reduceP p i) x)=omegaLift p x^(3*r):=by
  by_cases hx:x=0
  · rw [hx,chi_zero,map_zero,omega_zero,zero_pow (by omega:3*r≠0)]
  · let a:=evalGaussian i hi (chi p r (reduceP p i) x)
    let b:=omegaLift p x^(3*r)
    have ha:a^4=1:=by dsimp [a]; rw [←map_pow,chi_four p r _ x hx,map_one]
    have hb:b^4=1:=by
      dsimp [b]
      calc
        _ = (omegaLift p x^(p-1))^3:=by simp only [←pow_mul]; congr 1; omega
        _ = 1:=by rw [omega_order p x hx,one_pow]
    have hred:reduceP p a=x^(3*r):=by
      dsimp [a]; rw [reduce_eval,chi_eval p r hp hr (reduceP p i) (reduce_root p i hi)]
    have hred' : reduceP p b=x^(3*r):=by dsimp [b]; rw [map_pow,omega_reduce]
    have hn:(a-b)^2=0:=by apply kernel_square p; rw [map_sub,hred,hred',sub_self]
    have hu:IsUnit b:=square_unit_of_reduce p b (by rw [hred']; exact pow_ne_zero _ hx)
    have h4:IsUnit (4:ZMod (p^2)):=by simpa using small_square_unit p 4 (by omega) (by decide)
    exact fourth_lift_unique a b ha hb hn (h4.mul (hu.pow 3))
theorem gaussian_jacobi_gamma (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (i v w:ZMod (p^2)) (hi:i^2= -1) (hv:4*v=1) (hw:3*w=1) :
    evalGaussian i hi (jacobi (chi p r (reduceP p i)))=gammaR p (2*v)*((gammaR p (3*v))⁻¹)^2:=by
  unfold jacobi
  simp only [map_sum,map_mul,chi_lift p r hp hr i hi]
  exact lifted_jacobi_gamma p r hr hp v w hv hw
end
end N57.N9.N53.N75
namespace N57.N9.N55.N7
open N57.N21.N31 N57.N69.N63.N45 N57.N9.N48.N72 N57.N9.N51.N14 N57.N9.N53.N75
noncomputable section
theorem coefficient_eq (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod (p^2)) (hi:i^2= -1) :
    third p^(3*p*r)=evalGaussian i hi ((chi p r (reduceP p i) 3)^3):=by
  have h3:(3:ZMod p)≠0:=by
    intro h
    have:=Nat.le_of_dvd (by decide:0<3) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
    omega
  let z:ZMod (p^2):=omegaLift p (3:ZMod p)
  have hz:z=(3:ZMod (p^2))^p:=by
    simpa only [z,map_ofNat] using omega_any p (3:ZMod (p^2))
  have horder:z^(4*r)=1:=by
    have h:=omega_order p (3:ZMod p) h3
    rwa [show p-1=4*r by omega] at h
  have hinv:(3:ZMod (p^2))*third p=1:=third_mul p (by omega)
  have ht:z^r*third p^(p*r)=1:=by
    rw [hz,←pow_mul]
    rw [←mul_pow,hinv,one_pow]
  have hpow:(z^r)^4=1:=by rw [←pow_mul,show r*4=4*r by omega,horder]
  have hcube:(z^r)^3*(third p^(p*r))^3=1:=by rw [←mul_pow,ht,one_pow]
  have hcoef:third p^(3*p*r)=z^r:=by
    rw [show 3*p*r=(p*r)*3 by ring,pow_mul]
    linear_combination (z^r)*hcube-(third p^(p*r))^3*hpow
  rw [map_pow,chi_lift p r hp hr i hi]
  change third p^(3*p*r)=(z^(3*r))^3
  rw [hcoef,←pow_mul,show 3*r*3=r+4*r*2 by ring,pow_add,pow_mul z (4*r) 2,horder,one_pow,mul_one]
theorem chi_cases (p r:ℕ) [Fact p.Prime] (i x:ZMod p) (hx:x≠0) :
    chi p r i x=1 ∨ chi p r i x= -1 ∨ chi p r i x=gi ∨ chi p r i x= -gi:=by
  rw [chi,if_neg hx]
  have hn:=index_lt i (x^(3*r))
  generalize rootIndex i (x^(3*r))=n at hn ⊢
  interval_cases n <;> simp [gi_sq,pow_succ,gi] <;> decide
theorem chi_minus_one (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod p) (hi:i^2= -1):chi p r i (-1)=(-1:GaussianInt)^r:=by
  have h2:(2:ZMod p)≠0:=by
    intro h
    have:=Nat.le_of_dvd (by decide:0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have hneg:(-1:ZMod p)≠1:=by intro h; apply h2; linear_combination -h
  have hz:(-1:ZMod p)^(3*r)=(-1:ZMod p)^r:=by
    rw [show 3*r=r+2*r by omega,pow_add,pow_mul (-1:ZMod p) 2 r]
    simp
  have hcases:r%2=0 ∨ r%2=1:=by omega
  have h4 (R:Type) [CommRing R] (n:ℕ):(-1:R)^n=(-1:R)^(n%2):=by
    calc
      _ = (-1:R)^(n%2+2*(n/2)):=congrArg (fun k:ℕ => (-1:R)^k) (Nat.mod_add_div n 2).symm
      _ = _:=by rw [pow_add,pow_mul]; simp
  have h0:(-1:ZMod p)≠0:=neg_ne_zero.mpr one_ne_zero
  have hidx:rootIndex i ((-1:ZMod p)^(3*r))=2*(r%2):=by
    apply root_powers_injective i hi h2 _ _ (index_lt _ _) (by omega)
    rw [index_spec _ _ hi (power_four p r hp (-1) h0),pow_mul i 2 (r%2),hi,hz,h4 (ZMod p) r]
  rw [chi,if_neg h0,hidx,pow_mul gi 2 (r%2),gi_sq,←h4 GaussianInt r]
end
end N57.N9.N55.N7
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N9.N60.N51.N10
open Polynomial
noncomputable section
variable (R:Type*) [CommRing R] [Nontrivial R]
def geomPoly (p:ℕ):R[X] := ∑ j ∈ Finset.range p, X^j
theorem geom_coeff (p k:ℕ):(geomPoly R p).coeff k=if k<p then 1 else 0:=by
  classical
  unfold geomPoly
  rw [finset_sum_coeff]
  simp only [coeff_X_pow]
  by_cases hk:k<p
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp
    · intro b hb hne; simp [hne,Ne.symm hne]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hne:b≠k:=fun he => hk (he ▸ Finset.mem_range.mp hb)
    simp [hne,Ne.symm hne]
theorem geom_degree (p:ℕ) (hp:0<p):(geomPoly R p).natDegree=p-1:=by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [geom_coeff,if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [geom_coeff,if_pos (by omega)]
    exact one_ne_zero
theorem geom_monic (p:ℕ) (hp:0<p):(geomPoly R p).Monic:=by
  unfold Monic leadingCoeff
  rw [geom_degree R p hp,geom_coeff,if_pos (by omega)]
theorem const_inj (p:ℕ) (hp:1<p):Function.Injective (AdjoinRoot.of (geomPoly R p)):=by
  intro a b he
  apply sub_eq_zero.mp
  by_contra hn
  have hh:AdjoinRoot.of (geomPoly R p) (a-b)=0:=by rw [map_sub,he,sub_self]
  have hd:geomPoly R p ∣ C (a-b):=by
    apply AdjoinRoot.mk_eq_zero.mp
    simpa only [AdjoinRoot.mk_C] using hh
  have hm:(geomPoly R p).Monic:=geom_monic R p (by omega)
  have hl:(geomPoly R p).natDegree ≤ (C (a-b)).natDegree:=by
    first
    | exact Polynomial.Monic.natDegree_le_of_dvd hm (C_ne_zero.mpr hn) hd
    | obtain ⟨q,hq⟩:=hd
      have hq0:q ≠ 0:=by intro hz; apply C_ne_zero.mpr hn; simp [hq,hz]
      have he:(C (a-b)).natDegree = (geomPoly R p).natDegree+q.natDegree:=by
        rw [hq]
        first | exact Polynomial.Monic.natDegree_mul' hm hq0 | exact?
      omega
    | exact?
  rw [geom_degree R p (by omega),natDegree_C] at hl
  omega
abbrev Cyclo (p:ℕ):=AdjoinRoot (geomPoly R p)
def zeta (p:ℕ):Cyclo R p:=AdjoinRoot.root (geomPoly R p)
theorem zeta_sum (p:ℕ):(∑ j ∈ Finset.range p, zeta R p^j)=0:=by
  have h:AdjoinRoot.mk (geomPoly R p) (geomPoly R p)=0:=AdjoinRoot.mk_self
  unfold geomPoly at h
  simp only [map_sum,map_pow,AdjoinRoot.mk_X] at h
  exact h
theorem geom_mul {p:ℕ} (z:Cyclo R p) (n:ℕ):(z-1)*(∑ j ∈ Finset.range n,z^j)=z^n-1:=by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,pow_succ]; linear_combination ih
theorem zeta_order (p:ℕ):zeta R p^p=1:=by
  have h:=geom_mul R (p:=p) (zeta R p) p
  rw [zeta_sum,mul_zero] at h
  linear_combination -h
def addChar (p:ℕ) (x:ZMod p):Cyclo R p:=zeta R p^x.val
theorem zeta_pow_mod (p n:ℕ):zeta R p^n=zeta R p^(n%p):=by
  calc
    _ = zeta R p^(n%p+p*(n/p)):=congrArg (fun j:ℕ => zeta R p^j) (Nat.mod_add_div n p).symm
    _ = _:=by rw [pow_add,pow_mul,zeta_order,one_pow,mul_one]
theorem addChar_add (p:ℕ) [Fact p.Prime] (x y:ZMod p):addChar R p (x+y)=addChar R p x*addChar R p y:=by
  letI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
  have h:(x+y).val=(x.val+y.val)%p:=by
    have he:((x.val+y.val:ℕ):ZMod p)=x+y:=by push_cast; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    calc
      _ = ((x.val+y.val:ℕ):ZMod p).val:=congrArg ZMod.val he.symm
      _ = _:=by rw [ZMod.val_natCast]
  unfold addChar
  rw [h,←zeta_pow_mod,pow_add]
theorem addChar_zero (p:ℕ) [Fact p.Prime]:addChar R p 0=1:=by simp [addChar]
theorem addChar_sum (p:ℕ) [Fact p.Prime]:(∑ x:ZMod p, addChar R p x)=0:=by
  letI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
  classical
  rw [←zeta_sum R p]
  let e:ZMod p ≃ Fin p :=
    { toFun:=fun x => ⟨x.val,ZMod.val_lt x⟩
      invFun:=fun x => (x.val:ZMod p)
      left_inv:=fun x => ZMod.natCast_zmod_val x
      right_inv:=by
        intro x
        apply Fin.ext
        change ((x.val:ℕ):ZMod p).val=x.val
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt] }
  calc
    _ = ∑ x:Fin p, zeta R p^(x.val):=by
      change (∑ x:ZMod p, (fun j:Fin p => zeta R p^j.val) (e x))=_
      exact Equiv.sum_comp e (fun j:Fin p => (zeta R p:Cyclo R p)^j.val)
    _ = _:=by rw [Fin.sum_univ_eq_sum_range]
theorem addChar_cube (p:ℕ) [Fact p.Prime] (x:ZMod p):addChar R p x^3=addChar R p (3*x):=by
  rw [show (3:ZMod p)*x=x+x+x by ring,addChar_add,addChar_add]; ring
end
end N57.N9.N60.N51.N10
namespace N57.N9.N60.N51.N20
open N57.N9.N47.N68 N57.N9.N47.N61 N57.N9.N60.N51.N10
noncomputable section
variable {R:Type*} [CommRing R] [Nontrivial R]
theorem fourth_cube_square (a:R) (h:a=0 ∨ a^4=1):(a^3)^2=a^2:=by
  rcases h with h|h
  · simp [h]
  · rw [←pow_mul,show (3*2:ℕ)=4+2 by decide,pow_add,h,one_mul]
theorem fourth_pair (a:R) (h:a^4=1):a*a^3=1:=by
  calc
    _ = a^(1+3):=by rw [pow_add,pow_one]
    _ = 1:=h
theorem gauss_norm_descent (p:ℕ) [Fact p.Prime] (hp:1<p) (c:ZMod p → R)
    (hm:∀ x y, c (x*y)=c x*c y) (hz:c 0=0) (ho:c 1=1)
    (hc4:∀ x≠0, c x^4=1)
    (hs1:(∑ x:ZMod p, c x)=0) (hs2:(∑ x:ZMod p,c x^2)=0) :
    (p:R)*(jacobi c*jacobi (fun x => c x^3))=(p:R)^2:=by
  letI:Nontrivial (Cyclo R p):=⟨⟨AdjoinRoot.of (geomPoly R p) 0, AdjoinRoot.of (geomPoly R p) 1,
    fun he => zero_ne_one (const_inj R p (by omega) he)⟩⟩
  let E:=AdjoinRoot.of (geomPoly R p)
  let f:ZMod p → Cyclo R p:=fun x => E (c x)
  let z:=addChar R p
  have hf:∀ x y, f (x*y)=f x*f y:=by intro x y; simp [f,hm]
  have h0:f 0=0:=by simp [f,hz]
  have h1:f 1=1:=by simp [f,ho]
  have h4:∀ x≠0, f x^4=1:=by intro x hx; simp [f,←map_pow,hc4 x hx]
  have hcase:∀ x, f x=0 ∨ f x^4=1:=by
    intro x; by_cases hx:x=0
    · exact Or.inl (hx ▸ h0)
    · exact Or.inr (h4 x hx)
  have hsum1:(∑ x:ZMod p,f x)=0:=by simp [f,←map_sum,hs1]
  have hsum2:(∑ x:ZMod p,f x^2)=0:=by simp [f,←map_pow,←map_sum,hs2]
  have hm2:∀ x y:ZMod p, f (x*y)^2=f x^2*f y^2:=by intro x y; rw [hf,mul_pow]
  have hm3:∀ x y:ZMod p, f (x*y)^3=f x^3*f y^3:=by intro x y; rw [hf,mul_pow]
  have h6:∀ x:ZMod p, (f x^3)^2=f x^2:=fun x => fourth_cube_square _ (hcase x)
  have hsum6:(∑ x:ZMod p,(f x^3)^2)=0:=by simp_rw [h6]; exact hsum2
  have hza:=addChar_add R p
  have hzz:=addChar_zero R p
  have hzs:=addChar_sum R p
  have heps:f (-1)^2=1:=by rw [pow_two,←hf,neg_mul_neg,one_mul,h1]
  have hpair:∀ x:ZMod p, x≠0 → f x*f x^3=1:=fun x hx => fourth_pair _ (h4 x hx)
  have hpair2:∀ x:ZMod p, x≠0 → f x^2*f x^2=1:=by
    intro x hx; rw [←pow_add]; exact h4 x hx
  have hg:=gauss_product f (fun x => f x^3) z hf (by simp [h0]) hpair hsum1 hza hzz hzs
  have hq:=gauss_product (fun x => f x^2) (fun x => f x^2) z hm2 (by simp [h0]) hpair2 hsum2 hza hzz hzs
  have hg1:=gauss_square f z hf h0 hsum2 hza
  have hg3:=gauss_square (fun x => f x^3) z hm3 (by simp [h0]) hsum6 hza
  simp only [h6] at hg3
  rw [ZMod.card p] at hg hq
  rw [heps,one_mul,←pow_two] at hq
  have h:=gauss_norm_product _ _ _ _ _ (p:Cyclo R p) (f (-1)) hg1 hg3 hq hg heps
  apply const_inj R p hp
  simpa only [map_mul,map_pow,map_natCast,jacobi,f,map_sum] using h
theorem gauss_sign_descent (p:ℕ) [Fact p.Prime] (hp:3<p) (c:ZMod p → R)
    (hm:∀ x y, c (x*y)=c x*c y) (hz:c 0=0) (ho:c 1=1)
    (hc4:∀ x≠0, c x^4=1)
    (hs1:(∑ x:ZMod p,c x)=0) (hs2:(∑ x:ZMod p,c x^2)=0)
    (h3:(3:R)=0) (hpu:IsUnit (p:R)) :
    jacobi c ^ 2=c (-1)*c 3:=by
  letI:Nontrivial (Cyclo R p):=⟨⟨AdjoinRoot.of (geomPoly R p) 0, AdjoinRoot.of (geomPoly R p) 1,
    fun he => zero_ne_one (const_inj R p (by omega) he)⟩⟩
  let E:=AdjoinRoot.of (geomPoly R p)
  let f:ZMod p → Cyclo R p:=fun x => E (c x)
  let z:=addChar R p
  have hf:∀ x y, f (x*y)=f x*f y:=by intro x y; simp [f,hm]
  have h0:f 0=0:=by simp [f,hz]
  have h1:f 1=1:=by simp [f,ho]
  have h4:∀ x≠0, f x^4=1:=by intro x hx; simp [f,←map_pow,hc4 x hx]
  have hsum1:(∑ x:ZMod p,f x)=0:=by simp [f,←map_sum,hs1]
  have hsum2:(∑ x:ZMod p,f x^2)=0:=by simp [f,←map_pow,←map_sum,hs2]
  have hm2:∀ x y:ZMod p, f (x*y)^2=f x^2*f y^2:=by intro x y; rw [hf,mul_pow]
  have hm3:∀ x y:ZMod p, f (x*y)^3=f x^3*f y^3:=by intro x y; rw [hf,mul_pow]
  have hza:=addChar_add R p
  have hzz:=addChar_zero R p
  have hzs:=addChar_sum R p
  have heps:f (-1)^2=1:=by rw [pow_two,←hf,neg_mul_neg,one_mul,h1]
  have hpair:∀ x:ZMod p, x≠0 → f x*f x^3=1:=fun x hx => fourth_pair _ (h4 x hx)
  have hpair2:∀ x:ZMod p, x≠0 → f x^2*f x^2=1:=by intro x hx; rw [←pow_add]; exact h4 x hx
  have hg:=gauss_product f (fun x => f x^3) z hf (by simp [h0]) hpair hsum1 hza hzz hzs
  have hq:=gauss_product (fun x => f x^2) (fun x => f x^2) z hm2 (by simp [h0]) hpair2 hsum2 hza hzz hzs
  have hg1:=gauss_square f z hf h0 hsum2 hza
  rw [ZMod.card p] at hg hq
  rw [heps,one_mul,←pow_two] at hq
  have ha:(3:ZMod p)≠0:=by
    intro hz; have hd:=(ZMod.natCast_eq_zero_iff 3 p).mp hz
    have:=Nat.le_of_dvd (by decide:0<3) hd; omega
  have h3' : (3:Cyclo R p)=0:=by simpa only [map_ofNat,map_zero] using congrArg E h3
  have hInv:f ((3:ZMod p)⁻¹)^3=f 3:=by
    have he:f 3*f ((3:ZMod p)⁻¹)=1:=by rw [←hf,mul_inv_cancel₀ ha,h1]
    have hf3:=h4 3 ha
    have hi3:=congrArg (fun x:Cyclo R p => x^3) he
    rw [mul_pow,one_pow] at hi3
    calc
      _ = f 3^4*f ((3:ZMod p)⁻¹)^3:=by rw [hf3,one_mul]
      _ = f 3*(f 3^3*f ((3:ZMod p)⁻¹)^3):=by ring
      _ = _:=by rw [hi3,mul_one]
  have hF:=gauss_frobenius f (fun x => f x^3) z 3 ha h3' (fun _ => rfl) (addChar_cube R p) hm3 (f 3) hInv
  have hu:IsUnit (p:Cyclo R p):=by simpa only [map_natCast] using hpu.map E
  have h:=gauss_sign_identity _ _ _ _ (p:Cyclo R p) (f (-1)) (f 3) hg1 hq hg hF hu
  apply const_inj R p (by omega)
  simpa only [map_mul,map_pow,jacobi,f,map_sum] using h
end
end N57.N9.N60.N51.N20
namespace N57.N9.N60.N53.N76
open N57.N9.N47.N68 N57.N9.N51.N14 N57.N9.N60.N51.N20
noncomputable section
def barGaussian:GaussianInt →+* GaussianInt:=evalGaussian (-gi) (by linear_combination gi_sq)
theorem bar_coords (z:GaussianInt):(barGaussian z).re=z.re ∧ (barGaussian z).im= -z.im:=by
  rw [barGaussian,evalGaussian_coords]
  simp [gi]
theorem bar_chi (p r:ℕ) [Fact p.Prime] (i x:ZMod p):barGaussian (chi p r i x)=chi p r i x^3:=by
  have hgi:barGaussian gi=gi^3:=by
    have h:gi^3= -gi:=by rw [show (3:ℕ)=2+1 by decide,pow_add,gi_sq,pow_one,neg_one_mul]
    rw [h]
    exact evalGaussian_gi (-gi) _
  by_cases hx:x=0
  · simp [chi,hx]
  · rw [chi,if_neg hx,map_pow,hgi,←pow_mul,←pow_mul,Nat.mul_comm]
theorem chi_one (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod p) (hi:i^2= -1):chi p r i 1=1:=by
  have hc:=chi_four p r i 1 one_ne_zero
  have hm:=chi_mul p r hp hr i hi 1 1
  rw [one_mul] at hm
  have hn:chi p r i 1≠0:=by intro he; rw [he] at hc; norm_num at hc
  exact (mul_left_cancel₀ hn (show chi p r i 1*chi p r i 1=chi p r i 1*1 by rw [←hm,mul_one]))
theorem concrete_norm (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod p) (hi:i^2= -1) :
    let J:=jacobi (chi p r i)
    J.re^2+J.im^2=(p:ℤ):=by
  dsimp only
  let c:=chi p r i
  let J:=jacobi c
  have hc1:c 1=1:=chi_one p r hp hr i hi
  have hn:=gauss_norm_descent (R:=GaussianInt) p (by omega) c (chi_mul p r hp hr i hi)
    (chi_zero p r i) hc1 (chi_four p r i) (by simpa only [pow_one] using chi_sum p r 1 hp hr (by decide) (by decide) i hi)
    (chi_sum p r 2 hp hr (by decide) (by decide) i hi)
  have hbar:jacobi (fun x => c x^3)=barGaussian J:=by
    unfold J jacobi
    simp only [map_sum,map_mul,show ∀ x, barGaussian (c x)=c x^3 from bar_chi p r i]
  change (p:GaussianInt)*(J*jacobi (fun x => c x^3))=(p:GaussianInt)^2 at hn
  rw [hbar] at hn
  have hp0:(p:GaussianInt)≠0:=by exact_mod_cast (show p≠0 by omega)
  have he:J*barGaussian J=(p:GaussianInt):=by
    apply mul_left_cancel₀ hp0
    simpa only [pow_two] using hn
  have hcoords:=bar_coords J
  have h:=congrArg (fun z:GaussianInt => z.re) he
  first
  | change J.re*(barGaussian J).re + (-1)*(J.im*(barGaussian J).im)=(p:ℤ) at h
  | change J.re*(barGaussian J).re + (-1)*J.im*(barGaussian J).im=(p:ℤ) at h
  | change J.re*(barGaussian J).re + J.im*(barGaussian J).im*(-1)=(p:ℤ) at h
  | change J.re*(barGaussian J).re + J.im*((-1)*(barGaussian J).im)=(p:ℤ) at h
  | simp at h
  try rw [hcoords.1,hcoords.2] at h
  change J.re^2+J.im^2=(p:ℤ)
  linear_combination h
end
end N57.N9.N60.N53.N76
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N9.N65.N53.N76
open N57.N9.N47.N68 N57.N9.N51.N14 N57.N9.N60.N51.N20
noncomputable section
def barGaussian:GaussianInt →+* GaussianInt:=evalGaussian (-gi) (by linear_combination gi_sq)
theorem bar_coords (z:GaussianInt):(barGaussian z).re=z.re ∧ (barGaussian z).im= -z.im:=by
  rw [barGaussian,evalGaussian_coords]
  simp [gi]
theorem bar_chi (p r:ℕ) [Fact p.Prime] (i x:ZMod p):barGaussian (chi p r i x)=chi p r i x^3:=by
  have hgi:barGaussian gi=gi^3:=by
    have h:gi^3= -gi:=by rw [show (3:ℕ)=2+1 by decide,pow_add,gi_sq,pow_one,neg_one_mul]
    rw [h]
    exact evalGaussian_gi (-gi) _
  by_cases hx:x=0
  · simp [chi,hx]
  · rw [chi,if_neg hx,map_pow,hgi,←pow_mul,←pow_mul,Nat.mul_comm]
theorem chi_one (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod p) (hi:i^2= -1):chi p r i 1=1:=by
  have hc:=chi_four p r i 1 one_ne_zero
  have hm:=chi_mul p r hp hr i hi 1 1
  rw [one_mul] at hm
  have hn:chi p r i 1≠0:=by intro he; rw [he] at hc; norm_num at hc
  exact (mul_left_cancel₀ hn (show chi p r i 1*chi p r i 1=chi p r i 1*1 by rw [←hm,mul_one]))
end
end N57.N9.N65.N53.N76
namespace N57.N9.N65.N54.N59
open Polynomial N57.N9.N47.N68 N57.N9.N51.N14 N57.N9.N60.N51.N20 N57.N9.N65.N53.N76
noncomputable section
def q:Polynomial (ZMod 3):=X^2+1
abbrev R3:=AdjoinRoot q
theorem qdegree:q.natDegree=2:=by
  unfold q
  first
  | rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]; simp
  | exact?
theorem qmonic:q.Monic:=by
  unfold q
  first
  | exact monic_X_pow_add_C _ _ (by decide)
  | apply Monic.add_of_left (monic_X_pow _); simp
  | exact?
def j3:R3:=AdjoinRoot.root q
theorem j3sq:j3^2= -1:=by
  have h:AdjoinRoot.mk q (X^2+1)=0:=AdjoinRoot.mk_self
  simp only [map_add,map_pow,map_one,AdjoinRoot.mk_X] at h
  change j3^2+1=0 at h
  linear_combination h
def red3:GaussianInt →+* R3:=evalGaussian j3 j3sq
theorem linear_zero (a b:ZMod 3) (h:AdjoinRoot.of q a+AdjoinRoot.of q b*j3=0):a=0 ∧ b=0:=by
  let f:Polynomial (ZMod 3):=C a+C b*X
  have hmk:AdjoinRoot.mk q f=0:=by
    unfold f
    simpa only [map_add,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X,j3] using h
  have hd:q∣f:=AdjoinRoot.mk_eq_zero.mp hmk
  have hf:f=0:=by
    by_contra hn
    have hle:q.natDegree≤f.natDegree:=by
      first
      | exact Polynomial.Monic.natDegree_le_of_dvd qmonic hn hd
      | exact natDegree_le_of_dvd hd hn
      | obtain ⟨g,hg⟩:=hd
        have hg0:g≠0:=by intro hz; apply hn; simp [hg,hz]
        have he:f.natDegree=q.natDegree+g.natDegree:=by
          rw [hg]
          first | exact Polynomial.Monic.natDegree_mul' qmonic hg0 | exact?
        omega
    have hle' : f.natDegree≤1:=by
      unfold f
      apply le_trans (natDegree_add_le _ _)
      apply max_le
      · simp
      · apply le_trans (show (C b*(X:Polynomial (ZMod 3))).natDegree≤(C b).natDegree+(X:Polynomial (ZMod 3)).natDegree from natDegree_mul_le)
        simp
    rw [qdegree] at hle
    omega
  constructor
  · have hh:=congrArg (fun z:Polynomial (ZMod 3) => z.coeff 0) hf
    simpa [f] using hh
  · have hh:=congrArg (fun z:Polynomial (ZMod 3) => z.coeff 1) hf
    simpa [f] using hh
theorem red3_zero (z:GaussianInt) (h:red3 z=0):(z.re:ZMod 3)=0 ∧ (z.im:ZMod 3)=0:=by
  have he:AdjoinRoot.of q (z.re:ZMod 3)+AdjoinRoot.of q (z.im:ZMod 3)*j3=0:=by
    rw [red3,evalGaussian_coords] at h
    simpa only [map_intCast] using h
  exact linear_zero _ _ he
theorem red3_three:(3:R3)=0:=by
  have h:=congrArg (AdjoinRoot.of q) (show (3:ZMod 3)=0 by decide)
  simpa only [map_ofNat,map_zero] using h
theorem red3_nontrivial:Nontrivial R3:=by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  have hz:AdjoinRoot.of q (1:ZMod 3)+AdjoinRoot.of q 0*j3=0:=by
    simpa only [map_one,map_zero,zero_mul,add_zero] using h.symm
  exact one_ne_zero (linear_zero 1 0 hz).1
theorem concrete_sign (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod p) (hi:i^2= -1) :
    let c:=chi p r i
    let z:=jacobi c ^ 2-c (-1)*c 3
    (z.re:ZMod 3)=0 ∧ (z.im:ZMod 3)=0:=by
  letI:Nontrivial R3:=red3_nontrivial
  letI:Fact (Nat.Prime 3):=⟨by decide⟩
  dsimp only
  let c:=chi p r i
  let f:ZMod p→R3:=fun x => red3 (c x)
  have hm:∀ x y, f (x*y)=f x*f y:=by intro x y; simp [f,c,chi_mul p r hp hr i hi]
  have hz:f 0=0:=by simp [f,c,chi_zero]
  have ho:f 1=1:=by simp [f,c,chi_one p r hp hr i hi]
  have hc4:∀ x≠0, f x^4=1:=by intro x hx; simp only [f,←map_pow,c,chi_four p r i x hx,map_one]
  have hs1:(∑ x:ZMod p,f x)=0:=by
    have h:=congrArg red3 (chi_sum p r 1 hp hr (by decide) (by decide) i hi)
    simpa only [map_sum,map_zero,pow_one,f,c] using h
  have hs2:(∑ x:ZMod p,f x^2)=0:=by
    have h:=congrArg red3 (chi_sum p r 2 hp hr (by decide) (by decide) i hi)
    simpa only [map_sum,map_zero,map_pow,f,c] using h
  have hp3:(p:ZMod 3)≠0:=by
    intro h
    have hd:3∣p:=(ZMod.natCast_eq_zero_iff p 3).mp h
    have he:3=1 ∨ 3=p:=by
      first | exact (Nat.dvd_prime (Fact.out:p.Prime)).mp hd | exact?
    omega
  have hpu:IsUnit (p:R3):=by
    have h:=(isUnit_iff_ne_zero.mpr hp3).map (AdjoinRoot.of q)
    simpa only [map_natCast] using h
  have h:=gauss_sign_descent (R:=R3) p (by omega) f hm hz ho hc4 hs1 hs2 red3_three hpu
  apply red3_zero
  simp only [map_sub,map_pow,map_mul]
  have hj:red3 (jacobi c)=jacobi f:=by unfold jacobi f; simp only [map_sum,map_mul]
  rw [hj]
  change jacobi f^2-f (-1)*f 3=0
  exact sub_eq_zero.mpr h
end
end N57.N9.N65.N54.N59
open scoped BigOperators
namespace N57.N9.N16.N54.N66
open N57.N9.N47.N68 N57.N9.N51.N14
noncomputable section
theorem symmetric_sum {R:Type*} [CommRing R] (p h:ℕ) [Fact p.Prime]
    (hh:p=2*h+1) (f:ZMod p→R) (hf:∀ x, f (-x)=f x) :
    (∑ x:ZMod p,f x)=f 0+2*∑ j ∈ Finset.range h,f ((j+1:ℕ):ZMod p):=by
  letI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
  let e:ZMod p ≃ Fin p :=
    { toFun:=fun x => ⟨x.val,ZMod.val_lt x⟩
      invFun:=fun x => (x.val:ZMod p)
      left_inv:=fun x => ZMod.natCast_zmod_val x
      right_inv:=by
        intro x
        apply Fin.ext
        change ((x.val:ℕ):ZMod p).val=x.val
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt] }
  have hsum:(∑ x:ZMod p,f x)=∑ j ∈ Finset.range p,f (j:ZMod p):=by
    calc
      _ = ∑ j:Fin p,f (j.val:ZMod p):=by
        calc
          _ = ∑ x:ZMod p, f ((e x).val:ZMod p):=by
            apply Finset.sum_congr rfl
            intro x hx
            change f x=f (x.val:ZMod p)
            rw [ZMod.natCast_zmod_val]
          _ = _:=Equiv.sum_comp e (fun j:Fin p => f (j.val:ZMod p))
      _ = _:=by
        exact Fin.sum_univ_eq_sum_range (fun j:ℕ => f (j:ZMod p)) p
  have htail:(∑ j ∈ Finset.range h,f (((h+1)+j:ℕ):ZMod p))=∑ j ∈ Finset.range h,f ((j+1:ℕ):ZMod p):=by
    rw [←Finset.sum_range_reflect (fun j:ℕ => f (((h+1)+j:ℕ):ZMod p)) h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he:h+1+(h-1-j)+(j+1)=p:=by omega
    have hc:=congrArg (fun n:ℕ => (n:ZMod p)) he
    push_cast at hc
    rw [ZMod.natCast_self] at hc
    have hn:((h+1+(h-1-j):ℕ):ZMod p) = -((j+1:ℕ):ZMod p):=by
      push_cast
      linear_combination hc
    rw [hn,hf]
  have hR:Finset.range p=Finset.range ((h+1)+h):=congrArg Finset.range (by omega:p=(h+1)+h)
  rw [hsum,hR,Finset.sum_range_add,htail]
  have hhead:(∑ j ∈ Finset.range (h+1),f (j:ZMod p))=f 0+∑ j ∈ Finset.range h,f ((j+1:ℕ):ZMod p):=by
    rw [show h+1=1+h by omega,Finset.sum_range_add]
    simp only [Finset.sum_range_one,Nat.cast_zero,Nat.add_comm 1]
  rw [hhead]
  ring
theorem jacobi_parity (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod p) (hi:i^2= -1) :
    (jacobi (chi p r i)).re%2=1 ∧ (jacobi (chi p r i)).im%2=0:=by
  let c:=chi p r i
  let z:ZMod p:=(2:ZMod p)⁻¹
  have h2:(2:ZMod p)≠0:=by
    intro h; have:=Nat.le_of_dvd (by decide:0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
  have hz:2*z=1:=mul_inv_cancel₀ h2
  have hz0:z≠0:=by intro he; rw [he,mul_zero] at hz; exact zero_ne_one hz
  let f:ZMod p→GaussianInt:=fun x => c (x+z)*c (1-(x+z))
  have hf (x:ZMod p):f (-x)=f x:=by
    dsimp [f]
    have h1 : -x+z=1-(x+z):=by linear_combination hz
    have h2:1-(-x+z)=x+z:=by linear_combination -hz
    rw [h2,h1,mul_comm]
  have hs:jacobi c=∑ x:ZMod p,f x:=by
    unfold jacobi
    symm
    simpa only [f,sub_neg_eq_add] using sum_translate (fun x => c x*c (1-x)) (-z)
  have h0:f 0=c z^2:=by
    dsimp [f]; rw [zero_add,show 1-z=z by linear_combination -hz,pow_two]
  have he:c z^2=1 ∨ c z^2= -1:=by
    have hc:=chi_four p r i z hz0
    have hh:(c z^2-1)*(c z^2+1)=0:=by linear_combination hc
    rcases mul_eq_zero.mp hh with h|h
    · left; linear_combination h
    · right; linear_combination h
  change (jacobi c).re%2=1 ∧ (jacobi c).im%2=0
  rw [hs,symmetric_sum p (2*r) (by omega) f hf,h0]
  let T:GaussianInt := ∑ j ∈ Finset.range (2*r),f ((j+1:ℕ):ZMod p)
  change ((c z^2+2*T:GaussianInt).re%2=1) ∧ ((c z^2+2*T:GaussianInt).im%2=0)
  rcases he with h|h
  · rw [h]
    first
    | change (1+(2*T.re+(-1)*(0*T.im)))%2=1 ∧ (0+(2*T.im+0*T.re))%2=0
      omega
    | simp <;> omega
  · rw [h]
    first
    | change (-1+(2*T.re+(-1)*(0*T.im)))%2=1 ∧ (0+(2*T.im+0*T.re))%2=0
      omega
    | simp <;> omega
end
end N57.N9.N16.N54.N66
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N9.N70.N42
open N57.N21.N31 N57.N35 N57.N69.N41
noncomputable section
theorem dvd_shift (p n:ℕ):p ∣ n+p ↔ p ∣ n:=by
  constructor
  · intro h
    obtain ⟨a,ha⟩:=h
    cases a with
    | zero =>
      have hn:n=0:=by simp at ha; omega
      simp [hn]
    | succ a => exact ⟨a,by rw [Nat.mul_succ] at ha; omega⟩
  · intro h; exact dvd_add h (dvd_refl p)
theorem reduce_unitFactor_shift (p n:ℕ) [Fact p.Prime] :
    reduceP p (unitFactor p (n+p))=reduceP p (unitFactor p n):=by
  rw [unitFactor_shift]
  simp [map_mul,map_add,map_natCast,ZMod.natCast_self]
theorem reduce_unitRecip_shift (p n:ℕ) [Fact p.Prime] :
    reduceP p (unitRecip p (n+p))=reduceP p (unitRecip p n):=by
  by_cases hd:p ∣ n
  · simp [unitRecip,dvd_shift,hd]
  · have h1:IsUnit (n:ZMod (p^2)):=by simpa [unitFactor,hd] using unitFactor_unit p n
    have h2:IsUnit ((n+p:ℕ):ZMod (p^2)):=by simpa [unitFactor,dvd_shift,hd] using unitFactor_unit p (n+p)
    simp only [unitRecip,dvd_shift,hd,if_false]
    rw [reduce_inv p _ h2,reduce_inv p _ h1]
    simp [map_natCast]
theorem window_sum {R:Type*} [AddCommMonoid R] (f:ℕ → R) (n l:ℕ) :
    (∑ j ∈ Finset.range (l+1), f (n+1+j))+f n =
      (∑ j ∈ Finset.range (l+1), f (n+j))+f (n+l+1):=by
  rw [Finset.sum_range_succ (f:=fun j => f (n+1+j)),Finset.sum_range_succ' (f:=fun j => f (n+j))]
  simp only [Nat.add_zero,show n+1+l=n+l+1 by omega]
  have he:(∑ j ∈ Finset.range l,f (n+1+j))=(∑ j ∈ Finset.range l,f (n+(j+1))):=by
    apply Finset.sum_congr rfl; intro j hj; congr 1; omega
  rw [he]; ac_rfl
theorem window_prod {R:Type*} [CommMonoid R] (f:ℕ → R) (n l:ℕ) :
    (∏ j ∈ Finset.range (l+1), f (n+1+j))*f n =
      (∏ j ∈ Finset.range (l+1), f (n+j))*f (n+l+1):=by
  rw [Finset.prod_range_succ (f:=fun j => f (n+1+j)),Finset.prod_range_succ' (f:=fun j => f (n+j))]
  simp only [Nat.add_zero,show n+1+l=n+l+1 by omega]
  have he:(∏ j ∈ Finset.range l,f (n+1+j))=(∏ j ∈ Finset.range l,f (n+(j+1))):=by
    apply Finset.prod_congr rfl; intro j hj; congr 1; omega
  rw [he]; ac_rfl
theorem recip_window_zero (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (∑ j ∈ Finset.range p,unitRecip p (n+j))=0:=by
  simp only [map_sum]
  induction n with
  | zero =>
    simp only [Nat.zero_add]
    rw [show Finset.range p=Finset.range (2*h+1) from congrArg Finset.range hh.symm,Finset.sum_range_succ']
    simp only [unitRecip,dvd_zero,if_true,map_zero,add_zero,zero_add]
    have he:(∑ j ∈ Finset.range (2*h),reduceP p (if p ∣ j+1 then 0 else ((j+1:ℕ):ZMod (p^2))⁻¹))=N57.N37.harmonic p (2*h):=by
      unfold N57.N37.harmonic
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j+1<p:=by have:=Finset.mem_range.mp hj; omega
      have hn:¬p ∣ j+1:=fun hd => by have:=Nat.le_of_dvd (show 0<j+1 by omega) hd; omega
      rw [if_neg hn,reduce_inv p _ (small_square_unit p _ hj' (by omega)),map_natCast]
    rw [he]
    exact N57.N37.harmonic_full_zero p h hh hp
  | succ n ih =>
    have he:=window_sum (fun j => reduceP p (unitRecip p j)) n (2*h)
    rw [show n+2*h+1=n+p by omega,hh,reduce_unitRecip_shift p n,ih,zero_add] at he
    exact add_right_cancel (he.trans (zero_add _).symm)
theorem block_reduce_base (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (block p 0 p)=-1:=by
  unfold block
  simp only [map_prod,Nat.zero_add]
  rw [show Finset.range p=Finset.range (2*h+1) from congrArg Finset.range hh.symm,Finset.prod_range_succ']
  simp only [unitFactor,dvd_zero,if_true,map_one,mul_one,one_mul]
  have he:(∏ j ∈ Finset.range (2*h), reduceP p (if p ∣ j+1 then 1 else ((j+1:ℕ):ZMod (p^2)))) = ((2*h).factorial:ZMod p):=by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j+1<p:=by have:=Finset.mem_range.mp hj; omega
    have hn:¬p ∣ j+1:=fun hd => by have:=Nat.le_of_dvd (show 0<j+1 by omega) hd; omega
    rw [if_neg hn,map_natCast]
  rw [he,show 2*h=p-1 by omega]
  exact ZMod.wilsons_lemma p
theorem block_reduce (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (block p n p)=-1:=by
  induction n with
  | zero => exact block_reduce_base p h hp hh
  | succ n ih =>
    have he:=window_prod (fun j => reduceP p (unitFactor p j)) n (2*h)
    rw [show n+2*h+1=n+p by omega,hh,reduce_unitFactor_shift p n] at he
    have he' : reduceP p (block p (n+1) p)*reduceP p (unitFactor p n)=reduceP p (block p n p)*reduceP p (unitFactor p n):=by
      simpa [block,map_prod] using he
    have hu:reduceP p (unitFactor p n) ≠ 0:=((unitFactor_unit p n).map (reduceP p)).ne_zero
    exact (mul_right_cancel₀ hu he').trans ih
theorem gammaNat_add (p n l:ℕ) :
    gammaNat p (n+l)=(-1:ZMod (p^2))^l*gammaNat p n*block p n l:=by
  induction l with
  | zero => simp [block]
  | succ l ih =>
    rw [show n+(l+1)=n+l+1 by omega,gammaNat_step,ih]
    unfold block
    simp only [Finset.prod_range_succ,pow_succ (-1:ZMod (p^2)) l]
    ring
def gammaBlock (p n:ℕ):ZMod (p^2) := -block p n p
theorem gammaBlock_reduce (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    reduceP p (gammaBlock p n)=1:=by rw [gammaBlock,map_neg,block_reduce p h n hp hh,neg_neg]
theorem gammaBlock_period (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaBlock p (n+p)=gammaBlock p n:=by
  unfold gammaBlock
  rw [block_period_of_harmonic p n p (recip_window_zero p h n hp hh)]
theorem gammaNat_shift (p h n:ℕ) [Fact p.Prime] (hh:2*h+1=p) :
    gammaNat p (n+p)=gammaNat p n*gammaBlock p n:=by
  rw [gammaNat_add]
  have hs:(-1:ZMod (p^2))^p = -1:=by
    calc
      _ = (-1:ZMod (p^2))^(2*h+1):=congrArg (fun t:ℕ => (-1:ZMod (p^2))^t) hh.symm
      _ = _:=by rw [pow_add,pow_mul]; norm_num
  rw [hs]; unfold gammaBlock; ring
theorem gammaNat_iter (p h n t:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p*t)=gammaNat p n*(gammaBlock p n)^t:=by
  have hb (t:ℕ):gammaBlock p (n+p*t)=gammaBlock p n:=by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,gammaBlock_period p h _ hp hh,ih]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,gammaNat_shift p h _ hh,ih,hb t,pow_succ (gammaBlock p n) t]
    ring
theorem nilpotent_pow' {R:Type*} [CommRing R] (x:R) (hx:x^2=0) (t:ℕ) :
    (1+x)^t=1+(t:R)*x:=by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ,ih]; push_cast; linear_combination (t:R)*hx
theorem gammaNat_linear (p h n t:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p*t)=gammaNat p n*(1+(t:ZMod (p^2))*(gammaBlock p n-1)):=by
  have hz:reduceP p (gammaBlock p n-1)=0:=by rw [map_sub,gammaBlock_reduce p h n hp hh,map_one,sub_self]
  obtain ⟨z,hz'⟩:=N57.N37.kernel_factor p _ hz
  have hnil:(gammaBlock p n-1)^2=0:=by rw [hz',mul_pow,p_square_zero,zero_mul]
  rw [gammaNat_iter p h n t hp hh]
  have he:=nilpotent_pow' (gammaBlock p n-1) hnil t
  rw [show 1+(gammaBlock p n-1)=gammaBlock p n by ring] at he
  rw [he]
theorem gammaNat_period (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p (n+p^2)=gammaNat p n:=by
  rw [show n+p^2=n+p*p by rw [pow_two],gammaNat_linear p h n p hp hh]
  have hz:reduceP p (gammaBlock p n-1)=0:=by rw [map_sub,gammaBlock_reduce p h n hp hh,map_one,sub_self]
  rw [kernel_annihilate p _ hz,add_zero,mul_one]
end
end N57.N9.N70.N42
namespace N57.N9.N70.N44
open N57.N21.N31 N57.N69.N41 N57.N9.N70.N42
noncomputable section
def reflSign (p:ℕ):ℕ → ZMod (p^2)
  | 0 => -1
  | n+1 => reflSign p n*(if p ∣ n then 1 else -1)
theorem mirror_unit (p n:ℕ) [Fact p.Prime] (hn:n ≤ p^2) :
    unitFactor p (p^2-n)=(if p ∣ n then 1 else -1)*unitFactor p n:=by
  have ha:(p^2-n:ℕ)+n=p^2:=by omega
  have hb:=congrArg (fun x:ℕ => (x:ZMod (p^2))) ha
  push_cast at hb
  rw [p_square_zero] at hb
  have hc:=congrArg (fun x:ℕ => (x:ZMod p)) ha
  push_cast at hc
  simp at hc
  have hd:p ∣ p^2-n ↔ p ∣ n:=by
    rw [←ZMod.natCast_eq_zero_iff (p^2-n) p,←ZMod.natCast_eq_zero_iff n p]
    constructor <;> intro hz <;> rw [hz] at hc <;> simpa using hc
  by_cases h:p ∣ n
  · simp [unitFactor,h,hd]
  · simp only [unitFactor,hd,h,if_false,neg_one_mul]
    linear_combination hb
theorem gamma_reflection_nat (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (hn:n ≤ p^2+1):gammaNat p n*gammaNat p (p^2+1-n)=reflSign p n:=by
  induction n with
  | zero =>
    rw [show p^2+1-0=1+p^2 by omega,gammaNat_period p h 1 hp hh]
    simp [gammaNat,unitFactor,reflSign]
  | succ n ih =>
    have hn' : n ≤ p^2:=by omega
    have hrec:=ih (by omega)
    have hr:p^2+1-n=(p^2-n)+1:=by omega
    rw [hr,gammaNat_step,mirror_unit p n hn'] at hrec
    rw [gammaNat_step,show p^2+1-(n+1)=p^2-n by omega,reflSign]
    have hs:(if p ∣ n then (1:ZMod (p^2)) else -1)^2=1:=by split <;> ring
    calc
      _ = (gammaNat p n*(-gammaNat p (p^2-n)*((if p ∣ n then 1 else -1)*unitFactor p n)))*(if p ∣ n then 1 else -1):=by
        linear_combination (gammaNat p n*gammaNat p (p^2-n)*unitFactor p n)*hs
      _ = _:=by rw [hrec]
theorem reflSign_small (p n:ℕ) (hp:0<p) (hn:0<n) (hl:n ≤ p) :
    reflSign p n=(-1:ZMod (p^2))^n:=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz:n=0
    · subst n; simp [reflSign]
    · have hd:¬p ∣ n:=fun hd => by have:=Nat.le_of_dvd (by omega:0<n) hd; omega
      rw [reflSign,if_neg hd,ih (by omega) (by omega)]
      exact (pow_succ (-1:ZMod (p^2)) n).symm
end
end N57.N9.N70.N44
namespace N57.N9.N70.N45
open N57.N21.N31 N57.N69.N41 N57.N9.N70.N42 N57.N9.N70.N44
noncomputable section
def gammaR (p:ℕ) (x:ZMod (p^2)):ZMod (p^2):=gammaNat p x.val
def unitR (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)):ZMod (p^2) :=
  if reduceP p x = 0 then 1 else x
theorem gammaNat_mod (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaNat p n=gammaNat p (n%(p^2)):=by
  have ht (t:ℕ):gammaNat p (n%(p^2)+p^2*t)=gammaNat p (n%(p^2)):=by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show n%(p^2)+p^2*(t+1)=n%(p^2)+p^2*t+p^2 by ring,gammaNat_period p h _ hp hh,ih]
  calc
    _ = gammaNat p (n%(p^2)+p^2*(n/(p^2))):=by rw [Nat.mod_add_div]
    _ = _:=ht _
theorem gammaR_nat (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaR p (n:ZMod (p^2))=gammaNat p n:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  unfold gammaR
  rw [ZMod.val_natCast]
  exact (gammaNat_mod p h n hp hh).symm
theorem gammaR_unit (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)):IsUnit (gammaR p x) :=
  gammaNat_unit p x.val
theorem unitR_nat (p n:ℕ) [Fact p.Prime]:unitR p (n:ZMod (p^2))=unitFactor p n:=by
  unfold unitR unitFactor
  have hz:reduceP p (n:ZMod (p^2))=0 ↔ p ∣ n:=by
    simpa only [map_natCast] using (ZMod.natCast_eq_zero_iff n p)
  by_cases hd:p ∣ n
  · rw [if_pos (hz.mpr hd),if_pos hd]
  · rw [if_neg (fun h => hd (hz.mp h)),if_neg hd]
theorem gammaR_step (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaR p (x+1)=-gammaR p x*unitR p x:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hx:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  calc
    _ = gammaR p ((x.val+1:ℕ):ZMod (p^2)):=by rw [Nat.cast_add,Nat.cast_one,hx]
    _ = gammaNat p (x.val+1):=gammaR_nat p h _ hp hh
    _ = -gammaNat p x.val*unitFactor p x.val:=gammaNat_step p _
    _ = _:=by rw [←gammaR_nat p h x.val hp hh,←unitR_nat p x.val,hx]
theorem reflSign_period (p h n:ℕ) (hp:3 < p) (hh:2*h+1=p):reflSign p (n+p)=reflSign p n:=by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [reflSign_small p p (by omega) (by omega) (le_refl p),reflSign]
    calc
      (-1:ZMod (p^2))^p = (-1:ZMod (p^2))^(2*h+1):=congrArg (fun z:ℕ => (-1:ZMod (p^2))^z) hh.symm
      _ = -1:=by
        rw [pow_succ (-1:ZMod (p^2)) (2*h),pow_mul (-1:ZMod (p^2)) 2 h]
        simp
  | succ n ih =>
    have he:p ∣ n+p ↔ p ∣ n:=by
      constructor
      · rintro ⟨a,ha⟩
        cases a with
        | zero => simp at ha; omega
        | succ a => refine ⟨a,?_⟩; rw [Nat.mul_succ] at ha; omega
      · intro hd; exact dvd_add hd (dvd_refl p)
    rw [show n+1+p=(n+p)+1 by omega,reflSign,reflSign,ih]
    by_cases hd:p ∣ n
    · rw [if_pos (he.mpr hd),if_pos hd]
    · rw [if_neg (fun h => hd (he.mp h)),if_neg hd]
theorem reflSign_mod (p h n:ℕ) (hp:3 < p) (hh:2*h+1=p):reflSign p n=reflSign p (n%p):=by
  have ht (t:ℕ):reflSign p (n%p+p*t)=reflSign p (n%p):=by
    induction t with
    | zero => simp
    | succ t ih => rw [show n%p+p*(t+1)=n%p+p*t+p by ring,reflSign_period p h _ hp hh,ih]
  calc
    _ = reflSign p (n%p+p*(n/p)):=by rw [Nat.mod_add_div]
    _ = _:=ht _
theorem gammaR_reflection (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaR p x*gammaR p (1-x)=reflSign p (x.val%p):=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hn:x.val<p^2:=ZMod.val_lt x
  have hx:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have hy:((p^2+1-x.val:ℕ):ZMod (p^2))=1-x:=by
    rw [Nat.cast_sub (by omega:x.val ≤ p^2+1),Nat.cast_add,Nat.cast_one,Nat.cast_pow,p_square_zero,zero_add,hx]
  rw [←hy,gammaR_nat p h _ hp hh]
  unfold gammaR
  rw [gamma_reflection_nat p h _ hp hh (by omega),reflSign_mod p h _ hp hh]
end
end N57.N9.N70.N45
namespace N57.N9.N70.N45
open N57.N21.N31 N57.N69.N41 N57.N9.N70.N42 N57.N9.N70.N44
noncomputable section
def third (p:ℕ):ZMod (p^2):=(3:ZMod (p^2))⁻¹
def gammaTriple (p:ℕ) (x:ZMod (p^2)):ZMod (p^2) :=
  gammaR p (x*third p)*gammaR p ((x+1)*third p)*gammaR p ((x+2)*third p)
def gammaTriplication (p:ℕ) (x:ZMod (p^2)):ZMod (p^2):=gammaTriple p x*(gammaR p x)⁻¹
theorem third_mul (p:ℕ) [Fact p.Prime] (hp:3 < p):3*third p=1:=by
  unfold third
  apply ZMod.mul_inv_of_unit
  simpa using small_square_unit p 3 hp (by decide)
theorem unitR_third (p:ℕ) [Fact p.Prime] (hp:3 < p) (x:ZMod (p^2)) :
    unitR p (x*third p)=unitR p x*(if reduceP p x=0 then 1 else third p):=by
  have ht:=congrArg (reduceP p) (third_mul p hp)
  simp only [map_mul,map_one] at ht
  have hn:reduceP p (third p)≠0:=by intro hz; rw [hz,mul_zero] at ht; exact zero_ne_one ht
  have he:reduceP p (x*third p)=0 ↔ reduceP p x=0:=by
    rw [map_mul,mul_eq_zero]; simp [hn]
  unfold unitR
  by_cases hx:reduceP p x=0
  · simp only [if_pos (he.mpr hx),if_pos hx,mul_one]
  · simp only [if_neg (fun h => hx (he.mp h)),if_neg hx]
theorem gammaTriple_step (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaTriple p (x+1)=-gammaTriple p x*unitR p (x*third p):=by
  have ht:=third_mul p hp
  have he:(x+1+2)*third p=x*third p+1:=by linear_combination ht
  unfold gammaTriple
  rw [he, gammaR_step p h hp hh (x*third p)]
  have ha:x+1+1=x+2:=by ring
  rw [ha]
  ring
theorem gammaTriplication_step (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    gammaTriplication p (x+1)=gammaTriplication p x*(if reduceP p x=0 then 1 else third p):=by
  let c:ZMod (p^2):=if reduceP p x=0 then 1 else third p
  have hu:=ZMod.mul_inv_of_unit _ (gammaR_unit p (x+1))
  have hv:=ZMod.mul_inv_of_unit _ (gammaR_unit p x)
  have hT:gammaTriple p (x+1)=-gammaTriple p x*(unitR p x*c):=by
    rw [gammaTriple_step p h hp hh,unitR_third p hp] <;> rfl
  change gammaTriplication p (x+1)=gammaTriplication p x*c
  unfold gammaTriplication
  calc
    _ = gammaTriple p (x+1)*(gammaR p (x+1))⁻¹*(gammaR p x*(gammaR p x)⁻¹):=by rw [hv,mul_one]
    _ = gammaTriple p x*(gammaR p x)⁻¹*c*(gammaR p (x+1)*(gammaR p (x+1))⁻¹):=by
      calc
        _ = (-gammaTriple p x*(unitR p x*c))*(gammaR p (x+1))⁻¹*(gammaR p x*(gammaR p x)⁻¹):=by rw [hT]
        _ = gammaTriple p x*(gammaR p x)⁻¹*c*((-gammaR p x*unitR p x)*(gammaR p (x+1))⁻¹):=by ring
        _ = _:=by rw [←gammaR_step p h hp hh x]
    _ = _:=by rw [hu,mul_one]
def unitCount (p:ℕ):ℕ → ℕ
  | 0 => 0
  | n+1 => unitCount p n + (if p ∣ n then 0 else 1)
theorem gammaTriplication_nat (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) :
    gammaTriplication p (n:ZMod (p^2))=gammaTriplication p 0*third p^(unitCount p n):=by
  induction n with
  | zero => simp [unitCount]
  | succ n ih =>
    rw [Nat.cast_succ,gammaTriplication_step p h hp hh,ih,unitCount]
    have hz:reduceP p (n:ZMod (p^2))=0 ↔ p ∣ n:=by
      simpa only [map_natCast] using (ZMod.natCast_eq_zero_iff n p)
    by_cases hd:p ∣ n
    · rw [if_pos (hz.mpr hd),if_pos hd] <;> simp
    · simp only [if_neg (fun h => hd (hz.mp h)),if_neg hd,pow_succ (third p) (unitCount p n)] <;> ring
end
end N57.N9.N70.N45
namespace N57.N9.N70.N50.N67
open N57.N21.N31 N57.N37 N57.N69.N41 N57.N9.N70.N42 N57.N9.N70.N45
noncomputable section
def gammaDelta (p:ℕ) (x:ZMod (p^2)):ZMod (p^2):=gammaBlock p x.val-1
theorem gammaDelta_reduce (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x:ZMod (p^2)) :
    reduceP p (gammaDelta p x)=0:=by rw [gammaDelta,map_sub,gammaBlock_reduce p h _ hp hh,map_one,sub_self]
theorem gammaR_linear (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x t:ZMod (p^2)) :
    gammaR p (x+(p:ZMod (p^2))*t)=gammaR p x*(1+t*gammaDelta p x):=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hx:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have ht:(t.val:ZMod (p^2))=t:=ZMod.natCast_zmod_val t
  have he:((x.val+p*t.val:ℕ):ZMod (p^2))=x+(p:ZMod (p^2))*t:=by push_cast; rw [hx,ht]
  rw [←he,gammaR_nat p h _ hp hh,gammaNat_linear p h _ _ hp hh,ht]
  rfl
theorem gammaR_inv_linear (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p) (x t:ZMod (p^2)) :
    (gammaR p (x+(p:ZMod (p^2))*t))⁻¹=(gammaR p x)⁻¹*(1-t*gammaDelta p x):=by
  let b:=gammaDelta p x
  have hb:b*b=0:=kernel_mul_zero p b b (gammaDelta_reduce p h hp hh x) (gammaDelta_reduce p h hp hh x)
  have hu:=ZMod.mul_inv_of_unit _ (gammaR_unit p x)
  have hv:=ZMod.mul_inv_of_unit _ (gammaR_unit p (x+(p:ZMod (p^2))*t))
  have hm:gammaR p (x+(p:ZMod (p^2))*t)*((gammaR p x)⁻¹*(1-t*b))=1:=by
    rw [gammaR_linear p h hp hh]
    change gammaR p x*(1+t*b)*((gammaR p x)⁻¹*(1-t*b))=1
    calc
      _ = (gammaR p x*(gammaR p x)⁻¹)*(1-t^2*(b*b)):=by ring
      _ = 1:=by rw [hu,hb,mul_zero,sub_zero,mul_one]
  calc
    _ = (gammaR p (x+(p:ZMod (p^2))*t))⁻¹*1:=by ring
    _ = (gammaR p (x+(p:ZMod (p^2))*t))⁻¹*(gammaR p (x+(p:ZMod (p^2))*t)*((gammaR p x)⁻¹*(1-t*b))):=by rw [hm]
    _ = (gammaR p (x+(p:ZMod (p^2))*t)*(gammaR p (x+(p:ZMod (p^2))*t))⁻¹)*((gammaR p x)⁻¹*(1-t*b)):=by ring
    _ = _:=by rw [hv,one_mul]
theorem kernel_product (p:ℕ) [Fact p.Prime] (b:ℕ → ZMod (p^2)) (hb:∀ j, reduceP p (b j)=0)
    (t:ZMod (p^2)) (n:ℕ) :
    (∏ j ∈ Finset.range n, (1+t*b j))=1+t*∑ j ∈ Finset.range n,b j:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,Finset.sum_range_succ]
    have hz:reduceP p (∑ j ∈ Finset.range n,b j)=0:=by simp [map_sum,hb]
    have hnil:=kernel_mul_zero p _ _ hz (hb n)
    linear_combination t^2*hnil
def gammaFactor (p:ℕ) (inv:Bool) (x:ZMod (p^2)):ZMod (p^2):=if inv then (gammaR p x)⁻¹ else gammaR p x
def factorDelta (p:ℕ) (inv:Bool) (x:ZMod (p^2)):ZMod (p^2):=if inv then -gammaDelta p x else gammaDelta p x
theorem gammaFactor_linear (p h:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (inv:Bool) (x t:ZMod (p^2)) :
    gammaFactor p inv (x+(p:ZMod (p^2))*t)=gammaFactor p inv x*(1+t*factorDelta p inv x):=by
  cases inv <;> simp only [gammaFactor,factorDelta,Bool.false_eq_true,if_false,if_true]
  · exact gammaR_linear p h hp hh x t
  · rw [gammaR_inv_linear p h hp hh]; ring
def gammaRatio (p n:ℕ) (inv:ℕ → Bool) (x a:ℕ → ZMod (p^2)) (t:ZMod (p^2)):ZMod (p^2) :=
    ∏ j ∈ Finset.range n, gammaFactor p (inv j) (x j+(p:ZMod (p^2))*(t*a j))
theorem gammaRatio_linear (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (inv:ℕ → Bool) (x a:ℕ → ZMod (p^2)) (t:ZMod (p^2)) :
    gammaRatio p n inv x a t=gammaRatio p n inv x a 0*(1+t*∑ j ∈ Finset.range n, a j*factorDelta p (inv j) (x j)):=by
  let b:ℕ → ZMod (p^2):=fun j => a j*factorDelta p (inv j) (x j)
  have hb (j:ℕ):reduceP p (b j)=0:=by
    unfold b factorDelta
    cases inv j <;> simp [map_mul,map_neg,gammaDelta_reduce p h hp hh]
  have he:∀ j:ℕ, gammaFactor p (inv j) (x j+(p:ZMod (p^2))*(t*a j))=
      gammaFactor p (inv j) (x j)*(1+t*b j):=by
    intro j; rw [gammaFactor_linear p h hp hh]; dsimp [b]; ring
  unfold gammaRatio
  simp_rw [he]
  rw [Finset.prod_mul_distrib,kernel_product p b hb]
  simp [b]
theorem gammaRatio_interpolation (p h n:ℕ) [Fact p.Prime] (hp:3 < p) (hh:2*h+1=p)
    (inv:ℕ → Bool) (x a:ℕ → ZMod (p^2)) (t u:ZMod (p^2)) (htu:3*t=2*u) :
    3*gammaRatio p n inv x a t-2*gammaRatio p n inv x a u=gammaRatio p n inv x a 0:=by
  rw [gammaRatio_linear p h n hp hh inv x a t,gammaRatio_linear p h n hp hh inv x a u]
  linear_combination gammaRatio p n inv x a 0*(∑ j ∈ Finset.range n,a j*factorDelta p (inv j) (x j))*htu
end
end N57.N9.N70.N50.N67
namespace N57.N9.N70.N51.N19
open N57.N21.N31 N57.N37 N57.N38 N57.N69.N41 N57.N9.N70.N42 N57.N9.N70.N45 N57.N9.N70.N50.N67
noncomputable section
theorem Hstep (p n:ℕ):Hsq p (n+1)=Hsq p n+((n+1:ℕ):ZMod (p^2))⁻¹:=by
  unfold Hsq; rw [Finset.sum_range_succ]
theorem hstep (p n:ℕ):N57.N37.harmonic p (n+1)=N57.N37.harmonic p n+((n+1:ℕ):ZMod p)⁻¹:=by
  unfold N57.N37.harmonic; rw [Finset.sum_range_succ]
theorem harmonic_reflect (p h n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hn:n≤p-1) :
    N57.N37.harmonic p (p-1-n)=N57.N37.harmonic p n:=by
  induction n with
  | zero => simpa [N57.N37.harmonic,show p-1=2*h by omega] using harmonic_full_zero p h hh hp
  | succ n ih =>
    have ht:=ih (by omega)
    have he:p-1-n=(p-1-(n+1))+1:=by omega
    have hc:((p-1-n:ℕ):ZMod p)=-((n+1:ℕ):ZMod p):=by
      have he' := congrArg (fun k:ℕ => (k:ZMod p)) (show p-1-n+(n+1)=p by omega)
      push_cast at he' ⊢; rw [ZMod.natCast_self] at he'; linear_combination he'
    rw [he,hstep,←he,hc,inv_neg] at ht
    rw [hstep]
    linear_combination ht
theorem gammaBlock_step_unit (p h n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hn:0<n) (hlt:n<p) :
    gammaBlock p (n+1)-gammaBlock p n=(p:ZMod (p^2))*(n:ZMod (p^2))⁻¹:=by
  have hd:¬p∣n:=fun hd => by have:=Nat.le_of_dvd hn hd; omega
  have he:=window_prod (unitFactor p) n (2*h)
  rw [show n+2*h+1=n+p by omega,show 2*h+1=p by omega] at he
  have he' : gammaBlock p (n+1)*unitFactor p n=gammaBlock p n*unitFactor p (n+p):=by
    unfold gammaBlock block; simpa only [neg_mul] using congrArg Neg.neg he
  have hd' : ¬p∣n+p:=fun h => hd ((dvd_shift p n).mp h)
  simp only [unitFactor,if_neg hd,if_neg hd',Nat.cast_add] at he'
  have hu:=ZMod.mul_inv_of_unit (n:ZMod (p^2)) (small_square_unit p n hlt hn)
  have hz:(p:ZMod (p^2))*(gammaBlock p n-1)=0:=kernel_annihilate p _ (by rw [map_sub,gammaBlock_reduce p h n hp hh,map_one,sub_self])
  linear_combination (n:ZMod (p^2))⁻¹*he' + (n:ZMod (p^2))⁻¹*hz - (gammaBlock p (n+1)-gammaBlock p n)*hu
theorem gammaBlock_H (p h n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hn:n<p) :
    gammaBlock p (n+1)-gammaBlock p 1=(p:ZMod (p^2))*Hsq p n:=by
  induction n with
  | zero => simp [Hsq]
  | succ n ih =>
    have ha:=ih (by omega)
    have hb:=gammaBlock_step_unit p h (n+1) hp hh (by omega) hn
    rw [Hstep]
    linear_combination ha+hb
theorem gammaBlock_difference (p h m n:ℕ) [Fact p.Prime] (hp:3<p) (hh:2*h+1=p) (hm:m<p) (hn:n<p) :
    gammaBlock p (m+1)-gammaBlock p (n+1)=(p:ZMod (p^2))*(Hsq p m-Hsq p n):=by
  linear_combination gammaBlock_H p h m hp hh hm - gammaBlock_H p h n hp hh hn
theorem gammaNat_factorial (p n:ℕ) (hp:0<p) (hn:n<p) :
    gammaNat p (n+1)=(-1:ZMod (p^2))^(n+1)*(n.factorial:ZMod (p^2)):=by
  induction n with
  | zero => simp [gammaNat,unitFactor]
  | succ n ih =>
    have hd:¬p∣n+1:=fun hd => by have:=Nat.le_of_dvd (by omega:0<n+1) hd; omega
    rw [gammaNat_step,ih (by omega),unitFactor,if_neg hd,Nat.factorial_succ,Nat.cast_mul,pow_succ (-1:ZMod (p^2)) (n+1)]
    ring
theorem weighted_H (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) :
    (p:ZMod (p^2))*(2*(Hsq p (3*r-1)-Hsq p (2*r-1))+(Hsq p (3*r-1)-Hsq p (r-1)))=
    (p:ZMod (p^2))*(2*(Hsq p r-Hsq p (2*r))-4):=by
  apply sub_eq_zero.mp
  have he:reduceP p (2*(Hsq p (3*r-1)-Hsq p (2*r-1))+(Hsq p (3*r-1)-Hsq p (r-1))-(2*(Hsq p r-Hsq p (2*r))-4))=0:=by
    simp only [map_sub,map_add,map_mul,map_ofNat,reduce_Hsq p (3*r-1) (by omega),reduce_Hsq p (2*r-1) (by omega),reduce_Hsq p (r-1) (by omega),reduce_Hsq p r (by omega),reduce_Hsq p (2*r) (by omega)]
    have hc:=harmonic_reflect p (2*r) r (by omega) (by omega) (by omega)
    rw [show p-1-r=3*r by omega] at hc
    have h1:=hstep p (r-1)
    have h2:=hstep p (2*r-1)
    have h3:=hstep p (3*r-1)
    rw [show r-1+1=r by omega] at h1
    rw [show 2*r-1+1=2*r by omega] at h2
    rw [show 3*r-1+1=3*r by omega] at h3
    have hcast:(4:ZMod p)*(r:ZMod p)=-1:=by
      have ht:=congrArg (fun n:ℕ => (n:ZMod p)) hp
      push_cast at ht; rw [ZMod.natCast_self] at ht; linear_combination -ht
    have hu (k:ℕ) (hk:0<k) (hl:k<p):(k:ZMod p)≠0:=by
      intro hz; have:=Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp hz); omega
    have ha:(r:ZMod p)⁻¹ = -4:=by
      apply (mul_left_cancel₀ (hu r hr (by omega)))
      rw [mul_inv_cancel₀ (hu r hr (by omega))]; linear_combination hcast
    have hb:((2*r:ℕ):ZMod p)⁻¹ = -2:=by
      apply (mul_left_cancel₀ (hu (2*r) (by omega) (by omega)))
      rw [mul_inv_cancel₀ (hu (2*r) (by omega) (by omega))]; push_cast; linear_combination hcast
    have hd:(3:ZMod p)*((3*r:ℕ):ZMod p)⁻¹ = -4:=by
      apply (mul_left_cancel₀ (hu (3*r) (by omega) (by omega)))
      calc
        _ = (3:ZMod p)*(((3*r:ℕ):ZMod p)*((3*r:ℕ):ZMod p)⁻¹):=by ring
        _ = _:=by rw [mul_inv_cancel₀ (hu (3*r) (by omega) (by omega)),mul_one]; push_cast; linear_combination 3*hcast
    rw [ha] at h1; rw [hb] at h2
    linear_combination -3*h3+2*h2+h1+3*hc-hd
  have hz:=kernel_annihilate p _ he
  linear_combination hz
end
end N57.N9.N70.N51.N19
open scoped BigOperators
open scoped BigOperators
namespace N57.N9.N70.N51.N8
open N57.N21.N31 N57.N37 N57.N38 N57.N69.N41 N57.N9.N70.N42 N57.N9.N70.N45 N57.N9.N70.N50.N67 N57.N9.N70.N51.N19
noncomputable section
theorem gamma_small_delta (p n:ℕ) [Fact p.Prime] (hp:3<p) (hn:n<p) :
    gammaDelta p ((n+1:ℕ):ZMod (p^2))=gammaBlock p (n+1)-1:=by
  letI:NeZero (p^2):=⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  have hp2:p<p^2:=by nlinarith
  unfold gammaDelta
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:n+1<p^2)]
theorem gamma_binomial (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r) (v:ZMod (p^2)) (hv:4*v=1) :
    gammaR p (2*v)*((gammaR p (3*v))⁻¹)^2 =
      -((2*r).choose r:ZMod (p^2))*(1+2*v*(p:ZMod (p^2))*(Hsq p r-Hsq p (2*r))):=by
  have hc:(p:ZMod (p^2))=4*(r:ZMod (p^2))+1:=by
    have he:=congrArg (fun n:ℕ => (n:ZMod (p^2))) hp
    push_cast at he
    exact he
  have hhalf:((2*r+1:ℕ):ZMod (p^2))+(p:ZMod (p^2))*(-2*v)=2*v:=by
    push_cast; linear_combination -2*v*hc-(2*(r:ZMod (p^2))+1)*hv
  have hquarter:((r+1:ℕ):ZMod (p^2))+(p:ZMod (p^2))*(-v)=3*v:=by
    push_cast; linear_combination -v*hc-((r:ZMod (p^2))+1)*hv
  let A:=gammaR p ((r+1:ℕ):ZMod (p^2))
  let B:=gammaR p ((2*r+1:ℕ):ZMod (p^2))
  let D:=gammaDelta p ((r+1:ℕ):ZMod (p^2))
  let E:=gammaDelta p ((2*r+1:ℕ):ZMod (p^2))
  let C:=((2*r).choose r:ZMod (p^2))
  have ha:=gammaR_inv_linear p (2*r) (by omega) (by omega) ((r+1:ℕ):ZMod (p^2)) (-v)
  rw [hquarter] at ha
  have hb:=gammaR_linear p (2*r) (by omega) (by omega) ((2*r+1:ℕ):ZMod (p^2)) (-2*v)
  rw [hhalf] at hb
  change (gammaR p (3*v))⁻¹=A⁻¹*(1-(-v)*D) at ha
  change gammaR p (2*v)=B*(1+(-2*v)*E) at hb
  have hd:reduceP p D=0:=gammaDelta_reduce p (2*r) (by omega) (by omega) _
  have he:reduceP p E=0:=gammaDelta_reduce p (2*r) (by omega) (by omega) _
  have hDD:D^2=0:=by simpa only [pow_two] using kernel_mul_zero p D D hd hd
  have hDE:=kernel_mul_zero p D E hd he
  have hproduct:(1+(-2*v)*E)*(1-(-v)*D)^2=1+2*v*(D-E):=by
    linear_combination (v^2-2*v^3*E)*hDD-4*v^2*hDE
  have hdiff:D-E=(p:ZMod (p^2))*(Hsq p r-Hsq p (2*r)):=by
    unfold D E
    rw [gamma_small_delta p r (by omega) (by omega),gamma_small_delta p (2*r) (by omega) (by omega)]
    linear_combination gammaBlock_difference p (2*r) r (2*r) (by omega) (by omega) (by omega) (by omega)
  have hfact:C*(r.factorial:ZMod (p^2))^2=((2*r).factorial:ZMod (p^2)):=by
    have h:=Nat.choose_mul_factorial_mul_factorial (show r≤2*r by omega)
    rw [show 2*r-r=r by omega] at h
    have h' := congrArg (fun n:ℕ => (n:ZMod (p^2))) h
    push_cast at h'
    dsimp [C]
    linear_combination h'
  have hA:A=(-1:ZMod (p^2))^(r+1)*(r.factorial:ZMod (p^2)):=by
    unfold A
    rw [gammaR_nat p (2*r) _ (by omega) (by omega),gammaNat_factorial p r (by omega) (by omega)]
  have hB:B= -((2*r).factorial:ZMod (p^2)):=by
    unfold B
    rw [gammaR_nat p (2*r) _ (by omega) (by omega),gammaNat_factorial p (2*r) (by omega) (by omega),pow_succ (-1:ZMod (p^2)) (2*r),pow_mul (-1:ZMod (p^2)) 2 r]
    norm_num
  have hs:((-1:ZMod (p^2))^(r+1))^2=1:=by
    rw [←pow_mul,Nat.mul_comm (r+1) 2,pow_mul (-1:ZMod (p^2)) 2 (r+1)]
    simp
  have hA2:A^2=(r.factorial:ZMod (p^2))^2:=by rw [hA,mul_pow,hs,one_mul]
  have hB2:B= -C*A^2:=by rw [hB,hA2]; linear_combination hfact
  have hu:=ZMod.mul_inv_of_unit A (gammaR_unit p _)
  have hbase:B*(A⁻¹)^2 = -C:=by
    rw [hB2]
    calc
      _ = -C*(A*A⁻¹)^2:=by ring
      _ = _:=by rw [hu,one_pow,mul_one]
  rw [ha,hb]
  calc
    _ = B*(A⁻¹)^2*((1+(-2*v)*E)*(1-(-v)*D)^2):=by ring
    _ = -C*(1+2*v*(D-E)):=by rw [hbase,hproduct]
    _ = _:=by rw [hdiff]; dsimp [C]; ring
open N57.N9.N50.N18 N57.N9.N50.N64 N57.N9.N48.N72 N57.N9.N49.N61
theorem lifted_jacobi_clean (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (v w:ZMod (p^2)) (hv:4*v=1) (hw:3*w=1) :
    (∑ x:ZMod p, omegaLift p x^(3*r)*omegaLift p (1-x)^(3*r)) =
      -((2*r).choose r:ZMod (p^2))*(1+2*v*(p:ZMod (p^2))*(Hsq p r-Hsq p (2*r))):=by
  rw [lifted_jacobi p r hr hp v hv,Nat.cast_sub (by omega:1≤p),Nat.cast_one]
  have hs:((-1:ZMod (p^2))^r)^2=1:=by
    rw [←pow_mul,Nat.mul_comm r 2,pow_mul (-1:ZMod (p^2)) 2 r]; simp
  exact jacobi_cleanup (p:ZMod (p^2)) v w ((-1:ZMod (p^2))^r) _ _ _ _ _ _ (Hsq p (3*r)) _ _ _
    (p_square_zero p) hv hw hs (jacobi_choose_C p r hp hr) (jacobi_choose_D p r hp hr w hw)
    (jacobi_choose_E p r hp hr w hw) (weighted_H p r hp hr)
theorem lifted_jacobi_gamma (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (v w:ZMod (p^2)) (hv:4*v=1) (hw:3*w=1) :
    (∑ x:ZMod p, omegaLift p x^(3*r)*omegaLift p (1-x)^(3*r)) = gammaR p (2*v)*((gammaR p (3*v))⁻¹)^2:=by
  rw [gamma_binomial p r hp hr v hv]
  exact lifted_jacobi_clean p r hr hp v w hv hw
end
end N57.N9.N70.N51.N8
namespace N57.N9.N70.N53.N75
open N57.N21.N31 N57.N9.N47.N61 N57.N9.N47.N68 N57.N9.N48.N72 N57.N9.N49.N61 N57.N9.N51.N14 N57.N9.N70.N51.N8 N57.N9.N70.N45
noncomputable section
theorem reduce_root (p:ℕ) [Fact p.Prime] (i:ZMod (p^2)) (hi:i^2= -1) :
    (reduceP p i)^2= -1:=by
  simpa only [map_pow,map_neg,map_one] using congrArg (reduceP p) hi
theorem reduce_eval (p:ℕ) [Fact p.Prime] (i:ZMod (p^2)) (hi:i^2= -1) (z:GaussianInt) :
    reduceP p (evalGaussian i hi z)=evalGaussian (reduceP p i) (reduce_root p i hi) z:=by
  simp only [evalGaussian_coords,map_add,map_mul,map_intCast]
theorem chi_lift (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod (p^2)) (hi:i^2= -1) (x:ZMod p) :
    evalGaussian i hi (chi p r (reduceP p i) x)=omegaLift p x^(3*r):=by
  by_cases hx:x=0
  · rw [hx,chi_zero,map_zero,omega_zero,zero_pow (by omega:3*r≠0)]
  · let a:=evalGaussian i hi (chi p r (reduceP p i) x)
    let b:=omegaLift p x^(3*r)
    have ha:a^4=1:=by dsimp [a]; rw [←map_pow,chi_four p r _ x hx,map_one]
    have hb:b^4=1:=by
      dsimp [b]
      calc
        _ = (omegaLift p x^(p-1))^3:=by simp only [←pow_mul]; congr 1; omega
        _ = 1:=by rw [omega_order p x hx,one_pow]
    have hred:reduceP p a=x^(3*r):=by
      dsimp [a]; rw [reduce_eval,chi_eval p r hp hr (reduceP p i) (reduce_root p i hi)]
    have hred' : reduceP p b=x^(3*r):=by dsimp [b]; rw [map_pow,omega_reduce]
    have hn:(a-b)^2=0:=by apply kernel_square p; rw [map_sub,hred,hred',sub_self]
    have hu:IsUnit b:=square_unit_of_reduce p b (by rw [hred']; exact pow_ne_zero _ hx)
    have h4:IsUnit (4:ZMod (p^2)):=by simpa using small_square_unit p 4 (by omega) (by decide)
    exact fourth_lift_unique a b ha hb hn (h4.mul (hu.pow 3))
theorem gaussian_jacobi_gamma (p r:ℕ) [Fact p.Prime] (hr:0<r) (hp:p=4*r+1)
    (i v w:ZMod (p^2)) (hi:i^2= -1) (hv:4*v=1) (hw:3*w=1) :
    evalGaussian i hi (jacobi (chi p r (reduceP p i)))=gammaR p (2*v)*((gammaR p (3*v))⁻¹)^2:=by
  unfold jacobi
  simp only [map_sum,map_mul,chi_lift p r hp hr i hi]
  exact lifted_jacobi_gamma p r hr hp v w hv hw
end
end N57.N9.N70.N53.N75
open scoped BigOperators
namespace N57.N9.N70.N42
theorem int_square_bound (u v:ℤ) (h:u^2+v^2=1):u=-1 ∨ u=0 ∨ u=1:=by
  by_contra! hh
  have hcase:u ≤ -2 ∨ 2 ≤ u:=by omega
  rcases hcase with hc|hc
  · have hz:0 ≤ (-u-2)*(-u+2):=mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg v]
  · have hz:0 ≤ (u-2)*(u+2):=mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg v]
theorem gaussian_coordinates (p A B C D:ℤ) (hp:0 < p)
    (hAB:p=A^2+B^2) (hCD:p=C^2+D^2)
    (hre:p ∣ A*C-B*D) (him:p ∣ A*D+B*C) :
    ∃ u v:ℤ, u^2+v^2=1 ∧ C=A*u+B*v ∧ D=A*v-B*u:=by
  obtain ⟨u,hu⟩:=hre
  obtain ⟨v,hv⟩:=him
  have hn:p^2*(u^2+v^2) = p^2:=by
    calc
      _ = (p*u)^2+(p*v)^2:=by ring
      _ = (A*C-B*D)^2+(A*D+B*C)^2:=by rw [←hu,←hv]
      _ = (A^2+B^2)*(C^2+D^2):=by ring
      _ = _:=by rw [←hAB,←hCD]; ring
  have hnorm:u^2+v^2=1:=by
    apply mul_left_cancel₀ (show p^2≠0 by positivity)
    simpa using hn
  have hc:p*(C-(A*u+B*v))=0:=by linear_combination C*hAB+A*hu+B*hv
  have hd:p*(D-(A*v-B*u))=0:=by linear_combination D*hAB+A*hv-B*hu
  exact ⟨u,v,hnorm,sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by omega)),sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (by omega))⟩
theorem gaussian_identification (p A B C D:ℤ) (hp:0 < p)
    (hAB:p=A^2+B^2) (hCD:p=C^2+D^2)
    (hre:p ∣ A*C-B*D) (him:p ∣ A*D+B*C) (hB:B%2=0) (hC:C%2=1) :
    (C=A ∧ D=-B) ∨ (C=-A ∧ D=B):=by
  obtain ⟨u,v,hn,hc,hd⟩:=gaussian_coordinates p A B C D hp hAB hCD hre him
  have hvnorm:v^2+u^2=1:=by linarith
  have hu_cases:=int_square_bound u v hn
  have hv_cases:=int_square_bound v u hvnorm
  rcases hu_cases with hu|hu|hu <;> rcases hv_cases with hv|hv|hv <;>
    simp_all <;> omega
theorem gaussian_square {R:Type*} [CommRing R] (p A B i C D:R)
    (hp:p=A^2+B^2) (hi:i^2=-1) (hz:(A+B*i)^2=0)
    (hJ:(C=A ∧ D=-B) ∨ (C=-A ∧ D=B)) :
    (C+D*i)^2=4*A^2-2*p:=by
  rcases hJ with ⟨hc,hd⟩|⟨hc,hd⟩ <;> rw [hc,hd] <;> linear_combination 2*hp+2*B^2*hi-hz
end N57.N9.N70.N42
namespace N57.N9.N70.N54.N2
open N57.N21.N31 N57.N9.N47.N61 N57.N9.N48.N72 N57.N9.N70.N42 N57.N9.N51.N14
noncomputable section
theorem coords_nonzero (p:ℕ) [Fact p.Prime] (hp:3<p) (A B:ℤ) (h:(p:ℤ)=A^2+B^2) :
    (A:ZMod p)≠0 ∧ (B:ZMod p)≠0:=by
  have hp' : (1:ℤ)<p:=by exact_mod_cast (show 1<p by omega)
  have hc:=congrArg (fun n:ℤ => (n:ZMod p)) h
  push_cast at hc
  rw [ZMod.natCast_self] at hc
  have hboth (ha:(A:ZMod p)=0) (hb:(B:ZMod p)=0):False:=by
    obtain ⟨a,ha'⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp ha
    obtain ⟨b,hb'⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hb
    rw [ha',hb'] at h
    have he:(p:ℤ)*1=(p:ℤ)*((p:ℤ)*(a^2+b^2)):=by linear_combination h
    have hn:(p:ℤ)≠0:=by omega
    have he' := mul_left_cancel₀ hn he
    have hs:1≤a^2+b^2:=by
      by_contra! hn
      have hz:a^2+b^2=0:=by nlinarith [sq_nonneg a,sq_nonneg b]
      rw [hz,mul_zero] at he'
      omega
    have hle:=mul_le_mul_of_nonneg_left hs (show (0:ℤ)≤p by omega)
    rw [←he',mul_one] at hle
    omega
  constructor
  · intro ha
    have hb:(B:ZMod p)=0:=by rw [ha,zero_pow (by decide:(2:ℕ)≠0),zero_add] at hc; exact (mul_eq_zero.mp (by simpa only [pow_two] using hc.symm:(B:ZMod p)*(B:ZMod p)=0)).elim id id
    exact hboth ha hb
  · intro hb
    have ha:(A:ZMod p)=0:=by rw [hb,zero_pow (by decide:(2:ℕ)≠0),add_zero] at hc; exact (mul_eq_zero.mp (by simpa only [pow_two] using hc.symm:(A:ZMod p)*(A:ZMod p)=0)).elim id id
    exact hboth ha hb
theorem root_from_norm (p:ℕ) [Fact p.Prime] (hp:3<p) (A B:ℤ) (h:(p:ℤ)=A^2+B^2) :
    ∃ i:ZMod (p^2), i^2= -1 ∧ reduceP p ((A:ZMod (p^2))+(B:ZMod (p^2))*i)=0:=by
  obtain ⟨ha,hb⟩:=coords_nonzero p hp A B h
  let a:ZMod (p^2):=A
  let b:ZMod (p^2):=B
  let v:ZMod (p^2):=(2:ZMod (p^2))⁻¹
  have hua:IsUnit a:=square_unit_of_reduce p a (by simpa only [a,map_intCast] using ha)
  have hub:IsUnit b:=square_unit_of_reduce p b (by simpa only [b,map_intCast] using hb)
  have h2:2*v=1:=ZMod.mul_inv_of_unit _ (by simpa using small_square_unit p 2 (by omega) (by decide))
  have hnorm:a^2+b^2=(p:ZMod (p^2)):=by
    have hc:=congrArg (fun n:ℤ => (n:ZMod (p^2))) h.symm
    simpa only [a,b,Int.cast_add,Int.cast_pow,Int.cast_natCast] using hc
  let i := -a*b⁻¹+(p:ZMod (p^2))*v*a⁻¹*b⁻¹
  have he:=gaussian_root_lift (p:ZMod (p^2)) a b a⁻¹ b⁻¹ v hnorm (p_square_zero p) (ZMod.mul_inv_of_unit _ hua) (ZMod.mul_inv_of_unit _ hub) h2
  change i^2= -1 ∧ a+b*i=(p:ZMod (p^2))*v*a⁻¹ at he
  refine ⟨i,he.1,?_⟩
  change reduceP p (a+b*i)=0
  rw [he.2]
  simp only [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
theorem identify_from_unit (p:ℕ) [Fact p.Prime] (hp:3<p) (A B C D:ℤ)
    (hAB:(p:ℤ)=A^2+B^2) (hCD:(p:ℤ)=C^2+D^2) (hB:B%2=0) (hC:C%2=1)
    (i:ZMod (p^2)) (hi:i^2= -1)
    (hpi:reduceP p ((A:ZMod (p^2))+(B:ZMod (p^2))*i)=0)
    (hJ:IsUnit ((C:ZMod (p^2))+(D:ZMod (p^2))*i)) :
    (C=A ∧ D=-B) ∨ (C=-A ∧ D=B):=by
  let j:=reduceP p i
  let a:ZMod p:=A
  let b:ZMod p:=B
  let c:ZMod p:=C
  let d:ZMod p:=D
  have hj:j^2= -1:=by have h:=congrArg (reduceP p) hi; simpa only [j,map_pow,map_neg,map_one] using h
  have hpi' : a+b*j=0:=by simpa only [a,b,j,map_add,map_mul,map_intCast] using hpi
  have hJ' : c+d*j≠0:=by
    have h:=hJ.map (reduceP p)
    have hu:IsUnit (c+d*j):=by simpa only [c,d,j,map_add,map_mul,map_intCast] using h
    exact hu.ne_zero
  have hCD' : c^2+d^2=0:=by
    have h:=congrArg (fun n:ℤ => (n:ZMod p)) hCD.symm
    push_cast at h
    rw [ZMod.natCast_self] at h
    exact h
  have hbJ:c-d*j=0:=by
    have h:(c+d*j)*(c-d*j)=0:=by linear_combination hCD'-d^2*hj
    exact (mul_eq_zero.mp h).resolve_left hJ'
  have h1:a*c-b*d+(a*d+b*c)*j=0:=by linear_combination (c+d*j)*hpi'-b*d*hj
  have h2:a*c-b*d-(a*d+b*c)*j=0:=by linear_combination (a-b*j)*hbJ-b*d*hj
  have hn2:(2:ZMod p)≠0:=by
    intro h
    have:=Nat.le_of_dvd (by decide:0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have hj0:j≠0:=by intro h; rw [h] at hj; norm_num at hj
  have hre:a*c-b*d=0:=(mul_eq_zero.mp (show 2*(a*c-b*d)=0 by linear_combination h1+h2)).resolve_left hn2
  have him:a*d+b*c=0:=(mul_eq_zero.mp (show (2*j)*(a*d+b*c)=0 by linear_combination h1-h2)).resolve_left (mul_ne_zero hn2 hj0)
  have hre' : (p:ℤ)∣A*C-B*D:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact hre
  have him' : (p:ℤ)∣A*D+B*C:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact him
  exact gaussian_identification p A B C D (by exact_mod_cast (show 0<p by omega)) hAB hCD hre' him' hB hC
end
end N57.N9.N70.N54.N2
open scoped BigOperators
namespace N57.N9.N55.N77
theorem unit_coords (u v:ℤ)
    (h:(u=1 ∧ v=0) ∨ (u= -1 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v= -1)) :
    ((u:ZMod 3)=1 ∧ (v:ZMod 3)=0 → u=1 ∧ v=0) ∧
    ((u:ZMod 3)= -1 ∧ (v:ZMod 3)=0 → u= -1 ∧ v=0) ∧
    ((u:ZMod 3)=0 ∧ (v:ZMod 3)=1 → u=0 ∧ v=1):=by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem split_one_sign (A B u v:ℤ) (hunit:(u=1 ∧ v=0) ∨ (u= -1 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v= -1))
    (hA:(u:ZMod 3)=(A:ZMod 3)^2-(B:ZMod 3)^2)
    (hB:(v:ZMod 3)=2*(A:ZMod 3)*(B:ZMod 3))
    (hn:(A:ZMod 3)^2+(B:ZMod 3)^2=1) :
    ((B:ZMod 3)=0 ∧ u=1 ∧ v=0) ∨ ((A:ZMod 3)=0 ∧ u= -1 ∧ v=0):=by
  have h:=unit_coords u v hunit
  have hc:∀ a b:ZMod 3, a^2+b^2=1 → (b=0 ∧ a^2-b^2=1 ∧ 2*a*b=0) ∨ (a=0 ∧ a^2-b^2= -1 ∧ 2*a*b=0):=by decide
  rcases hc (A:ZMod 3) (B:ZMod 3) hn with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
  · left; exact ⟨h0,h.1 ⟨hA.trans h1,hB.trans h2⟩⟩
  · right; exact ⟨h0,h.2.1 ⟨hA.trans h1,hB.trans h2⟩⟩
theorem split_five_sign (A B u v:ℤ) (hunit:(u=1 ∧ v=0) ∨ (u= -1 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v= -1))
    (hA:(u:ZMod 3)= -((A:ZMod 3)^2-(B:ZMod 3)^2))
    (hB:(v:ZMod 3)= -(2*(A:ZMod 3)*(B:ZMod 3)))
    (hn:(A:ZMod 3)^2+(B:ZMod 3)^2=2) (he:(A:ZMod 3)=(B:ZMod 3)):u=0 ∧ v=1:=by
  have hc:∀ a b:ZMod 3, a^2+b^2=2 → a=b → -(a^2-b^2)=0 ∧ -(2*a*b)=1:=by decide
  obtain ⟨h0,h1⟩:=hc (A:ZMod 3) (B:ZMod 3) hn he
  exact (unit_coords u v hunit).2.2 ⟨hA.trans h0,hB.trans h1⟩
theorem split_output {R:Type*} [CommRing R] (P A B i C D:R)
    (hn:P=A^2+B^2) (hi:i^2= -1) (hz:(A+B*i)^2=0)
    (hJ:(C=A ∧ D= -B) ∨ (C= -A ∧ D=B)) :
    (C+D*i)^2=4*A^2-2*P ∧ -(C+D*i)^2=4*B^2-2*P ∧ i*(C+D*i)^2=4*A*B:=by
  rcases hJ with ⟨hC,hD⟩|⟨hC,hD⟩ <;> rw [hC,hD] <;> refine ⟨?_,?_,?_⟩
  · linear_combination 2*hn+2*B^2*hi-hz
  · linear_combination 2*hn-2*B^2*hi+hz
  · linear_combination i*hz-4*A*B*hi
  · linear_combination 2*hn+2*B^2*hi-hz
  · linear_combination 2*hn-2*B^2*hi+hz
  · linear_combination i*hz-4*A*B*hi
theorem adjusted_coordinates (A B C D u v s k:ℤ)
    (hs:s=1 ∨ s= -1) (hk:k=1 ∨ k= -1)
    (hJ:(C=A ∧ D= -B) ∨ (C= -A ∧ D=B))
    (h1:(C:ZMod 3)^2-(D:ZMod 3)^2=(k:ZMod 3)*(s:ZMod 3)*(u:ZMod 3))
    (h2:2*(C:ZMod 3)*(D:ZMod 3)=(k:ZMod 3)*(s:ZMod 3)*(v:ZMod 3)) :
    ((s*u:ℤ):ZMod 3)=(k:ZMod 3)*((A:ZMod 3)^2-(B:ZMod 3)^2) ∧
    ((-s*v:ℤ):ZMod 3)=(k:ZMod 3)*(2*(A:ZMod 3)*(B:ZMod 3)):=by
  rcases hJ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hs with rfl|rfl <;> rcases hk with rfl|rfl <;>
    (try push_cast at h1 h2 ⊢) <;> constructor
  all_goals first | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2
theorem adjusted_is_unit (u v s:ℤ) (hs:s=1 ∨ s= -1)
    (hu:(u=1 ∧ v=0) ∨ (u= -1 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v= -1)) :
    (s*u=1 ∧ -s*v=0) ∨ (s*u= -1 ∧ -s*v=0) ∨ (s*u=0 ∧ -s*v=1) ∨ (s*u=0 ∧ -s*v= -1):=by
  rcases hs with rfl|rfl <;> rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
end N57.N9.N55.N77
namespace N57.N9.N56.N62
open N57.N21.N31 N57.N69.N63.N45 N57.N9.N47.N68 N57.N9.N49.N61 N57.N9.N51.N14 N57.N9.N53.N75 N57.N9.N55.N7 N57.N9.N55.N77
noncomputable section
theorem pow_sign (R:Type) [CommRing R] (n:ℕ):(-1:R)^n=(-1:R)^(n%2):=by
  calc
    _ = (-1:R)^(n%2+2*(n/2)):=congrArg (fun k:ℕ => (-1:R)^k) (Nat.mod_add_div n 2).symm
    _ = _:=by rw [pow_add,pow_mul]; simp
theorem int_sign (e:ℕ):(-1:ℤ)^e=1 ∨ (-1:ℤ)^e= -1:=by
  rw [pow_sign ℤ e]
  have h:e%2=0 ∨ e%2=1:=by omega
  rcases h with h|h <;> rw [h] <;> norm_num
theorem unit_character_coords (z:GaussianInt) (h:z=1 ∨ z= -1 ∨ z=gi ∨ z= -gi) :
    (z.re=1 ∧ z.im=0) ∨ (z.re= -1 ∧ z.im=0) ∨ (z.re=0 ∧ z.im=1) ∨ (z.re=0 ∧ z.im= -1):=by
  rcases h with rfl|rfl|rfl|rfl <;> decide
theorem scalar_coords (z:GaussianInt) (s:ℤ) (hs:s=1 ∨ s= -1) :
    ((s:GaussianInt)*z).re=s*z.re ∧ ((s:GaussianInt)*z).im=s*z.im:=by
  rcases hs with rfl|rfl
  · first | exact ⟨by simp,by simp⟩ | exact ⟨by change 1*z.re+(-1)*(0*z.im)=1*z.re; ring,by change 1*z.im+0*z.re=1*z.im; ring⟩
  · first
    | constructor <;> simp
    | exact ⟨by change (-1)*z.re+(-1)*(0*z.im)=(-1)*z.re; ring,by change (-1)*z.im+0*z.re=(-1)*z.im; ring⟩
theorem sub_coords (a b:GaussianInt):(a-b).re=a.re-b.re ∧ (a-b).im=a.im-b.im:=by
  first | exact ⟨rfl,rfl⟩ | exact ⟨by simp,by simp⟩
theorem square_coords (a:GaussianInt):(a^2).re=a.re^2-a.im^2 ∧ (a^2).im=2*a.re*a.im:=by
  rw [pow_two]
  constructor
  · first
    | change a.re*a.re+(-1)*(a.im*a.im)=a.re^2-a.im^2; ring
    | change a.re*a.re+(-1)*a.im*a.im=a.re^2-a.im^2; ring
    | change a.re*a.re+a.im*a.im*(-1)=a.re^2-a.im^2; ring
    | simp [pow_two] <;> ring
  · first
    | change a.re*a.im+a.im*a.re=2*a.re*a.im; ring
    | simp <;> ring
theorem identified_J (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (A B:ℤ) (hn:(p:ℤ)=A^2+B^2) (hB:B%2=0)
    (w:ZMod (p^2)) (hw:12*w=1) :
    ∃ (i:ZMod (p^2)) (hi:i^2= -1),
      let J:=jacobi (chi p r (reduceP p i))
      (J.re=A ∧ J.im= -B ∨ J.re= -A ∧ J.im=B) ∧
      ((A:ZMod (p^2))+(B:ZMod (p^2))*i)^2=0:=by
  obtain ⟨i,hi,hpi⟩:=N57.N9.N70.N54.N2.root_from_norm p (by omega) A B hn
  let J:=jacobi (chi p r (reduceP p i))
  have hnorm:(p:ℤ)=J.re^2+J.im^2:=(N57.N9.N60.N53.N76.concrete_norm p r hp hr (reduceP p i) (reduce_root p i hi)).symm
  have hpar:J.re%2=1:=(N57.N9.N16.N54.N66.jacobi_parity p r hp hr (reduceP p i) (reduce_root p i hi)).1
  have hgamma:=gaussian_jacobi_gamma p r hr hp i (3*w) (4*w) hi (by linear_combination hw) (by linear_combination hw)
  have hu:IsUnit (evalGaussian i hi J):=by
    change IsUnit (evalGaussian i hi (jacobi (chi p r (reduceP p i))))
    rw [hgamma]
    have h1:=gammaR_unit p (2*(3*w))
    have h2:=gammaR_unit p (3*(3*w))
    have h2' : IsUnit ((gammaR p (3*(3*w)))⁻¹):=by
      let a:=gammaR p (3*(3*w))
      have h:=ZMod.mul_inv_of_unit a h2
      exact ⟨⟨a⁻¹,a,by simpa only [mul_comm] using h,h⟩,rfl⟩
    exact h1.mul (h2'.pow 2)
  rw [evalGaussian_coords] at hu
  refine ⟨i,hi,?_,?_⟩
  · exact N57.N9.N70.N54.N2.identify_from_unit p (by omega) A B J.re J.im hn hnorm hB hpar i hi hpi hu
  · exact kernel_square p _ hpi
theorem raw_sign_coords (p r e k:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (hk:r=3*e+k) (hk' : k=0 ∨ k=1)
    (i:ZMod (p^2)) (hi:i^2= -1) :
    let J:=jacobi (chi p r (reduceP p i))
    let z:=chi p r (reduceP p i) 3
    (J.re:ZMod 3)^2-(J.im:ZMod 3)^2=(-1:ZMod 3)^k*(-1:ZMod 3)^e*(z.re:ZMod 3) ∧
    2*(J.re:ZMod 3)*(J.im:ZMod 3)=(-1:ZMod 3)^k*(-1:ZMod 3)^e*(z.im:ZMod 3):=by
  let J:=jacobi (chi p r (reduceP p i))
  let z:=chi p r (reduceP p i) 3
  let s:ℤ:=(-1)^r
  have hsign:=N57.N9.N65.N54.N59.concrete_sign p r hp hr (reduceP p i) (reduce_root p i hi)
  change ((J^2-chi p r (reduceP p i) (-1)*z).re:ZMod 3)=0 ∧ ((J^2-chi p r (reduceP p i) (-1)*z).im:ZMod 3)=0 at hsign
  rw [chi_minus_one p r hp hr (reduceP p i) (reduce_root p i hi)] at hsign
  have hs:(-1:GaussianInt)^r=(s:GaussianInt):=by simp only [s,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [hs] at hsign
  have hsub:=sub_coords (J^2) ((s:GaussianInt)*z)
  have hsq:=square_coords J
  have hsc:=scalar_coords z s (int_sign r)
  rw [hsub.1,hsub.2,hsq.1,hsq.2,hsc.1,hsc.2] at hsign
  push_cast at hsign
  have hpow:(s:ZMod 3)=(-1:ZMod 3)^k*(-1:ZMod 3)^e:=by
    change (((-1:ℤ)^r:ℤ):ZMod 3)=_
    push_cast
    rw [hk,show 3*e+k=k+e+2*e by omega,pow_add,pow_mul (-1:ZMod 3) 2 e,neg_one_sq,one_pow,mul_one,pow_add]
  rw [hpow] at hsign
  exact ⟨sub_eq_zero.mp hsign.1,sub_eq_zero.mp hsign.2⟩
theorem adjusted_coefficient (p r e:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (i:ZMod (p^2)) (hi:i^2= -1) :
    let z:=chi p r (reduceP p i) 3
    let s:ℤ:=(-1)^e
    (-1:ZMod (p^2))^e*third p^(3*p*r)=((s*z.re:ℤ):ZMod (p^2))+((-s*z.im:ℤ):ZMod (p^2))*i:=by
  let z:=chi p r (reduceP p i) 3
  rw [coefficient_eq p r hp hr i hi]
  have hb:=N57.N9.N60.N53.N76.bar_chi p r (reduceP p i) 3
  change N57.N9.N60.N53.N76.barGaussian z=z^3 at hb
  change (-1:ZMod (p^2))^e*evalGaussian i hi (z^3)=_
  rw [←hb,evalGaussian_coords]
  have hc:=N57.N9.N60.N53.N76.bar_coords z
  rw [hc.1,hc.2]
  push_cast
  ring
theorem arithmetic_output (p r e:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (A B:ℤ) (hn:(p:ℤ)=A^2+B^2) (hB:B%2=0)
    (w U:ZMod (p^2)) (hw:12*w=1)
    (hU:∀ (i:ZMod (p^2)) (hi:i^2= -1),
      U=(-1:ZMod (p^2))^e*third p^(3*p*r)*(evalGaussian i hi (jacobi (chi p r (reduceP p i))))^2) :
    (p=12*e+1 → (B:ZMod 3)=0 → U=((4*A^2-2*(p:ℤ):ℤ):ZMod (p^2))) ∧
    (p=12*e+1 → (A:ZMod 3)=0 → U=((4*B^2-2*(p:ℤ):ℤ):ZMod (p^2))) ∧
    (p=12*e+5 → (A:ZMod 3)=(B:ZMod 3) → U=((4*A*B:ℤ):ZMod (p^2))):=by
  obtain ⟨i,hi,hJ,hzero⟩:=identified_J p r hp hr A B hn hB w hw
  let J:=jacobi (chi p r (reduceP p i))
  let z:=chi p r (reduceP p i) 3
  let s:ℤ:=(-1)^e
  let u:=s*z.re
  let v := -s*z.im
  have h3:(3:ZMod p)≠0:=by
    intro h
    have:=Nat.le_of_dvd (by decide:0<3) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
    omega
  have hu:=adjusted_is_unit z.re z.im s (int_sign e) (unit_character_coords z (chi_cases p r (reduceP p i) 3 h3))
  have hval:=hU i hi
  rw [adjusted_coefficient p r e hp hr i hi,evalGaussian_coords] at hval
  change U=((u:ZMod (p^2))+(v:ZMod (p^2))*i)*((J.re:ZMod (p^2))+(J.im:ZMod (p^2))*i)^2 at hval
  have hn' : (p:ZMod (p^2))=(A:ZMod (p^2))^2+(B:ZMod (p^2))^2:=by
    have h:=congrArg (fun n:ℤ => (n:ZMod (p^2))) hn
    push_cast at h
    exact h
  have hn3:(p:ZMod 3)=(A:ZMod 3)^2+(B:ZMod 3)^2:=by
    have h:=congrArg (fun n:ℤ => (n:ZMod 3)) hn
    push_cast at h
    exact h
  have hJ' : ((J.re:ZMod (p^2))=(A:ZMod (p^2)) ∧ (J.im:ZMod (p^2))= -(B:ZMod (p^2))) ∨ ((J.re:ZMod (p^2))= -(A:ZMod (p^2)) ∧ (J.im:ZMod (p^2))=(B:ZMod (p^2))):=by
    rcases hJ with ⟨ha,hb⟩|⟨ha,hb⟩
    · left; exact ⟨by simpa only [Int.cast_neg] using congrArg (fun n:ℤ => (n:ZMod (p^2))) ha,by simpa only [Int.cast_neg] using congrArg (fun n:ℤ => (n:ZMod (p^2))) hb⟩
    · right; exact ⟨by simpa only [Int.cast_neg] using congrArg (fun n:ℤ => (n:ZMod (p^2))) ha,by simpa only [Int.cast_neg] using congrArg (fun n:ℤ => (n:ZMod (p^2))) hb⟩
  have hout:=split_output (p:ZMod (p^2)) (A:ZMod (p^2)) (B:ZMod (p^2)) i (J.re:ZMod (p^2)) (J.im:ZMod (p^2)) hn' hi hzero hJ'
  have hone (he:p=12*e+1):((B:ZMod 3)=0 ∧ u=1 ∧ v=0) ∨ ((A:ZMod 3)=0 ∧ u= -1 ∧ v=0):=by
    have h:=raw_sign_coords p r e 0 hp hr (by omega) (Or.inl rfl) i hi
    change (J.re:ZMod 3)^2-(J.im:ZMod 3)^2=(-1:ZMod 3)^0*(-1:ZMod 3)^e*(z.re:ZMod 3) ∧ 2*(J.re:ZMod 3)*(J.im:ZMod 3)=(-1:ZMod 3)^0*(-1:ZMod 3)^e*(z.im:ZMod 3) at h
    have hs:(s:ZMod 3)=(-1:ZMod 3)^e:=by simp only [s,Int.cast_pow,Int.cast_neg,Int.cast_one]
    have ha:=adjusted_coordinates A B J.re J.im z.re z.im s 1 (int_sign e) (Or.inl rfl) hJ (by simpa only [Int.cast_one,pow_zero,hs] using h.1) (by simpa only [Int.cast_one,pow_zero,hs] using h.2)
    have hnorm:(A:ZMod 3)^2+(B:ZMod 3)^2=1:=by
      rw [←hn3]
      have hh:=congrArg (fun n:ℕ => (n:ZMod 3)) he
      push_cast at hh
      simpa only [show (12:ZMod 3)=0 by decide,zero_mul,zero_add,show (5:ZMod 3)=2 by decide] using hh
    exact split_one_sign A B u v hu (by simpa only [Int.cast_one,one_mul] using ha.1) (by simpa only [Int.cast_one,one_mul] using ha.2) hnorm
  constructor
  · intro he hb
    rcases hone he with ⟨_,hu,hv⟩|⟨ha,_,_⟩
    · rw [hval,hu,hv]; push_cast; simp only [zero_mul,add_zero,one_mul]; simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using hout.1
    · have hn0:=hn3
      rw [ha,hb] at hn0
      have hh:=congrArg (fun n:ℕ => (n:ZMod 3)) he
      push_cast at hh
      simp only [show (12:ZMod 3)=0 by decide,zero_mul,zero_add] at hh
      rw [hh] at hn0
      norm_num at hn0
  constructor
  · intro he ha
    rcases hone he with ⟨hb,_,_⟩|⟨_,hu,hv⟩
    · have hn0:=hn3
      rw [ha,hb] at hn0
      have hh:=congrArg (fun n:ℕ => (n:ZMod 3)) he
      push_cast at hh
      simp only [show (12:ZMod 3)=0 by decide,zero_mul,zero_add] at hh
      rw [hh] at hn0
      norm_num at hn0
    · rw [hval,hu,hv]; push_cast; simp only [zero_mul,add_zero,neg_one_mul]; simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using hout.2.1
  · intro he hab
    have h:=raw_sign_coords p r e 1 hp hr (by omega) (Or.inr rfl) i hi
    change (J.re:ZMod 3)^2-(J.im:ZMod 3)^2=(-1:ZMod 3)^1*(-1:ZMod 3)^e*(z.re:ZMod 3) ∧ 2*(J.re:ZMod 3)*(J.im:ZMod 3)=(-1:ZMod 3)^1*(-1:ZMod 3)^e*(z.im:ZMod 3) at h
    have hs:(s:ZMod 3)=(-1:ZMod 3)^e:=by simp only [s,Int.cast_pow,Int.cast_neg,Int.cast_one]
    have ha:=adjusted_coordinates A B J.re J.im z.re z.im s (-1) (int_sign e) (Or.inr rfl) hJ (by simpa only [Int.cast_neg,Int.cast_one,pow_one,hs] using h.1) (by simpa only [Int.cast_neg,Int.cast_one,pow_one,hs] using h.2)
    have hnorm:(A:ZMod 3)^2+(B:ZMod 3)^2=2:=by
      rw [←hn3]
      have hh:=congrArg (fun n:ℕ => (n:ZMod 3)) he
      push_cast at hh
      simpa only [show (12:ZMod 3)=0 by decide,zero_mul,zero_add,show (5:ZMod 3)=2 by decide] using hh
    obtain ⟨hu,hv⟩:=split_five_sign A B u v hu (by simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using ha.1) (by simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using ha.2) hnorm hab
    rw [hval,hu,hv]; push_cast; simp only [zero_add,one_mul]; simpa only [Int.cast_mul,Int.cast_ofNat] using hout.2.2
end
end N57.N9.N56.N62
namespace N57.N56.N13
open N57.N21.N31 N57.N69.N63.N45 N57.N9.N47.N68 N57.N9.N51.N14 N57.N9.N53.N75 N57.N9.N56.N62
noncomputable section
theorem registered_gamma (p r:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (w:ZMod (p^2)) (hw:12*w=1) :
    OMA.S_oeis_a329475.S p=12*N57.N69.N63.N52.N15.G p (6*w) (6*w) (4*w) (8*w):=by
  rw [N57.N21.N37.registered_reduction p (by omega) (by omega)]
  change N57.N40.USquare p=_
  rw [N57.N41.U_normalized p (2*r) (by omega) (by omega)]
  exact N57.N69.N55.N17.actual_F_gamma p r hr hp w hw
theorem registered_output (p r e:ℕ) [Fact p.Prime] (hp:p=4*r+1) (hr:0<r)
    (A B:ℤ) (hn:(p:ℤ)=A^2+B^2) (hB:B%2=0)
    (he:p=12*e+1 ∨ p=12*e+5) :
    (p=12*e+1 → (B:ZMod 3)=0 → OMA.S_oeis_a329475.S p=((4*A^2-2*(p:ℤ):ℤ):ZMod (p^2))) ∧
    (p=12*e+1 → (A:ZMod 3)=0 → OMA.S_oeis_a329475.S p=((4*B^2-2*(p:ℤ):ℤ):ZMod (p^2))) ∧
    (p=12*e+5 → (A:ZMod 3)=(B:ZMod 3) → OMA.S_oeis_a329475.S p=((4*A*B:ℤ):ZMod (p^2))):=by
  let w:ZMod (p^2):=(12:ZMod (p^2))⁻¹
  have h12:IsUnit (12:ZMod (p^2)):=by
    have h2:IsUnit (2:ZMod (p^2)):=by simpa using small_square_unit p 2 (by omega) (by decide)
    have h3:IsUnit (3:ZMod (p^2)):=by simpa using small_square_unit p 3 (by omega) (by decide)
    have h:=(h2.mul h2).mul h3
    simpa only [show (2:ZMod (p^2))*2*3=12 by ring] using h
  have hw:12*w=1:=ZMod.mul_inv_of_unit _ h12
  refine arithmetic_output p r e hp hr A B hn hB w (OMA.S_oeis_a329475.S p) hw ?_
  intro i hi
  let J:=evalGaussian i hi (jacobi (chi p r (reduceP p i)))
  have hJ:=gaussian_jacobi_gamma p r hr hp i (3*w) (4*w) hi (by linear_combination hw) (by linear_combination hw)
  change J=gammaR p (2*(3*w))*((gammaR p (3*(3*w)))⁻¹)^2 at hJ
  rw [show 2*(3*w)=6*w by ring,show 3*(3*w)=9*w by ring] at hJ
  have hU:=registered_gamma p r hp hr w hw
  rcases he with he|he
  · exact N57.N73.N54.N0.final_one p r e hr hp he w _ J hw hU hJ
  · exact N57.N73.N54.N0.final_five p r e hr hp he w _ J hw hU hJ
theorem even_coordinate (p:ℕ) (A B:ℤ) (hp:p%4=1) (hn:(p:ℤ)=A^2+B^2):A%2=0 ∨ B%2=0:=by
  by_contra! h
  have ha:A%2=1:=by omega
  have hb:B%2=1:=by omega
  obtain ⟨a,ha'⟩:∃ a:ℤ,A=2*a+1:=⟨A/2,by omega⟩
  obtain ⟨b,hb'⟩:∃ b:ℤ,B=2*b+1:=⟨B/2,by omega⟩
  rw [ha',hb'] at hn
  have he:(p:ℤ)=4*(a^2+a+b^2+b)+2:=by linear_combination hn
  omega
theorem registered_one (p:ℕ) (hp:p.Prime) (h12:p%12=1) (x y:ℤ)
    (hn:(p:ℤ)=x^2+9*y^2):OMA.S_oeis_a329475.S p=((4*x^2-2*(p:ℤ):ℤ):ZMod (p^2)):=by
  letI:Fact p.Prime:=⟨hp⟩
  let r:=p/4
  let e:=p/12
  have hr:0<r:=by have:=hp.two_le; dsimp [r]; omega
  have h4:p=4*r+1:=by dsimp [r]; omega
  have he:p=12*e+1:=by dsimp [e]; omega
  have hnorm:(p:ℤ)=x^2+(3*y)^2:=by linear_combination hn
  rcases even_coordinate p x (3*y) (by omega) hnorm with hx|hy
  · have hn' : (p:ℤ)=(3*y)^2+x^2:=by linear_combination hnorm
    have h:=registered_output p r e h4 hr (3*y) x hn' hx (Or.inl he)
    exact h.2.1 he (by push_cast; simp only [show (3:ZMod 3)=0 by decide,zero_mul])
  · have h:=registered_output p r e h4 hr x (3*y) hnorm hy (Or.inl he)
    exact h.1 he (by push_cast; simp only [show (3:ZMod 3)=0 by decide,zero_mul])
theorem registered_five (p:ℕ) (hp:p.Prime) (h12:p%12=5) (x y:ℤ)
    (hn:(p:ℤ)=x^2+y^2) (hxy:x ≡ y [ZMOD 3]):OMA.S_oeis_a329475.S p=((4*x*y:ℤ):ZMod (p^2)):=by
  letI:Fact p.Prime:=⟨hp⟩
  let r:=p/4
  let e:=p/12
  have hr:0<r:=by dsimp [r]; omega
  have h4:p=4*r+1:=by dsimp [r]; omega
  have he:p=12*e+5:=by dsimp [e]; omega
  have hab:(x:ZMod 3)=(y:ZMod 3):=by
    have hd:(3:ℤ)∣y-x:=(Int.modEq_iff_dvd.mp hxy)
    have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd (y-x) 3).mpr hd
    push_cast at hz
    exact (sub_eq_zero.mp hz).symm
  rcases even_coordinate p x y (by omega) hn with hx|hy
  · have hn' : (p:ℤ)=y^2+x^2:=by linear_combination hn
    have h:=registered_output p r e h4 hr y x hn' hx (Or.inr he)
    have h' := h.2.2 he hab.symm
    rw [h']
    push_cast
    ring
  · exact (registered_output p r e h4 hr x y hn hy (Or.inr he)).2.2 he hab
end
end N57.N56.N13
theorem oma_root_main_oeis_a329475 : type_of% @OMA.S_oeis_a329475.main := by
  exact ⟨N57.N56.N13.registered_one,N57.N56.N13.registered_five,N57.N48.registered_inert⟩

theorem OMA.solution : OMA.R_oeis_a329475_R2.H4 := by
  intro p hp h4
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := hp.two_le
  by_cases h3 : p = 3
  · subst h3
    simp only [show (3:ℕ) = Nat.succ 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have inv_of_mul (a b : ZMod (3^2)) (hab : a * b = 1) : a⁻¹ = b := by
      have hu : IsUnit a := ⟨⟨a, b, hab, by simpa [mul_comm] using hab⟩, rfl⟩
      calc
        a⁻¹ = (b * a) * a⁻¹ := by rw [mul_comm b a, hab, one_mul]
        _ = b := by rw [mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one]
    have i0 : (((-16 : ZMod (3^2)) ^ 0)⁻¹) = 1 := inv_of_mul _ _ (by decide)
    have i1 : (((-16 : ZMod (3^2)) ^ 1)⁻¹) = 5 := inv_of_mul _ _ (by decide)
    have i2 : (((-16 : ZMod (3^2)) ^ 2)⁻¹) = 7 := inv_of_mul _ _ (by decide)
    rw [i0, i1, i2]
    first | decide | (norm_num [Nat.choose]; done) | (norm_num [Nat.choose]; decide)
  · refine Eq.trans ?_ ((N57.N21.N37.registered_reduction p (by omega) (by omega)).symm.trans
      (N57.N48.registered_inert p hp h4))
    apply Finset.sum_congr rfl
    intro n _
    simp only [N57.N21.N35.franelZ, Int.cast_sum, Int.cast_pow, Int.cast_natCast]
    ring
