import OMAStatements.S_oeis_a337247

/-
SPDX-License-Identifier: Apache-2.0

Adapted from open-math-agents under Apache-2.0.
Statement formalization: @azmiozgen (PR #32696). Conjecture: Zhi-Wei Sun.
Reduction R1: @diptobiswas (PR #133116).
R1.H1 and R1.H2 and their shared certificate: @MK-Henry (PRs #191548, #227038 and #227083).
Changes: combined R1 with both proofs and retained one copy of their shared certificate.
https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OMA.P_oeis_a337247

/-!
# Positive terms and odd-prime cancellation in Sun's A337247

A telescoping recurrence for the signed inner sum bounds its magnitude by
36^n/150 from n=13 onward. The normalized partial sums stay positive.
Lucas's theorem gives the exact parity of an odd-denominator representation.
Only cancellation modulo odd primes and lifting to their higher powers remain.

Source: https://oeis.org/A337247, conjectured by Zhi-Wei Sun.
Credit: @diptobiswas.
-/

namespace A337247Pos
open OMA.S_oeis_a337247

private def F (n j : ℕ) : ℚ :=
  if j≤n then (-1:ℚ)^j*20^(n-j)*(n+2*j).factorial /
      ((n-j).factorial*(j.factorial : ℚ)^3) else 0

private theorem fnz (n : ℕ) : (n.factorial : ℚ)≠0 := by exact_mod_cast n.factorial_ne_zero

private theorem stepN (n j : ℕ) :
    F n j = ((n:ℚ)+1-j)/(20*(n+1+2*j))*F (n+1) j := by
  by_cases h : j≤n
  · have h' : j≤n+1 := by omega
    simp only [F,if_pos h,if_pos h',show n+1-j=(n-j)+1 by omega,
      show n+1+2*j=(n+2*j)+1 by omega,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hj : ((n-j : ℕ):ℚ)=(n:ℚ)-j := Nat.cast_sub h
    have hn : (n:ℚ)+1+2*j ≠ 0 := by positivity
    have hn' : (((n-j:ℕ):ℚ)+1)≠0 := by positivity
    field_simp [fnz,hn,hn']
    push_cast
    rw [hj]
    ring
  · by_cases h' : j=n+1
    · subst j
      simp [F]
    · simp [F,h,show ¬j≤n+1 by omega]

private theorem stepJ (n j : ℕ) :
    F n (j+1) =
      -(((n:ℚ)-j)*(n+2*j+1)*(n+2*j+2))/(20*(j+1)^3)*F n j := by
  by_cases h : j+1≤n
  · have h' : j≤n := by omega
    have e : n-j=(n-(j+1))+1 := by omega
    simp only [F,if_pos h,if_pos h',show n+2*(j+1)=(n+2*j)+1+1 by omega,
      e,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hq : ((n-(j+1):ℕ):ℚ)=(n:ℚ)-(j+1) := by exact_mod_cast (Nat.cast_sub (R := ℚ) h)
    have hd : (((n-(j+1):ℕ):ℚ)+1)≠0 := by positivity
    field_simp [fnz,hd]
    push_cast
    rw [hq]
    ring
  · by_cases eq : j=n
    · subst j; simp [F]
    · simp [F,h,show ¬j≤n by omega]

private def c0 (n : ℚ) := -3*(n+1)*(n+2)^2
private def c1 (n : ℚ) := (n+1)*(99*n^2+257*n+200)
private def c2 (n : ℚ) := -40*(2*n+1)*(45*n^2+96*n+67)
private def c3 (n : ℚ) := 8000*(3*n^3+7*n-2)
private def c4 (n : ℚ) := 320000*(n-1)^2

/-- Certificate whose forward difference gives the five-term summand recurrence. -/
private def G (m j : ℕ) : ℚ :=
  let n : ℚ := m+2
  let x : ℚ := j
  let a := 6*(27*n^3+99*n^2+141*n+61)
  let b := 3*(27*n^4+99*n^3+69*n^2-83*n-64)
  let d : ℚ := m+4+2*x
  x^3*(a*x+b)/(d*(d-1)*(d-2)*(d-3))*F (m+4) j

set_option maxHeartbeats 2000000 in
private theorem telescope (m j : ℕ) :
    c0 (m+2)*F (m+4) j+c1 (m+2)*F (m+3) j+c2 (m+2)*F (m+2) j+
    c3 (m+2)*F (m+1) j+c4 (m+2)*F m j = G m (j+1)-G m j := by
  unfold G
  dsimp only
  rw [stepJ (m+4) j, stepN m j,stepN (m+1) j,stepN (m+2) j,stepN (m+3) j]
  push_cast
  have d1 : 0 < (m:ℚ)+4+2*j-1 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have d2 : 0 < (m:ℚ)+4+2*j-2 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have d3 : 0 < (m:ℚ)+4+2*j-3 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e1 : 0 < (m:ℚ)+4+2*(j+1)-1 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e2 : 0 < (m:ℚ)+4+2*(j+1)-2 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e3 : 0 < (m:ℚ)+4+2*(j+1)-3 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  unfold c0 c1 c2 c3 c4
  field_simp [d1.ne',d2.ne',d3.ne',e1.ne',e2.ne',e3.ne']
  ring

private def B (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n+1), F n j

private theorem choose_q (n k : ℕ) (h : k≤n) :
    (n.choose k : ℚ) = n.factorial/(k.factorial*(n-k).factorial : ℚ) := by
  apply (eq_div_iff (mul_ne_zero (fnz _) (fnz _))).mpr
  have e := Nat.choose_mul_factorial_mul_factorial h
  exact_mod_cast (by simpa only [mul_assoc] using e :
    n.choose k*(k.factorial*(n-k).factorial) = n.factorial)

private theorem B_inner (n : ℕ) :
    B n=(-1:ℚ)^n*OMA.S_oeis_a337247.inner n := by
  unfold B OMA.S_oeis_a337247.inner
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤n := by have := Finset.mem_range.mp hj; omega
  have sign : (-1:ℚ)^n*(-20:ℚ)^(n-j) = (-1:ℚ)^j*20^(n-j) := by
    calc
      _ = (-1:ℚ)^j*((-1:ℚ)^(n-j)*(-1:ℚ)^(n-j))*20^(n-j) := by
        conv_lhs => lhs; rw [show n=j+(n-j) by omega,pow_add]
        rw [show (-20:ℚ)=(-1)*20 by norm_num,mul_pow]
        ring
      _ = _ := by rw [←mul_pow]; norm_num
  simp only [F,if_pos h,choose_q n j h,
    choose_q (n+2*j) (2*j) (by omega),choose_q (2*j) j (by omega),
    show n+2*j-2*j=n by omega,show 2*j-j=j by omega]
  field_simp [fnz]
  linear_combination -sign

private theorem sum_extend (n m : ℕ) (h : n < m) :
    ∑ j ∈ Finset.range m, F n j = B n := by
  unfold B
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hsmall
  have hh : n < j := by simpa using hsmall
  simp [F,hh.not_ge]

private theorem recurrence (m : ℕ) :
    c0 (m+2)*B (m+4)+c1 (m+2)*B (m+3)+c2 (m+2)*B (m+2)+
    c3 (m+2)*B (m+1)+c4 (m+2)*B m = 0 := by
  have htel (l : ℕ) : ∑ j ∈ Finset.range l, (G m (j+1)-G m j) = G m l-G m 0 := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ,ih]; ring
  have h := Finset.sum_congr (s₁ := Finset.range (m+5)) rfl (fun j _ => telescope m j)
  rw [htel] at h
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [sum_extend _ _ (by omega),sum_extend _ _ (by omega),sum_extend _ _ (by omega),
    sum_extend _ _ (by omega),sum_extend _ _ (by omega)] at h
  simpa [G,F] using h

/-- Absolute coefficients after substituting the recurrence into its successor. -/
private def w0 (m : ℚ) : ℚ := 5841360+m*(8654628+m*(5257256+m*(1673875+m*(294065+m*(26937+m*(999))))))
private def w1 (m : ℚ) : ℚ := 538734400+m*(937682160+m*(674611560+m*(256793320+m*(54536040+m*(6126120+m*(284400))))))
private def w2 (m : ℚ) : ℚ := 2329344000+m*(4416640000+m*(3485072000+m*(1479016000+m*(354408000+m*(45144000+m*(2376000))))))
private def w3 (m : ℚ) : ℚ := 2383360000+m*(6451840000+m*(6152640000+m*(2514880000+m*(462400000+m*(31680000)))))
private def wd (m : ℚ) : ℚ := 43200+m*(64080+m*(39348+m*(12807+m*(2331+m*(225+m*(9))))))
private theorem recur2 (m : ℕ) :
    wd m*B (m+5) = -(w0 m)*B (m+3) - w1 m*B (m+2) + w2 m*B (m+1) + w3 m*B m := by
  have h := recurrence m
  have k := recurrence (m+1)
  push_cast at k
  unfold wd w0 w1 w2 w3 c0 c1 c2 c3 c4 at *
  linear_combination (norm := (unfold c1 c0; ring)) -(c1 ((m:ℚ)+3))*h + c0 ((m:ℚ)+2)*k

/-- The two-step recurrence preserves the geometric bound with base 36. -/
private theorem margin (m : ℕ) :
    w0 m*36^3+w1 m*36^2+w2 m*36+w3 m ≤ wd m*36^5 := by
  have e : wd m*36^5-(w0 m*36^3+w1 m*36^2+w2 m*36+w3 m) =
    1555164784640+(m:ℚ)*(2090195274752+(m:ℚ)*(1128028743552+(m:ℚ)*(307730405312+(m:ℚ)*(43326963776+(m:ℚ)*(2751801408+(m:ℚ)*(43467840)))))) := by unfold wd w0 w1 w2 w3; ring
  have h : 0 ≤ 1555164784640+(m:ℚ)*(2090195274752+(m:ℚ)*(1128028743552+(m:ℚ)*(307730405312+(m:ℚ)*(43326963776+(m:ℚ)*(2751801408+(m:ℚ)*(43467840)))))) := by positivity
  linarith only [e,h]

private theorem advance (m : ℕ)
    (h0 : |B m|≤(36:ℚ)^m/150)
    (h1 : |B (m+1)|≤(36:ℚ)^(m+1)/150)
    (h2 : |B (m+2)|≤(36:ℚ)^(m+2)/150)
    (h3 : |B (m+3)|≤(36:ℚ)^(m+3)/150) :
    |B (m+5)|≤(36:ℚ)^(m+5)/150 := by
  have p0 : 0 ≤ w0 m := by unfold w0; positivity
  have p1 : 0 ≤ w1 m := by unfold w1; positivity
  have p2 : 0 ≤ w2 m := by unfold w2; positivity
  have p3 : 0 ≤ w3 m := by unfold w3; positivity
  have pd : 0 < wd m := by unfold wd; positivity
  apply (le_of_mul_le_mul_left _ pd)
  calc
    wd m*|B (m+5)| = |wd m*B (m+5)| := by rw [abs_mul,abs_of_pos pd]
    _ ≤ w0 m*|B (m+3)|+w1 m*|B (m+2)|+w2 m*|B (m+1)|+w3 m*|B m| := by
      rw [recur2]
      have e1 := abs_add_le (-(w0 m)*B (m+3)) (-(w1 m*B (m+2)))
      rw [←sub_eq_add_neg] at e1
      have e2 := abs_add_le (-(w0 m)*B (m+3)-w1 m*B (m+2)) (w2 m*B (m+1))
      have e3 := abs_add_le (-(w0 m)*B (m+3)-w1 m*B (m+2)+w2 m*B (m+1)) (w3 m*B m)
      simp only [abs_mul,abs_neg,abs_of_nonneg p0,abs_of_nonneg p1,abs_of_nonneg p2,abs_of_nonneg p3] at e1 e2 e3
      linarith only [e1,e2,e3]
    _ ≤ w0 m*(36^(m+3)/150)+w1 m*(36^(m+2)/150)+w2 m*(36^(m+1)/150)+w3 m*(36^m/150) := by
      gcongr
    _ ≤ wd m*(36^(m+5)/150) := by
      have h := mul_le_mul_of_nonneg_right (margin m) (by positivity : 0 ≤ (36:ℚ)^m/150)
      simp only [pow_add]
      linarith only [h]

/-- Exact initial values, checked from the recurrence below. -/
private def reference (n : ℕ) : ℚ := ([1, 14, 10, -5080, -93350, 1372244, 92251216, 965592320, -49023422630, -1842695018500, -1822265468660, 1475115186367760, 35258671153510000, -440934029682378400, -40544896939651352000, -561585962758625351680, 22418962899951677136730, 1023615619974211422821900] : List ℚ).getD n 0

private theorem reference_eq (n : ℕ) (hn : n≤17) : B n=reference n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<4
    · interval_cases n <;> norm_num [B,F,reference,Finset.sum_range_succ,Nat.factorial]
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
      have r := recurrence m
      rw [ih (m+3) (by omega) (by omega),ih (m+2) (by omega) (by omega),
        ih (m+1) (by omega) (by omega),ih m (by omega) (by omega)] at r
      have checked : c0 (m+2)*reference (m+4)+c1 (m+2)*reference (m+3)+
          c2 (m+2)*reference (m+2)+c3 (m+2)*reference (m+1)+c4 (m+2)*reference m = 0 := by
        have hm : m≤13 := by omega
        interval_cases m <;> norm_num [reference,c0,c1,c2,c3,c4]
      have nz : c0 (m+2)≠0 := by unfold c0; positivity
      apply (mul_left_cancel₀ nz)
      linarith only [r,checked]

private theorem bound (k : ℕ) : |B (k+13)| ≤ (36:ℚ)^(k+13)/150 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<5
    · rw [reference_eq _ (by omega)]
      interval_cases k <;> norm_num [reference]
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+5 := ⟨k-5,by omega⟩
      exact advance (j+13) (ih j (by omega)) (ih (j+1) (by omega))
        (ih (j+2) (by omega)) (ih (j+3) (by omega))

private def point (n : ℕ) : ℚ :=
  (4*n+1)*((2*n).choose n : ℚ)*B n/160^n

private def runningSum (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, point k

private theorem original (n : ℕ) :
    a n=160^(n-1)*runningSum n/(n*((2*n).choose n : ℚ)) := by
  unfold a runningSum
  push_cast
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have lt := Finset.mem_range.mp hk
  have pw : (160:ℚ)^(n-1)=160^(n-1-k)*160^k := by rw [←pow_add,show n-1-k+k=n-1 by omega]
  unfold point
  rw [B_inner,pw]
  field_simp

/-- Bound for the tail starting at n, used through its exact first difference. -/
private def tail (n : ℕ) : ℚ := (40*n+370)*(9/10)^n/150

private theorem lower_point (n : ℕ) (hn : 13≤n) :
    -((4*(n:ℚ)+1)*(9/10)^n/150) ≤ point n := by
  have bn : |B n| ≤ (36:ℚ)^n/150 := by
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    exact bound k
  have bin : ((2*n).choose n:ℚ) ≤ (4:ℚ)^n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have h : |point n| ≤ (4*(n:ℚ)+1)*(9/10)^n/150 := by
    unfold point
    rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℚ)≤(4*n+1)*((2*n).choose n:ℚ) by positivity),
      abs_of_pos (show (0:ℚ)<160^n by positivity)]
    calc
      _ ≤ (4*(n:ℚ)+1)*4^n*(36^n/150)/160^n := by gcongr
      _ = _ := by
        rw [div_pow,show (9:ℚ)^n= (4^n*36^n)/(16:ℚ)^n by rw [←mul_pow,←div_pow]; norm_num]
        field_simp
        rw [show (160:ℚ)^n=16^n*10^n by rw [←mul_pow]; norm_num]
  exact (abs_le.mp h).1

private theorem small_partial (n : ℕ) (hn : 0<n) (hi : n≤13) :
    (n=13 → tail 13 < runningSum n) ∧ 0 < runningSum n := by
  have vals : runningSum n = ∑ k ∈ Finset.range n,
      (4*(k:ℚ)+1)*((2*k).choose k:ℚ)*reference k/160^k := by
    unfold runningSum point
    apply Finset.sum_congr rfl
    intro k hk
    rw [reference_eq _ (by have := Finset.mem_range.mp hk; omega)]
  rw [vals]
  interval_cases n <;> norm_num [tail,reference,Finset.sum_range_succ,Nat.choose]

private theorem positive_partial (n : ℕ) (hn : 0<n) : 0<runningSum n := by
  by_cases small : n≤13
  · exact (small_partial n hn small).2
  have margin_all (k : ℕ) : tail (k+13)<runningSum (k+13) := by
    induction k with
    | zero => exact (small_partial 13 (by decide) (by decide)).1 rfl
    | succ k ih =>
      let j := k+13
      have lo := lower_point j (by dsimp [j]; omega)
      have prev : tail j < runningSum j := ih
      change tail (j+1)<runningSum (j+1)
      have succ : runningSum (j+1)=runningSum j+point j := Finset.sum_range_succ _ _
      rw [succ]
      have eqn : tail (j+1) = tail j - (4*(j:ℚ)+1)*(9/10)^j/150 := by
        unfold tail
        push_cast
        rw [pow_succ]
        ring
      linarith only [eqn,lo,prev]
  obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
  have t : 0≤tail (k+13) := by unfold tail; positivity
  exact lt_of_le_of_lt t (margin_all k)

theorem positivity (n : ℕ) (hn : 1<n) : 0<a n := by
  rw [original]
  have ps := positive_partial n (by omega)
  have hc : (0:ℚ)<((2*n).choose n:ℚ) := by exact_mod_cast Nat.choose_pos (by omega : n≤2*n)
  have hq : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  positivity

end A337247Pos


namespace Reduction
open OMA.S_oeis_a337247

private theorem half_central (m : ℕ) :
    Nat.centralBinom (m+1) = 2*(2*m+1).choose m := by
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(m+1)=(m+1+m)+1 by omega,
    Nat.choose_succ_succ]
  have e := Nat.choose_symm_add (a := m+1) (b := m)
  rw [show m+1+m=2*m+1 by omega] at *
  change (2*m+1).choose m + (2*m+1).choose (m+1) = _
  rw [e]
  omega

private theorem half_parity (m : ℕ) :
    (2*m+1).choose m % 2 = 1 ↔ ∃ k : ℕ, m+1=2^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m=0
    · subst m; exact iff_of_true (by decide) ⟨0,rfl⟩
    have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2*m+1) (k := m) (p := 2)
    change _ % 2 = _ % 2 at luc
    rw [show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega] at luc
    by_cases par : m%2=0
    · rw [par] at luc
      have cent : 2 ∣ m.choose (m/2) := by
        have e := Nat.two_dvd_centralBinom_of_one_le (n := m/2) (by omega)
        simpa only [Nat.centralBinom_eq_two_mul_choose,show 2*(m/2)=m by omega] using e
      rw [Nat.choose_zero_right,one_mul,Nat.mod_eq_zero_of_dvd cent] at luc
      rw [luc]
      constructor
      · omega
      · rintro ⟨k,hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k => rw [pow_succ] at hk; omega
    · have par' : m%2=1 := by omega
      rw [par',Nat.choose_self,one_mul] at luc
      have eqm : m=2*(m/2)+1 := by omega
      rw [luc,show m.choose (m/2) = (2*(m/2)+1).choose (m/2) from congrArg (fun t => t.choose (m/2)) eqm,
        ih (m/2) (by omega)]
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨j+1,by rw [pow_succ]; omega⟩
      · rintro ⟨k,hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ j => exact ⟨j,by rw [pow_succ] at hk; omega⟩

private theorem inner_four (n : ℕ) :
    OMA.S_oeis_a337247.inner n ≡ ((n+2*n).choose (2*n) * (2*n).choose n : ℕ) [ZMOD 4] := by
  unfold OMA.S_oeis_a337247.inner
  rw [Finset.sum_range_succ]
  have rest : (4:ℤ) ∣ ∑ j ∈ Finset.range n,
      ((n.choose j * (n+2*j).choose (2*j) * (2*j).choose j : ℕ) : ℤ)*(-20:ℤ)^(n-j) := by
    apply Finset.dvd_sum
    intro j hj
    have e : 1≤n-j := by have := Finset.mem_range.mp hj; omega
    exact dvd_mul_of_dvd_right ((show (4:ℤ) ∣ -20 by decide).trans (dvd_pow_self _ (by omega))) _
  have h := Int.modEq_zero_iff_dvd.mpr rest
  simpa using h.add_right ((((n+2*n).choose (2*n) * (2*n).choose n : ℕ) : ℤ))

theorem inner_half (n : ℕ) (hn : 0<n) :
    ∃ t : ℤ, OMA.S_oeis_a337247.inner n = 2*t ∧ (Odd t ↔ ∃ k : ℕ, n=2^k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let M := (m+1+2*(m+1)).choose (2*(m+1))
  let C := (2*m+1).choose m
  have four := (Int.modEq_iff_dvd.mp (inner_four (m+1)))
  have e := half_central m
  change (2*(m+1)).choose (m+1) = 2*C at e
  change (4:ℤ) ∣ ((M * ((2*(m+1)).choose (m+1)) : ℕ) : ℤ) - OMA.S_oeis_a337247.inner (m+1) at four
  obtain ⟨z,hz⟩ := four
  rw [e] at hz
  push_cast at hz
  refine ⟨(M:ℤ)*C-2*z,by linarith only [hz],?_⟩
  have hc := half_parity m
  change C%2=1 ↔ _ at hc
  constructor
  · intro h
    apply hc.mp
    by_contra! he
    have ev : Even C := Nat.even_iff.mpr (by omega)
    obtain ⟨u,hu⟩ := ev
    rw [hu] at h
    obtain ⟨v,hv⟩ := h
    push_cast at hv
    have impossible : 2*((M:ℤ)*u-z-v)=1 := by linarith only [hv]
    omega
  · rintro ⟨k,hk⟩
    change m+1=2^k at hk
    have cm := hc.mpr ⟨k,hk⟩
    have luc := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := 2) (k := k) (a := 3) (b := 2)
    have mm : M%2=1 := by
      dsimp [M]
      rw [hk,show 2^k+2*2^k=2^k*3 by ring, mul_comm 2 (2^k)]
      exact luc
    obtain ⟨u,hu⟩ := Nat.odd_iff.mpr mm
    obtain ⟨v,hv⟩ := Nat.odd_iff.mpr cm
    refine ⟨2*(u:ℤ)*v+u+v-z,?_⟩
    rw [hu,hv]
    push_cast
    ring

private def term (n k : ℕ) : ℤ :=
  (-1:ℤ)^k*(4*k+1)*160^(n-1-k)*((2*k).choose k : ℤ)*OMA.S_oeis_a337247.inner k

private theorem recurrence (n : ℕ) (hn : 0 < n) :
    2*(2*(n:ℚ)+1)*a (n+1) = 160*n*a n+(-1:ℚ)^n*(4*n+1)*OMA.S_oeis_a337247.inner n := by
  have hs : (∑ k ∈ Finset.range (n+1), term (n+1) k) =
      160*(∑ k ∈ Finset.range n, term n k) +
      (-1:ℤ)^n*(4*n+1)*((2*n).choose n : ℤ)*OMA.S_oeis_a337247.inner n := by
    rw [Finset.sum_range_succ,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      simp only [term,show n+1-1-k=(n-1-k)+1 by omega,pow_succ]
      ring
    · simp [term]
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hs
  push_cast at hq
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (((2*n).choose n : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n≤2*n)).ne'
  have hden := Nat.succ_mul_centralBinom_succ n
  simp only [Nat.centralBinom_eq_two_mul_choose] at hden
  have hd := congrArg (fun z : ℕ => (z:ℚ)) hden
  push_cast at hd
  unfold a
  change 2*(2*(n:ℚ)+1)*((↑(∑ k ∈ Finset.range (n+1), term (n+1) k) : ℚ) /
    (↑(n+1) * ((2*(n+1)).choose (n+1) : ℚ))) =
    160*n*((↑(∑ k ∈ Finset.range n, term n k) : ℚ) /
    (↑n*((2*n).choose n : ℚ))) + _
  push_cast
  rw [hd]
  rw [hq]
  field_simp

theorem odd_representation (n : ℕ) (hn : 1<n) :
    ∃ d : ℕ, Odd d ∧ ∃ z : ℤ, (d:ℚ)*a n = z ∧
      (Odd z ↔ ∃ k : ℕ, n=2^k+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1,by decide,25,?_,iff_of_true (by decide) ⟨0,rfl⟩⟩
    norm_num [a,OMA.S_oeis_a337247.inner,Finset.sum_range_succ,Nat.choose]
  | succ n hn ih =>
    obtain ⟨d,hd,z,hz,_⟩ := ih
    obtain ⟨t,ht,hp⟩ := inner_half n (by omega)
    let u : ℤ := (-1:ℤ)^n*(4*n+1)*d
    have hu : Odd u := by
      dsimp [u]
      apply Odd.mul _ (by exact_mod_cast hd)
      exact Odd.mul ((show Odd (-1:ℤ) by decide).pow) ⟨2*n,by ring⟩
    have hrec := recurrence n (by omega)
    have htq := congrArg (fun i : ℤ => (i:ℚ)) ht
    push_cast at htq
    rw [htq] at hrec
    refine ⟨(2*n+1)*d,Odd.mul (show Odd (2*n+1) from ⟨n,rfl⟩) hd,80*n*z+u*t,?_,?_⟩
    · dsimp [u]
      push_cast
      linear_combination (d:ℚ)/2 * hrec + 80*(n:ℚ)*hz
    · have evenPart : Even (80*(n:ℤ)*z) := ⟨40*n*z,by ring⟩
      simp only [Int.odd_add',evenPart,iff_true,Int.odd_mul,hu,true_and,hp]
      constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by omega⟩


/-- At the first power of a prime dividing the next odd recurrence denominator,
the integer numerator vanishes modulo that prime. -/
def H1 : Prop := ∀ n : ℕ, 1<n → ∀ z : ℤ, OMA.S_oeis_a337247.a n=z →
  ∀ p : ℕ, p.Prime → p ∣ 2*n+1 →
    (p:ℤ) ∣ 80*(n:ℤ)*z+(-1:ℤ)^n*(4*n+1)*(OMA.S_oeis_a337247.inner n/2)

/-- Cancellation lifts through each further prime power present in that denominator. -/
def H2 : Prop := ∀ n : ℕ, 1<n → ∀ z : ℤ, OMA.S_oeis_a337247.a n=z →
  ∀ p k : ℕ, p.Prime → 0<k → p^(k+1) ∣ 2*n+1 →
    (p:ℤ)^k ∣ 80*(n:ℤ)*z+(-1:ℤ)^n*(4*n+1)*(OMA.S_oeis_a337247.inner n/2) →
    (p:ℤ)^(k+1) ∣ 80*(n:ℤ)*z+(-1:ℤ)^n*(4*n+1)*(OMA.S_oeis_a337247.inner n/2)

theorem integer_step (base : H1) (lift : H2) (n : ℕ) (hn : 1<n)
    (z : ℤ) (hz : a n=z) : ∃ y : ℤ, a (n+1)=y := by
  let W : ℤ := 80*(n:ℤ)*z+(-1:ℤ)^n*(4*n+1)*(OMA.S_oeis_a337247.inner n/2)
  have whole : 2*n+1 ∣ W.natAbs := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp
    induction k with
    | zero => simp
    | succ k ih =>
      intro dv
      rw [←Int.natCast_dvd]
      push_cast
      cases k with
      | zero => simpa only [Nat.zero_add,pow_one,W] using base n hn z hz p hp (by simpa only [Nat.zero_add,pow_one] using dv)
      | succ j =>
        apply lift n hn z hz p (j+1) hp (by omega) dv
        have small := ih ((pow_dvd_pow p (by omega : j+1≤j+1+1)).trans dv)
        exact_mod_cast Int.natCast_dvd.mpr small
  obtain ⟨y,hy⟩ := Int.natCast_dvd.mpr whole
  obtain ⟨t,ht,_⟩ := inner_half n (by omega)
  have half : OMA.S_oeis_a337247.inner n/2=t := by rw [ht]; omega
  have hr := recurrence n (by omega)
  rw [hz,ht] at hr
  push_cast at hr
  have he := congrArg (fun s : ℤ => (s:ℚ)) hy
  dsimp [W] at he
  rw [half] at he
  push_cast at he
  refine ⟨y,?_⟩
  apply (mul_left_cancel₀ (show 2*(2*(n:ℚ)+1)≠0 by positivity))
  linear_combination hr+2*he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337247.main := by
  intro base lift n hn
  have integral : ∀ k : ℕ, 1<k → ∃ z : ℤ, a k=z := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨25,by norm_num [a,OMA.S_oeis_a337247.inner,Finset.sum_range_succ,Nat.choose]⟩
    | succ k hk ih => obtain ⟨z,hz⟩ := ih; exact integer_step base lift k hk z hz
  obtain ⟨z,hz⟩ := integral n hn
  have pos := A337247Pos.positivity n hn
  rw [hz] at pos
  have ip : 0<z := by exact_mod_cast pos
  obtain ⟨d,hd,v,hv,hpar⟩ := odd_representation n hn
  rw [hz] at hv
  have e : (d:ℤ)*z=v := by exact_mod_cast hv
  have dodd : Odd (d:ℤ) := by exact_mod_cast hd
  simp only [←e,Int.odd_mul,dodd,true_and] at hpar
  refine ⟨z.toNat,by omega,hz.trans ?_,?_⟩
  · rw [←Int.cast_natCast,Int.toNat_of_nonneg ip.le]
  · convert hpar using 1
    have convertOdd : Odd (z.toNat : ℤ) ↔ Odd z := by rw [Int.toNat_of_nonneg ip.le]
    exact_mod_cast convertOdd

end Reduction

-- Step oeis-a337247.R1.H1: hypothesis H1 of reduction oeis-a337247.R1 (A337247, Z.-W. Sun)
-- Credit: @MK-Henry
--
-- Both hypotheses of the reduction follow from one fact: 4 a(n) is an integer for every n >= 1 (four_a).
-- Indeed (2n+1) a(n+1) = 80 n a(n) + (-1)^n (4n+1) inner(n)/2 =: W, so 2n+1 divides 4W, hence W (dvd_W).
--
-- Proof that 4 a(n) is an integer. Put w_n = (-1)^n inner(n). Then
--   (2n+1) a(n+1) = 80 n a(n) + (2n + 1/2) w_n,   a(1) = 1/2            (a_rec)
-- and w_n is the constant term of M^n for the Laurent polynomial
--   M = 20 (1+p) - (1+p)^3 b / p^2,   b = q + 2 + 1/q                    (W_inner).
--  (i)  Certificate. On the surface W^2 = M - 40 (40 = 160/4) there are R, S with
--         (M - 40)(theta_p R + theta_q S) - (1/2)(R theta_p M + S theta_q M) = M/2 + 20.
--       Their poles lie on three curves, conjugate over the cubic field Q(e), e^3 + 7e^2 + 8e + 4 = 0:
--         b = 4 (p+e)^2 / (1+p)^2,
--         R = -1 + sum_e k_e (2p+1+e)(p+f)(p+e) / (p (1+p)^2 (b - lam_e)),
--         S = -(q - 1/q) sum_e k_e (p+f) / (2 (1+p) (b - lam_e)),
--       f = -1 - e/2, k_e = (6/5)(3 + 6e + e^2). It gives a(n) = constant term of (1/2 + theta_p R + theta_q S) M^(n-1).
--  (ii) No power series are needed: 1/(b - lam_e) is expanded in powers of 1/M and cut off, which leaves
--       Laurent polynomials. With MM = p^2 M, Mt = its value on the curve and G_n = sum_{k<n} Mt^k MM^(n-1-k)
--       the truncated certificate identity (Psi) is proved by induction on n as an identity of polynomials in
--       p, b, e modulo the cubic (Psi_succ, Psi_cub); the algebra is done in any commutative ring with the two
--       derivations p d/dp and d/db.
--  (iii) The constant term is the functional lam: p^m b^i -> [m = s] C(2i,i) on Z[e][p,b]; it kills
--       p d/dp - s and the image of f -> (b-2) f + b (b-4) df/db (lam_thp, lam_Dbb). The sum over the three
--       conjugates is the functional tr on Z[e] with tr(k_e e^j) = v_j = 0, -12, 60, ... (integers), which
--       kills the multiples of the cubic (tr_cub).
--  Hence beta_n = tr lam_(2n+1)(AA G_n) is an integer with (2n+3) beta_(n+1) = 80 (n+1) beta_n
--  - 4 (n+1)(w_(n+1) + 40 w_n) (beta_rec'), and 4 a(n+1) = 2 w_n - beta_n (four_a).

namespace Certificate

section Cert

theorem der_ofNat {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] (D : Derivation S R R) (n : ℕ)
    [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : R) = 0 := by
  rw [← Nat.cast_ofNat]
  exact D.map_natCast n

variable {R : Type*} [CommRing R]

/-- p^2 M: the Laurent polynomial M = 20(1+p) - (1+p)^3 b / p^2, cleared of its denominator. -/
def MM (p b : R) : R := 20 * p ^ 2 * (1 + p) - (1 + p) ^ 3 * b
/-- The value of p^2 M on the curve b = 4 (p+e)^2 / (1+p)^2. -/
def Mt (p e : R) : R := (1 + p) * (20 * p ^ 2 - 4 * (p + e) ^ 2)
def T2 (p e : R) : R := 2 * ((2 * p + 1 + e) * (2 * p - 2 - e) * (p + e) * (1 + p))
def SS (p e : R) : R := (2 * p - 2 - e) * (1 + p) ^ 2
def AA (p e : R) : R := 2*p*e^3 + 2*e^3 + 4*p^2*e^2 + 10*p*e^2 + 6*e^2 + 6*p^3*e + 16*p^2*e + 14*p*e + 4*e + 4*p^4 + 8*p^3 + 8*p^2 + 4*p
def cub (e : R) : R := e ^ 3 + 7 * e ^ 2 + 8 * e + 4
def dT2 (p e : R) : R := -2*p*e^3 - 4*p^2*e^2 - 8*p*e^2 + 24*p^3*e - 4*p^2*e - 14*p*e + 32*p^4 + 12*p^3 - 16*p^2 - 4*p
def dMt (p e : R) : R := -4*p*e^2 - 16*p^2*e - 8*p*e + 48*p^3 + 32*p^2
def dMM (p b : R) : R := -3*p^3*b - 6*p^2*b - 3*p*b + 60*p^3 + 40*p^2
def Gp (p b e : R) : R := 3 * (T2 p e + AA p e) - dT2 p e + p * SS p e * (b - 2)
def PP (p b e : R) : R := -Gp p b e
def q1 (p e : R) : R := -8*p^2*e^2 - 8*p*e^2 - 56*p^3*e - 56*p^2*e - 48*p^4 - 48*p^3
def PP0 (p b : R) : R := -2*p^4*b - 2*p^3*b + 2*p^2*b + 2*p*b - 20*p^3 - 20*p^2
def PP1 (p b : R) : R := p^3*b + 2*p^2*b + p*b - 20*p^3 - 50*p^2
def PP2 (p : R) : R := -10*p^2
def QQ (p b : R) : R := 12 * p * (20 * p ^ 2 - (1 + p) ^ 2 * b)

lemma id1 (p b e : R) : -(T2 p e * dMM p b) + 2 * T2 p e * MM p b + p * (b * (b - 4)) * (-(1 + p) ^ 3) * SS p e
    + 2 * AA p e * MM p b - 80 * p ^ 2 * AA p e = (MM p b - Mt p e) * Gp p b e + cub e * q1 p e := by
  unfold T2 dMM MM SS AA Mt Gp cub q1 dT2 T2 AA SS
  ring

lemma id2 (p e : R) : 2 * Mt p e * (T2 p e + AA p e) - T2 p e * dMt p e - 80 * p ^ 2 * AA p e = cub e * q1 p e := by
  unfold T2 dMt Mt AA cub q1
  ring

lemma idP (p b e : R) : PP p b e = PP0 p b + e * PP1 p b + e ^ 2 * PP2 p + cub e * (-2 * p) := by
  unfold PP Gp T2 AA dT2 SS PP0 PP1 PP2 cub
  ring

lemma idQ (p b : R) : -12 * PP1 p b + 60 * PP2 p = QQ p b := by
  unfold PP1 PP2 QQ
  ring

lemma idQ2 (p b : R) : QQ p b = 4 * (3 * p * MM p b - p * dMM p b + 40 * p ^ 3) := by
  unfold QQ MM dMM
  ring

/-- G_n = sum_{k<n} Mt^k MM^(n-1-k). -/
def Gs (p b e : R) : ℕ → R
  | 0 => 0
  | n + 1 => MM p b * Gs p b e n + Mt p e ^ n

lemma Gs_mul (p b e : R) (n : ℕ) : (MM p b - Mt p e) * Gs p b e n = MM p b ^ n - Mt p e ^ n := by
  induction n with
  | zero => simp [Gs]
  | succ n ih =>
    have h : Gs p b e (n + 1) = MM p b * Gs p b e n + Mt p e ^ n := rfl
    rw [h, pow_succ, pow_succ]
    linear_combination MM p b * ih

lemma Gs_pred (p b e : R) (n : ℕ) :
    (n : R) * MM p b * Gs p b e (n - 1) = (n : R) * (Gs p b e n - Mt p e ^ (n - 1)) := by
  rcases n with _ | n
  · simp
  · have h : Gs p b e (n + 1) = MM p b * Gs p b e n + Mt p e ^ n := rfl
    rw [h, Nat.add_sub_cancel]
    ring

variable {S : Type*} [CommRing S] [Algebra S R]

lemma der_MM (Dp : Derivation S R R) (p b : R) (hp : Dp p = p) (hb : Dp b = 0) : Dp (MM p b) = dMM p b := by
  unfold MM dMM
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hp, hb, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma derb_MM (Db : Derivation S R R) (p b : R) (hp : Db p = 0) (hb : Db b = 1) : Db (MM p b) = -(1 + p) ^ 3 := by
  unfold MM
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hp, hb, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma der_Mt (Dp : Derivation S R R) (p e : R) (hp : Dp p = p) (he : Dp e = 0) : Dp (Mt p e) = dMt p e := by
  unfold Mt dMt
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hp, he, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma derb_Mt (Db : Derivation S R R) (p e : R) (hp : Db p = 0) (he : Db e = 0) : Db (Mt p e) = 0 := by
  unfold Mt
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hp, he, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma der_T2 (Dp : Derivation S R R) (p e : R) (hp : Dp p = p) (he : Dp e = 0) : Dp (T2 p e) = dT2 p e := by
  unfold T2 dT2
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hp, he, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

lemma derb_SS (Db : Derivation S R R) (p e : R) (hp : Db p = 0) (he : Db e = 0) : Db (SS p e) = 0 := by
  unfold SS
  (simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hp, he, der_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]) <;> ring

/-- The truncated certificate, times p^(2n+1). It is a multiple of the cubic polynomial of e. -/
def Psi (Dp Db : Derivation S R R) (p b e : R) (n : ℕ) : R :=
  -Dp (T2 p e * Gs p b e n) + (2 * (n : R) + 1) * (T2 p e * Gs p b e n)
    + p * ((b - 2) * (SS p e * Gs p b e n) + b * (b - 4) * Db (SS p e * Gs p b e n))
    + (2 * (n : R) + 1) * (AA p e * Gs p b e n) - 80 * (n : R) * p ^ 2 * (AA p e * Gs p b e (n - 1))
    + (n : R) * (MM p b ^ (n - 1) * PP p b e)

lemma Psi_succ (Dp Db : Derivation S R R) (p b e : R) (hpp : Dp p = p) (hpb : Dp b = 0) (hpe : Dp e = 0)
    (hbp : Db p = 0) (hbb : Db b = 1) (hbe : Db e = 0) (n : ℕ) :
    Psi Dp Db p b e (n + 1) = MM p b * Psi Dp Db p b e n
      + cub e * (q1 p e * Gs p b e n + (n : R) * Mt p e ^ (n - 1) * q1 p e) := by
  have hG : Gs p b e (n + 1) = MM p b * Gs p b e n + Mt p e ^ n := rfl
  have e1 : Dp (T2 p e * Gs p b e (n + 1)) = MM p b * Dp (T2 p e * Gs p b e n)
      + T2 p e * Gs p b e n * dMM p b + dT2 p e * Mt p e ^ n
      + (n : R) * (T2 p e * Mt p e ^ (n - 1) * dMt p e) := by
    rw [hG, show T2 p e * (MM p b * Gs p b e n + Mt p e ^ n) = MM p b * (T2 p e * Gs p b e n)
      + T2 p e * Mt p e ^ n by ring, map_add, Dp.leibniz (MM p b) (T2 p e * Gs p b e n), Dp.leibniz (T2 p e) (Mt p e ^ n),
      Derivation.leibniz_pow, der_MM Dp p b hpp hpb, der_T2 Dp p e hpp hpe, der_Mt Dp p e hpp hpe]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  have e2 : Db (SS p e * Gs p b e (n + 1)) = MM p b * Db (SS p e * Gs p b e n)
      + SS p e * Gs p b e n * (-(1 + p) ^ 3) := by
    rw [hG, show SS p e * (MM p b * Gs p b e n + Mt p e ^ n) = MM p b * (SS p e * Gs p b e n)
      + SS p e * Mt p e ^ n by ring, map_add, Db.leibniz (MM p b) (SS p e * Gs p b e n), Db.leibniz (SS p e) (Mt p e ^ n),
      Derivation.leibniz_pow, derb_MM Db p b hbp hbb, derb_SS Db p e hbp hbe, derb_Mt Db p e hbp hbe]
    simp only [smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero]
  have r1 := Gs_mul p b e n
  have r2 := Gs_pred p b e n
  have r3 : (n : R) * Mt p e ^ n = (n : R) * Mt p e * Mt p e ^ (n - 1) := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have r4 : (n : R) * MM p b ^ n = (n : R) * MM p b * MM p b ^ (n - 1) := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have i1 := id1 p b e
  have i2 := id2 p e
  have hPP : PP p b e = -Gp p b e := rfl
  have hGp : Gp p b e = 3 * (T2 p e + AA p e) - dT2 p e + p * SS p e * (b - 2) := rfl
  unfold Psi
  rw [e1, e2, hG]
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination Gp p b e * r1 + 80 * p ^ 2 * AA p e * r2 + 2 * (T2 p e + AA p e) * r3 + PP p b e * r4
    + Gs p b e n * i1 + (n : R) * Mt p e ^ (n - 1) * i2
    + MM p b ^ n * hPP - Mt p e ^ n * hGp

theorem Psi_cub (Dp Db : Derivation S R R) (p b e : R) (hpp : Dp p = p) (hpb : Dp b = 0) (hpe : Dp e = 0)
    (hbp : Db p = 0) (hbb : Db b = 1) (hbe : Db e = 0) (n : ℕ) : ∃ c : R, Psi Dp Db p b e n = cub e * c := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [Psi, Gs]
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨MM p b * c + (q1 p e * Gs p b e n + (n : R) * Mt p e ^ (n - 1) * q1 p e), ?_⟩
    rw [Psi_succ Dp Db p b e hpp hpb hpe hbp hbb hbe, hc]
    ring

end Cert

section Functional

open MvPolynomial

/-- The constant term functional: p^m b^i -> [m = s] C(2i,i). It computes the constant term of p^(-s) F,
where b = q + 2 + 1/q. -/
noncomputable def lam (A : Type*) [CommRing A] (s : ℕ) : MvPolynomial (Fin 2) A →ₗ[A] A :=
  (basisMonomials (Fin 2) A).constr A (fun d => if d 0 = s then ((d 1).centralBinom : A) else 0)

lemma lam_monomial (A : Type*) [CommRing A] (s : ℕ) (d : Fin 2 →₀ ℕ) (c : A) :
    lam A s (monomial d c) = c * (if d 0 = s then ((d 1).centralBinom : A) else 0) := by
  have h : (monomial d c : MvPolynomial (Fin 2) A) = c • (basisMonomials (Fin 2) A) d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, lam, (basisMonomials (Fin 2) A).constr_basis, smul_eq_mul]

lemma lam_X0 (A : Type*) [CommRing A] (s : ℕ) (F : MvPolynomial (Fin 2) A) :
    lam A (s + 1) (X 0 * F) = lam A s F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d c =>
    have h0 : ((Finsupp.single (0 : Fin 2) 1 + d : Fin 2 →₀ ℕ)) 0 = d 0 + 1 := by simp [add_comm]
    have h1 : ((Finsupp.single (0 : Fin 2) 1 + d : Fin 2 →₀ ℕ)) 1 = d 1 := by simp
    rw [X, monomial_mul, one_mul, lam_monomial, lam_monomial, h0, h1]
    simp only [add_left_inj]
  | add F G hF hG => rw [mul_add, map_add, map_add, hF, hG]

lemma lam_X0sq (A : Type*) [CommRing A] (s : ℕ) (F : MvPolynomial (Fin 2) A) :
    lam A (s + 2) (X 0 ^ 2 * F) = lam A s F := by
  rw [pow_two, mul_assoc, show s + 2 = (s + 1) + 1 from rfl, lam_X0, lam_X0]

lemma lam_thp (A : Type*) [CommRing A] (s : ℕ) (F : MvPolynomial (Fin 2) A) :
    lam A s (X 0 * pderiv 0 F) = (s : A) * lam A s F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [pderiv_monomial, X, monomial_mul, one_mul, lam_monomial, lam_monomial]
    have h1 : ((Finsupp.single (0 : Fin 2) 1 + (d - Finsupp.single 0 1) : Fin 2 →₀ ℕ)) 1 = d 1 := by simp
    rw [h1]
    by_cases hd : d 0 = 0
    · rw [hd]
      by_cases hs : (0 : ℕ) = s
      · subst hs; simp
      · simp [hs]
    · have h0 : ((Finsupp.single (0 : Fin 2) 1 + (d - Finsupp.single 0 1) : Fin 2 →₀ ℕ)) 0 = d 0 := by
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      rw [h0]
      by_cases hs : d 0 = s
      · rw [if_pos hs, hs]; ring
      · rw [if_neg hs]; ring
  | add F G hF hG => rw [map_add, mul_add, map_add, map_add, hF, hG, mul_add]

lemma lam_natCast_mul (A : Type*) [CommRing A] (s k : ℕ) (F : MvPolynomial (Fin 2) A) :
    lam A s ((k : MvPolynomial (Fin 2) A) * F) = (k : A) * lam A s F := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

lemma lam_Dbb (A : Type*) [CommRing A] (s : ℕ) (F : MvPolynomial (Fin 2) A) :
    lam A s ((X 1 - 2) * F + X 1 * (X 1 - 4) * pderiv 1 F) = 0 := by
  induction F using MvPolynomial.induction_on' with
  | monomial d c =>
    have e : (X 1 - 2) * monomial d c + X 1 * (X 1 - 4) * pderiv 1 (monomial d c)
        = X 1 * monomial d c - ((2 : ℕ) : MvPolynomial (Fin 2) A) * monomial d c
          + X 1 * (X 1 * pderiv 1 (monomial d c))
          - ((4 : ℕ) : MvPolynomial (Fin 2) A) * (X 1 * pderiv 1 (monomial d c)) := by
      push_cast; ring
    rw [e, map_sub, map_add, map_sub, lam_natCast_mul, lam_natCast_mul, pderiv_monomial, X, monomial_mul,
      monomial_mul, monomial_mul, one_mul, one_mul, lam_monomial, lam_monomial, lam_monomial, lam_monomial]
    have a0 : ((Finsupp.single (1 : Fin 2) 1 + d : Fin 2 →₀ ℕ)) 0 = d 0 := by simp
    have a1 : ((Finsupp.single (1 : Fin 2) 1 + d : Fin 2 →₀ ℕ)) 1 = d 1 + 1 := by simp [add_comm]
    have b0 : ((Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 0 = d 0 := by simp
    have b1 : ((Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) : Fin 2 →₀ ℕ)) 1 = 1 + (d 1 - 1) := by simp
    have c0 : ((Finsupp.single (1 : Fin 2) 1 + (Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1)) : Fin 2 →₀ ℕ)) 0 = d 0 := by
      simp
    have c1 : ((Finsupp.single (1 : Fin 2) 1 + (Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1)) : Fin 2 →₀ ℕ)) 1
        = 1 + (1 + (d 1 - 1)) := by simp
    rw [a0, a1, b0, b1, c0, c1]
    by_cases hs : d 0 = s
    · simp only [if_pos hs]
      rcases Nat.eq_zero_or_pos (d 1) with hj | hj
      · have h2 : Nat.centralBinom 1 = 2 := by decide
        rw [hj]
        simp [Nat.centralBinom_zero, h2]
        try ring
      · obtain ⟨k, hk⟩ : ∃ k, d 1 = k + 1 := ⟨d 1 - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, show 1 + (1 + k) = k + 1 + 1 by ring, show 1 + k = k + 1 by ring]
        have h := congrArg (Nat.cast : ℕ → A) (Nat.succ_mul_centralBinom_succ (k + 1))
        push_cast at h
        push_cast
        linear_combination c * h
    · simp [if_neg hs]
  | add F G hF hG =>
    have e : (X 1 - 2) * (F + G) + X 1 * (X 1 - 4) * pderiv 1 (F + G)
        = ((X 1 - 2) * F + X 1 * (X 1 - 4) * pderiv 1 F) + ((X 1 - 2) * G + X 1 * (X 1 - 4) * pderiv 1 G) := by
      rw [map_add]; ring
    rw [e, map_add, hF, hG, add_zero]

lemma lam_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : ℕ) (F : MvPolynomial (Fin 2) A) :
    lam B s (map φ F) = φ (lam A s F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [map_monomial, lam_monomial, lam_monomial, map_mul]
    by_cases hs : d 0 = s
    · simp [hs]
    · simp [hs]
  | add F G hF hG => rw [map_add, map_add, map_add, map_add, hF, hG]

lemma lam_XX (A : Type*) [CommRing A] (s a i : ℕ) (c : A) :
    lam A s (C c * X 0 ^ a * X 1 ^ i) = c * (if a = s then (i.centralBinom : A) else 0) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_apply, monomial_mul, monomial_mul, lam_monomial]
  have h0 : ((0 + Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) i : Fin 2 →₀ ℕ)) 0 = a := by simp
  have h1 : ((0 + Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) i : Fin 2 →₀ ℕ)) 1 = i := by simp
  rw [h0, h1]
  ring

end Functional

section Trace

open Polynomial

/-- v_j = trace of k_e e^j over the three roots e of e^3 + 7e^2 + 8e + 4, k_e = (6/5)(3 + 6e + e^2). -/
def vseq : ℕ → ℤ
  | 0 => 0
  | 1 => -12
  | 2 => 60
  | (n + 3) => -7 * vseq (n + 2) - 8 * vseq (n + 1) - 4 * vseq n

noncomputable def tr : ℤ[X] →ₗ[ℤ] ℤ := (Polynomial.basisMonomials ℤ).constr ℤ vseq

lemma tr_monomial (j : ℕ) (a : ℤ) : tr (monomial j a) = a * vseq j := by
  have h : (monomial j a : ℤ[X]) = a • (Polynomial.basisMonomials ℤ) j := by
    rw [Polynomial.coe_basisMonomials, Polynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, tr, (Polynomial.basisMonomials ℤ).constr_basis, smul_eq_mul]

lemma tr_cub (c : ℤ[X]) : tr ((X ^ 3 + 7 * X ^ 2 + 8 * X + 4) * c) = 0 := by
  induction c using Polynomial.induction_on' with
  | add F G hF hG => rw [mul_add, map_add, hF, hG, add_zero]
  | monomial j a =>
    have e : ((X : ℤ[X]) ^ 3 + 7 * X ^ 2 + 8 * X + 4) * monomial j a
        = monomial (j + 3) a + (7 : ℤ) • monomial (j + 2) a + (8 : ℤ) • monomial (j + 1) a
          + (4 : ℤ) • monomial j a := by
      have h1 : (X : ℤ[X]) * monomial j a = monomial (j + 1) a := by
        have := X_pow_mul_monomial 1 j a
        rwa [pow_one] at this
      rw [add_mul, add_mul, add_mul, X_pow_mul_monomial, mul_assoc, X_pow_mul_monomial, mul_assoc, h1]
      simp only [zsmul_eq_mul, Int.cast_ofNat]
    rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, tr_monomial, tr_monomial, tr_monomial,
      tr_monomial]
    have hv : vseq (j + 3) = -7 * vseq (j + 2) - 8 * vseq (j + 1) - 4 * vseq j := by
      rw [vseq]
    rw [hv]
    simp only [smul_eq_mul]
    ring

lemma tr_C (z : ℤ) : tr (C z) = 0 := by
  rw [← monomial_zero_left, tr_monomial]; simp [vseq]

lemma tr_X_mul_C (z : ℤ) : tr (X * C z) = -12 * z := by
  rw [mul_comm, C_mul_X_eq_monomial, tr_monomial]; simp [vseq]; ring

lemma tr_Xsq_mul_C (z : ℤ) : tr (X ^ 2 * C z) = 60 * z := by
  rw [mul_comm, C_mul_X_pow_eq_monomial, tr_monomial]; simp [vseq]; ring

lemma tr_natCast_mul (k : ℕ) (x : ℤ[X]) : tr ((k : ℤ[X]) * x) = (k : ℤ) * tr x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

end Trace

section Main

open MvPolynomial OMA.S_oeis_a337247

abbrev RR := MvPolynomial (Fin 2) (Polynomial ℤ)
abbrev R0 := MvPolynomial (Fin 2) ℤ

/-- The root e of the cubic, as a constant of the coefficient ring ℤ[e]. -/
noncomputable def eR : RR := C Polynomial.X

/-- theta_p = p d/dp. -/
noncomputable def Dp : Derivation (Polynomial ℤ) RR RR := (X 0 : RR) • pderiv 0
/-- d/db. -/
noncomputable def Db : Derivation (Polynomial ℤ) RR RR := pderiv 1
noncomputable def Dp0 : Derivation ℤ R0 R0 := (X 0 : R0) • pderiv 0

lemma Dp_apply (F : RR) : Dp F = X 0 * pderiv 0 F := rfl
lemma Db_apply (F : RR) : Db F = pderiv 1 F := rfl
lemma Dp0_apply (F : R0) : Dp0 F = X 0 * pderiv 0 F := rfl

lemma Dp_p : Dp (X 0 : RR) = X 0 := by rw [Dp_apply, pderiv_X_self, mul_one]
lemma Dp_b : Dp (X 1 : RR) = 0 := by rw [Dp_apply]; simp [pderiv_X]
lemma Dp_e : Dp eR = 0 := by rw [Dp_apply, eR, pderiv_C, mul_zero]
lemma Db_p : Db (X 0 : RR) = 0 := by rw [Db_apply]; simp [pderiv_X]
lemma Db_b : Db (X 1 : RR) = 1 := by rw [Db_apply, pderiv_X_self]
lemma Db_e : Db eR = 0 := by rw [Db_apply, eR, pderiv_C]
lemma Dp0_p : Dp0 (X 0 : R0) = X 0 := by rw [Dp0_apply, pderiv_X_self, mul_one]
lemma Dp0_b : Dp0 (X 1 : R0) = 0 := by rw [Dp0_apply]; simp [pderiv_X]

/-- Constant term, then trace. -/
noncomputable def L (s : ℕ) (F : RR) : ℤ := tr (lam (Polynomial ℤ) s F)

lemma L_add (s : ℕ) (F G : RR) : L s (F + G) = L s F + L s G := by simp [L]
lemma L_sub (s : ℕ) (F G : RR) : L s (F - G) = L s F - L s G := by simp [L]
lemma L_neg (s : ℕ) (F : RR) : L s (-F) = -L s F := by simp [L]
lemma L_nat (s k : ℕ) (F : RR) : L s ((k : RR) * F) = (k : ℤ) * L s F := by
  rw [L, lam_natCast_mul, tr_natCast_mul, L]
lemma L_thp (s : ℕ) (F : RR) : L s (Dp F) = (s : ℤ) * L s F := by
  rw [L, Dp_apply, lam_thp, tr_natCast_mul, L]
lemma L_Dbb (s : ℕ) (F : RR) : L (s + 1) (X 0 * ((X 1 - 2) * F + X 1 * (X 1 - 4) * Db F)) = 0 := by
  rw [L, lam_X0, Db_apply, lam_Dbb, map_zero]
lemma L_X0sq (s : ℕ) (F : RR) : L (s + 2) (X 0 ^ 2 * F) = L s F := by
  rw [L, lam_X0sq, L]

lemma cub_eR : cub eR = C (Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 8 * Polynomial.X + 4) := by
  simp only [cub, eR, map_add, map_mul, map_pow, map_ofNat]

lemma L_cub (s : ℕ) (c : RR) : L s (cub eR * c) = 0 := by
  rw [L, cub_eR, C_mul', map_smul, smul_eq_mul, tr_cub]

lemma L_map (s : ℕ) (F : R0) : L s (map Polynomial.C F) = 0 := by
  rw [L, lam_map, tr_C]

lemma L_e_map (s : ℕ) (F : R0) : L s (eR * map Polynomial.C F) = -12 * lam ℤ s F := by
  rw [L, eR, C_mul', map_smul, smul_eq_mul, lam_map, tr_X_mul_C]

lemma L_esq_map (s : ℕ) (F : R0) : L s (eR ^ 2 * map Polynomial.C F) = 60 * lam ℤ s F := by
  rw [L, eR, ← map_pow, C_mul', map_smul, smul_eq_mul, lam_map, tr_Xsq_mul_C]

lemma map_MM : map Polynomial.C (MM (X 0 : R0) (X 1)) = MM (X 0 : RR) (X 1) := by simp [MM]

lemma L_PP (s : ℕ) (H : R0) :
    L s (map Polynomial.C H * PP (X 0) (X 1) eR) = lam ℤ s (H * QQ (X 0) (X 1)) := by
  have h0 : PP0 (X 0 : RR) (X 1) = map Polynomial.C (PP0 (X 0 : R0) (X 1)) := by
    simp [PP0]
    try ring
  have h1 : PP1 (X 0 : RR) (X 1) = map Polynomial.C (PP1 (X 0 : R0) (X 1)) := by
    simp [PP1]
    try ring
  have h2 : PP2 (X 0 : RR) = map Polynomial.C (PP2 (X 0 : R0)) := by
    simp [PP2]
    try ring
  have hx : map Polynomial.C H * PP (X 0) (X 1) eR
      = map Polynomial.C (H * PP0 (X 0) (X 1)) + eR * map Polynomial.C (H * PP1 (X 0) (X 1))
        + eR ^ 2 * map Polynomial.C (H * PP2 (X 0)) + cub eR * (map Polynomial.C H * (-2 * X 0)) := by
    rw [idP, h0, h1, h2, map_mul, map_mul, map_mul]
    ring
  have hq : H * QQ (X 0) (X 1) = (-12 : ℤ) • (H * PP1 (X 0) (X 1)) + (60 : ℤ) • (H * PP2 (X 0)) := by
    rw [← idQ]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [hx, L_add, L_add, L_add, L_map, L_e_map, L_esq_map, L_cub, hq, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- beta_n: the constant term of p^(-2n-1) AA G_n, summed over the three conjugates. -/
noncomputable def beta (n : ℕ) : ℤ := L (2 * n + 1) (AA (X 0) eR * Gs (X 0) (X 1) eR n)

/-- W_n = the constant term of M^n. -/
noncomputable def Wn (n : ℕ) : ℤ := lam ℤ (2 * n) (MM (X 0 : R0) (X 1) ^ n)

lemma L_Psi (m : ℕ) : L (2 * m + 3) (Psi Dp Db (X 0) (X 1) eR (m + 1))
    = (2 * (m : ℤ) + 3) * beta (m + 1) - 80 * ((m : ℤ) + 1) * beta m
      + ((m : ℤ) + 1) * lam ℤ (2 * m + 3) (MM (X 0 : R0) (X 1) ^ m * QQ (X 0) (X 1)) := by
  have hb1 : beta (m + 1) = L (2 * m + 3) (AA (X 0) eR * Gs (X 0) (X 1) eR (m + 1)) := rfl
  have hb0 : beta m = L (2 * m + 1) (AA (X 0) eR * Gs (X 0) (X 1) eR m) := rfl
  have c1 : (2 * (((m + 1 : ℕ) : RR)) + 1) = ((2 * m + 3 : ℕ) : RR) := by push_cast; ring
  have c2 : ∀ F : RR, 80 * (((m + 1 : ℕ) : RR)) * X 0 ^ 2 * F = ((80 * (m + 1) : ℕ) : RR) * (X 0 ^ 2 * F) := by
    intro F; push_cast; ring
  have t3 := L_Dbb (2 * m + 2) (SS (X 0) eR * Gs (X 0) (X 1) eR (m + 1))
  have t5 := L_X0sq (2 * m + 1) (AA (X 0) eR * Gs (X 0) (X 1) eR m)
  have t6 := L_PP (2 * m + 3) (MM (X 0 : R0) (X 1) ^ m)
  rw [map_pow, map_MM] at t6
  unfold Psi
  rw [Nat.add_sub_cancel, c1, c2, L_add, L_sub, L_add, L_add, L_add, L_neg, L_thp, L_nat, L_nat, L_nat, L_nat,
    t6, hb1, hb0]
  have t3' : L (2 * m + 3) (X 0 * ((X 1 - 2) * (SS (X 0) eR * Gs (X 0) (X 1) eR (m + 1))
      + X 1 * (X 1 - 4) * Db (SS (X 0) eR * Gs (X 0) (X 1) eR (m + 1)))) = 0 := t3
  have t5' : L (2 * m + 3) (X 0 ^ 2 * (AA (X 0) eR * Gs (X 0) (X 1) eR m))
      = L (2 * m + 1) (AA (X 0) eR * Gs (X 0) (X 1) eR m) := t5
  rw [t3', t5']
  push_cast
  ring

lemma beta_rec (m : ℕ) : (2 * (m : ℤ) + 3) * beta (m + 1) = 80 * ((m : ℤ) + 1) * beta m
    - ((m : ℤ) + 1) * lam ℤ (2 * m + 3) (MM (X 0 : R0) (X 1) ^ m * QQ (X 0) (X 1)) := by
  obtain ⟨c, hc⟩ := Psi_cub Dp Db (X 0) (X 1) eR Dp_p Dp_b Dp_e Db_p Db_b Db_e (m + 1)
  have h := L_Psi m
  rw [hc, L_cub] at h
  linarith

lemma W_Q (m : ℕ) : ((m : ℤ) + 1) * lam ℤ (2 * m + 3) (MM (X 0 : R0) (X 1) ^ m * QQ (X 0) (X 1))
    = 4 * ((m : ℤ) + 1) * (Wn (m + 1) + 40 * Wn m) := by
  have hW1 : Wn (m + 1) = lam ℤ (2 * m + 2) (MM (X 0 : R0) (X 1) ^ (m + 1)) := rfl
  have hW0 : Wn m = lam ℤ (2 * m) (MM (X 0 : R0) (X 1) ^ m) := rfl
  have hd : Dp0 (MM (X 0 : R0) (X 1) ^ (m + 1))
      = ((m + 1 : ℕ) : R0) * (MM (X 0 : R0) (X 1) ^ m * dMM (X 0) (X 1)) := by
    rw [Derivation.leibniz_pow, der_MM Dp0 (X 0) (X 1) Dp0_p Dp0_b, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]
  have h1 : lam ℤ (2 * m + 2) (Dp0 (MM (X 0 : R0) (X 1) ^ (m + 1))) = ((2 * m + 2 : ℕ) : ℤ) * Wn (m + 1) := by
    rw [Dp0_apply, lam_thp, hW1]
  rw [hd, lam_natCast_mul] at h1
  have e : MM (X 0 : R0) (X 1) ^ m * QQ (X 0) (X 1)
      = (4 : ℤ) • ((3 : ℤ) • (X 0 * MM (X 0 : R0) (X 1) ^ (m + 1))
          - X 0 * (MM (X 0 : R0) (X 1) ^ m * dMM (X 0) (X 1))
          + (40 : ℤ) • (X 0 * (X 0 ^ 2 * MM (X 0 : R0) (X 1) ^ m))) := by
    rw [idQ2, pow_succ]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have s1 : lam ℤ (2 * m + 3) (X 0 * MM (X 0 : R0) (X 1) ^ (m + 1)) = Wn (m + 1) := by
    rw [hW1]; exact lam_X0 ℤ (2 * m + 2) _
  have s2 : lam ℤ (2 * m + 3) (X 0 * (MM (X 0 : R0) (X 1) ^ m * dMM (X 0) (X 1)))
      = lam ℤ (2 * m + 2) (MM (X 0 : R0) (X 1) ^ m * dMM (X 0) (X 1)) := lam_X0 ℤ (2 * m + 2) _
  have s3 : lam ℤ (2 * m + 3) (X 0 * (X 0 ^ 2 * MM (X 0 : R0) (X 1) ^ m)) = Wn m := by
    rw [hW0]
    have := lam_X0 ℤ (2 * m + 2) (X 0 ^ 2 * MM (X 0 : R0) (X 1) ^ m)
    rw [lam_X0sq] at this
    exact this
  rw [e, map_smul, map_add, map_sub, map_smul, map_smul, s1, s2, s3]
  simp only [smul_eq_mul]
  push_cast at h1
  linear_combination (-4) * h1

/-- The recursion of beta. -/
lemma beta_rec' (m : ℕ) : (2 * (m : ℤ) + 3) * beta (m + 1) = 80 * ((m : ℤ) + 1) * beta m
    - 4 * ((m : ℤ) + 1) * (Wn (m + 1) + 40 * Wn m) := by
  rw [beta_rec, W_Q]

lemma beta_zero : beta 0 = 0 := by
  simp [beta, Gs, L]

end Main

section Final

open MvPolynomial OMA.S_oeis_a337247

lemma term_expand (n i : ℕ) (hi : i ≤ n) :
    ((-(1 + X 0) ^ 3 * X 1) ^ i * (20 * X 0 ^ 2 * (1 + X 0)) ^ (n - i) * ((n.choose i : ℕ) : R0) : R0)
    = ∑ m ∈ Finset.range (n + 2 * i + 1),
        C ((-1 : ℤ) ^ i * 20 ^ (n - i) * (n.choose i) * ((n + 2 * i).choose m))
          * X 0 ^ (2 * (n - i) + m) * X 1 ^ i := by
  have h1 : ((-(1 + X 0) ^ 3 * X 1) ^ i * (20 * X 0 ^ 2 * (1 + X 0)) ^ (n - i) * ((n.choose i : ℕ) : R0) : R0)
      = C ((-1 : ℤ) ^ i * 20 ^ (n - i) * (n.choose i)) * X 0 ^ (2 * (n - i)) * X 1 ^ i
        * (X 0 + 1) ^ (n + 2 * i) := by
    have hexp : n + 2 * i = 3 * i + (n - i) := by omega
    have gen : ∀ (u x y c : R0), ((-1) * (u ^ 3 * y)) ^ i * (20 * x ^ 2 * u) ^ (n - i) * c
        = (-1) ^ i * 20 ^ (n - i) * c * x ^ (2 * (n - i)) * y ^ i * (u ^ (3 * i) * u ^ (n - i)) := by
      intro u x y c; ring
    rw [hexp, pow_add, show (-(1 + X 0) ^ 3 * X 1 : R0) = (-1) * ((1 + X 0) ^ 3 * X 1) by ring,
      gen (1 + X 0) (X 0) (X 1) _, add_comm (1 : R0) (X 0)]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]
  rw [h1, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat, one_pow, mul_one]
  ring

/-- W_n is the sequence of the statement, up to sign. -/
lemma W_inner (n : ℕ) : Wn n = (-1) ^ n * inner n := by
  have key : (MM (X 0 : R0) (X 1)) = (-(1 + X 0) ^ 3 * X 1) + 20 * X 0 ^ 2 * (1 + X 0) := by
    unfold MM; ring
  unfold Wn OMA.S_oeis_a337247.inner
  rw [key, add_pow, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [term_expand n i hi', map_sum]
  simp only [lam_XX]
  rw [Finset.sum_eq_single (2 * i)]
  · rw [if_pos (by omega)]
    have hc : (Nat.centralBinom i : ℤ) = ((2 * i).choose i : ℤ) := rfl
    have hs : ((-1 : ℤ) ^ (n - i)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn : (-1 : ℤ) ^ n = (-1) ^ i * (-1) ^ (n - i) := by
      rw [← pow_add]; congr 1; omega
    have h20 : (-20 : ℤ) ^ (n - i) = (-1) ^ (n - i) * 20 ^ (n - i) := by
      rw [← mul_pow]; norm_num
    rw [hc, hn, h20]
    push_cast
    linear_combination (-((-1 : ℤ) ^ i * 20 ^ (n - i) * (n.choose i) * ((n + 2 * i).choose (2 * i))
      * ((2 * i).choose i))) * hs
  · intro m _ hm
    rw [if_neg (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The recursion of the sequence: (2n+1) 4a(n+1) = 80 n 4a(n) + 2 (4n+1) w_n. -/
lemma a_rec (n : ℕ) : (2 * (n : ℚ) + 1) * (4 * a (n + 1)) =
    80 * (n : ℚ) * (4 * a n) + 2 * (4 * (n : ℚ) + 1) * (((-1) ^ n * inner n : ℤ) : ℚ) := by
  have hS : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ k * (4 * k + 1) * 160 ^ ((m + 1) - 1 - k) * ((2 * k).choose k : ℤ) * inner k : ℤ)) =
      160 * (∑ k ∈ Finset.range m, ((-1 : ℤ) ^ k * (4 * k + 1) * 160 ^ (m - 1 - k) * ((2 * k).choose k : ℤ) * inner k : ℤ)) +
      (-1 : ℤ) ^ m * (4 * m + 1) * ((2 * m).choose m : ℤ) * inner m := by
    intro m
    rw [Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show m + 1 - 1 - k = (m - 1 - k) + 1 by omega, pow_succ]
      ring
    · rw [show m + 1 - 1 - m = 0 by omega, pow_zero]
      ring
  have ha : ∀ m : ℕ, a m = ((∑ k ∈ Finset.range m, ((-1 : ℤ) ^ k * (4 * k + 1) * 160 ^ (m - 1 - k) * ((2 * k).choose k : ℤ) * inner k : ℤ) : ℤ) : ℚ) /
        ((m : ℚ) * ((2 * m).choose m : ℚ)) := by
    intro m
    rfl
  rcases n with _ | j
  · rw [ha 1, ha 0]
    simp [OMA.S_oeis_a337247.inner]
    try norm_num
  · have hcb : (Nat.centralBinom (j + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.centralBinom_ne_zero (j + 1)
    have hD2 : ((j + 1 + 1 : ℕ) : ℚ) * ((2 * (j + 1 + 1)).choose (j + 1 + 1) : ℚ) =
        2 * (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ) := by
      have h := Nat.succ_mul_centralBinom_succ (j + 1)
      have hq : ((j + 1 + 1 : ℕ) : ℚ) * (Nat.centralBinom (j + 1 + 1) : ℚ) =
          2 * (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ) := by
        exact_mod_cast h
      have hc2 : ((2 * (j + 1 + 1)).choose (j + 1 + 1) : ℚ) = (Nat.centralBinom (j + 1 + 1) : ℚ) := rfl
      rw [hc2]
      exact hq
    have hD1 : ((j + 1 : ℕ) : ℚ) * ((2 * (j + 1)).choose (j + 1) : ℚ) =
        ((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ) := by
      have hc1 : ((2 * (j + 1)).choose (j + 1) : ℚ) = (Nat.centralBinom (j + 1) : ℚ) := rfl
      rw [hc1]
      push_cast
      ring
    have hne2 : 2 * (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ) ≠ 0 :=
      mul_ne_zero (by positivity) hcb
    have hne1 : ((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ) ≠ 0 :=
      mul_ne_zero (by positivity) hcb
    have h2 : a (j + 1 + 1) * (2 * (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ)) =
        ((∑ k ∈ Finset.range (j + 1 + 1), ((-1 : ℤ) ^ k * (4 * k + 1) * 160 ^ ((j + 1 + 1) - 1 - k) * ((2 * k).choose k : ℤ) * inner k : ℤ) : ℤ) : ℚ) := by
      rw [ha (j + 1 + 1), hD2, div_mul_cancel₀ _ hne2]
    have h1 : a (j + 1) * (((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ)) =
        ((∑ k ∈ Finset.range (j + 1), ((-1 : ℤ) ^ k * (4 * k + 1) * 160 ^ ((j + 1) - 1 - k) * ((2 * k).choose k : ℤ) * inner k : ℤ) : ℤ) : ℚ) := by
      rw [ha (j + 1), hD1, div_mul_cancel₀ _ hne1]
    have hSq := congrArg (fun z : ℤ => (z : ℚ)) (hS (j + 1))
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hSq
    have hcbdef : ((2 * (j + 1)).choose (j + 1) : ℚ) = (Nat.centralBinom (j + 1) : ℚ) := rfl
    rw [hcbdef] at hSq
    apply mul_left_cancel₀ hcb
    push_cast
    push_cast at h1 h2 hSq
    linear_combination 2 * h2 - 320 * h1 + 2 * hSq

/-- 4 a(n+1) = 2 W_n - beta_n is an integer. -/
theorem four_a (n : ℕ) : (4 : ℚ) * a (n + 1) = ((2 * Wn n - beta n : ℤ) : ℚ) := by
  induction n with
  | zero =>
    have h := a_rec 0
    rw [← W_inner 0] at h
    rw [beta_zero]
    push_cast at h ⊢
    norm_num at h ⊢
    linarith
  | succ m ih =>
    have h := a_rec (m + 1)
    have hb := beta_rec' m
    rw [ih, ← W_inner (m + 1)] at h
    have hbq : (2 * (m : ℚ) + 3) * (beta (m + 1) : ℚ) = 80 * ((m : ℚ) + 1) * (beta m : ℚ)
        - 4 * ((m : ℚ) + 1) * ((Wn (m + 1) : ℚ) + 40 * (Wn m : ℚ)) := by
      exact_mod_cast hb
    have hne : (2 * ((m + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [h]
    push_cast
    linear_combination hbq

/-- The integer W = 80 n a(n) + (-1)^n (4n+1) inner(n)/2 is divisible by 2n+1. -/
theorem dvd_W (n : ℕ) (hn : 0 < n) (z t : ℤ) (hz : a n = z) (ht : inner n = 2 * t) :
    ((2 * n + 1 : ℕ) : ℤ) ∣ 80 * (n : ℤ) * z + (-1 : ℤ) ^ n * (4 * n + 1) * t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := a_rec (m + 1)
  rw [four_a (m + 1), hz, ht] at h
  have hi : ((2 * (m + 1) + 1 : ℕ) : ℤ) * (2 * Wn (m + 1) - beta (m + 1))
      = (80 * ((m + 1 : ℕ) : ℤ) * z + (-1 : ℤ) ^ (m + 1) * (4 * ((m + 1 : ℕ) : ℤ) + 1) * t) * 4 := by
    have : (((2 * (m + 1) + 1 : ℕ) : ℤ) * (2 * Wn (m + 1) - beta (m + 1)) : ℚ)
        = ((80 * ((m + 1 : ℕ) : ℤ) * z + (-1 : ℤ) ^ (m + 1) * (4 * ((m + 1 : ℕ) : ℤ) + 1) * t) * 4 : ℚ) := by
      push_cast
      push_cast at h
      linear_combination h
    exact_mod_cast this
  have hco : IsCoprime ((2 * (m + 1) + 1 : ℕ) : ℤ) 4 := by
    have h2 : IsCoprime ((2 * (m + 1) + 1 : ℕ) : ℤ) 2 := ⟨1, -((m : ℤ) + 1), by push_cast; ring⟩
    have : (4 : ℤ) = 2 * 2 := by norm_num
    rw [this]
    exact h2.mul_right h2
  exact hco.dvd_of_dvd_mul_right (Dvd.intro _ hi)

end Final
end Certificate

theorem leafH1 : Reduction.H1 := by
  intro n hn z hz p _ hpd
  obtain ⟨t, ht, -⟩ := Reduction.inner_half n (by omega)
  have hdiv : OMA.S_oeis_a337247.inner n / 2 = t := by
    rw [ht]; exact Int.mul_ediv_cancel_left t (by norm_num)
  rw [hdiv]
  have h := Certificate.dvd_W n (by omega) z t hz ht
  have hp' : (p : ℤ) ∣ ((2 * n + 1 : ℕ) : ℤ) := by exact_mod_cast hpd
  exact hp'.trans h

theorem leafH2 : Reduction.H2 := by
  intro n hn z hz p k _ _ hpd _
  obtain ⟨t, ht, -⟩ := Reduction.inner_half n (by omega)
  have hdiv : OMA.S_oeis_a337247.inner n / 2 = t := by
    rw [ht]; exact Int.mul_ediv_cancel_left t (by norm_num)
  rw [hdiv]
  have h := Certificate.dvd_W n (by omega) z t hz ht
  have hp' : ((p : ℤ) ^ (k + 1)) ∣ ((2 * n + 1 : ℕ) : ℤ) := by exact_mod_cast hpd
  exact hp'.trans h

end OMA.P_oeis_a337247

theorem OMA.solution : type_of% @OMA.S_oeis_a337247.main :=
  OMA.P_oeis_a337247.Reduction.main OMA.P_oeis_a337247.leafH1 OMA.P_oeis_a337247.leafH2
