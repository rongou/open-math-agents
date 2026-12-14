import OMAReductions.R_oeis_a391205_R1_H1_R3
import Mathlib

/-! A391205 (Robert Israel, https://oeis.org/A391205). This narrows the
odd-unit step of https://github.com/lefttosolve2/open-math-agents/pull/249127.
The digit-extraction lemma is from the earlier reduction by @ellisjr.
The left-sided interval here has fixed relative width at every power of ten.
The sparse list of leading blocks is defined without using any suffix. -/

namespace OMA.R_oeis_a391205_R1_H1_R3_H1_R1.SevenNearTen
open Finset

theorem drop_succ (u x : ℝ) (k : ℕ) :
    (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) (k+1) = (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) k + u*x^k := by
  simp [ sum_range_succ, mul_add]

/-- At one of two adjacent decimal scales the normalized drop lands in (2,3]. -/
theorem crossing {u x : ℝ} (hu : 1 ≤ u) (hut : u ≤ 10)
    (hx : 124/125 ≤ x) (hxt : x ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧
      ((2 < (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) k ∧ (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) k ≤ 3) ∨ (20 < (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) k ∧ (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) k ≤ 30)) := by
  have x0 : 0 ≤ x := by linarith
  have u0 : 0 ≤ u := by linarith
  have d2 : (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) 2 = u*(1+x) := by norm_num [ sum_range_succ]
  by_cases small : (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) 2 ≤ 3
  · by_cases two : 2 < (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) 2
    · exact ⟨2, by decide, by decide, Or.inl ⟨two,small⟩⟩
    · have hxs : x^2 ≤ x := by nlinarith [mul_nonneg x0 (sub_nonneg.mpr hxt)]
      have hs : 2*x^2 ≤ 1+x := by linarith
      have step := mul_le_mul_of_nonneg_left hs u0
      have xmin : (124/125:ℝ)^2 ≤ x^2 := by gcongr
      have d3 := drop_succ u x 2
      refine ⟨3, by decide, by decide, Or.inl ⟨?_,?_⟩⟩
      · rw [d3,d2]; nlinarith [mul_nonneg (sub_nonneg.mpr hu) x0,
            mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg x)]
      · rw [d3,d2]; rw [d2] at two; nlinarith
  · have large : 20 < (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) 14 := by
      have fact : (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) 14 = (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) 2 * (∑ i ∈ range 7, (x^2)^i) := by
        norm_num [sum_range_succ] <;> ring
      have lb : (∑ i ∈ range 7, ((124/125:ℝ)^2)^i) ≤ ∑ i ∈ range 7, (x^2)^i := by
        apply sum_le_sum; intro i _; gcongr
      have hsum : (20/3:ℝ) < ∑ i ∈ range 7, (x^2)^i := lt_of_lt_of_le (by norm_num [sum_range_succ]) lb
      rw [fact]
      nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge small)) (sub_pos.mpr hsum)]
    classical
    let P := fun k : ℕ => 20 < (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) k
    have hex : ∃ k, P k := ⟨14,large⟩
    let k := Nat.find hex
    have hk : P k := Nat.find_spec hex
    have k14 : k ≤ 14 := Nat.find_min' hex large
    have kz : 0 < k := by
      by_contra! h
      have e : k=0 := by omega
      norm_num [P,e] at hk
    have prev : ¬ P (k-1) := Nat.find_min hex (show k-1 < k by omega)
    have step := drop_succ u x (k-1)
    rw [show k-1+1=k by omega] at step
    have inc := mul_le_mul_of_nonneg_left (pow_le_one₀ x0 hxt (n:=k-1)) u0
    exact ⟨k,kz,k14,Or.inr ⟨hk,by dsimp [P] at prev; linarith⟩⟩
end OMA.R_oeis_a391205_R1_H1_R3_H1_R1.SevenNearTen

namespace OMA.R_oeis_a391205_R1_H1_R3_H1_R1.SevenNearTen

lemma drop_eq {B m t u x : ℝ} (hb : B*x=m) (hu : t*u=B-m) (l : ℕ) :
    t*B^l*(fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) (l+1) = B^(l+1)-m^(l+1) := by
  induction l with
  | zero => simpa [] using hu
  | succ l ih =>
    have e : B^(l+1)*x^(l+1) = m^(l+1) := by rw [← mul_pow,hb]
    rw [drop_succ u x (l+1)]
    calc
      _ = B * (t*B^l*(fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) (l+1)) + (t*u)*(B^(l+1)*x^(l+1)) := by ring
      _ = _ := by rw [ih,e,hu]; ring

/-- Turn the strict lower endpoint and closed upper endpoint of the drop
interval into one decimal digit, allowing any exponent of ten for the scale. -/
lemma quotient_seven {B m s z l : ℕ} (hB : B=10*s*z) (hpos : 0<B) (hs : 0<s)
    (lo : (2:ℝ)*s*(B:ℝ)^l < (B:ℝ)^(l+1)-(m:ℝ)^(l+1))
    (hi : (B:ℝ)^(l+1)-(m:ℝ)^(l+1) ≤ 3*s*(B:ℝ)^l) :
    m^(l+1)/(s*B^l)%10=7 := by
  let T := s*B^l
  have tpos : 0<T := Nat.mul_pos hs (pow_pos hpos _)
  have hz : 0<z := by by_contra! h; simp [show z=0 by omega] at hB; omega
  have bpow : (B:ℝ)^(l+1)=(10*(z:ℝ))*T := by
    simp only [T,hB,pow_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
  have tr : (T:ℝ)=s*(B:ℝ)^l := by simp [T]
  have z3 : 3≤10*z := by omega
  have ge : (10*z-3)*T ≤ m^(l+1) := by
    exact_mod_cast (show (((10*z-3:ℕ):ℝ)*T) ≤ (m:ℝ)^(l+1) by
      rw [Nat.cast_sub z3]; push_cast; rw [bpow] at hi; rw [tr] at hi ⊢; linarith)
  have lt : m^(l+1)<(10*z-3+1)*T := by
    exact_mod_cast (show (m:ℝ)^(l+1)<((10*z-3+1:ℕ):ℝ)*T by
      rw [Nat.cast_add,Nat.cast_sub z3]; push_cast; rw [bpow] at lo; rw [tr] at lo ⊢; linarith)
  have eq : m^(l+1)/T=10*z-3 :=
    Nat.le_antisymm (by simpa only [Nat.lt_succ_iff] using (Nat.div_lt_iff_lt_mul tpos).mpr lt)
      ((Nat.le_div_iff_mul_le tpos).mpr ge)
  change m^(l+1)/T%10=7
  rw [eq]; omega

end OMA.R_oeis_a391205_R1_H1_R3_H1_R1.SevenNearTen

namespace OMA.R_oeis_a391205_R1_H1_R3_H1_R1.SevenNearTen
/-- Every positive integer strictly below a power B of ten and within B/125
of it has a seven in one of its first fourteen powers. -/
theorem below_decade {j m : ℕ} (hm : m < 10^j) (hnear : 125*(10^j-m) ≤ 10^j) :
    ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ m^k / 10^i % 10 = 7 := by
  let B : ℕ := 10^j
  let h := B-m
  have hh : 0<h := Nat.sub_pos_of_lt hm
  let a := Nat.log 10 h
  let t : ℕ := 10^a
  have ht : 0<t := pow_pos (by decide) _
  have tl : t≤h := Nat.pow_log_le_self _ hh.ne'
  have th : h<10*t := by
    simpa [t,a,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<10) h
  have hnb : 125*h ≤ B := hnear
  have jm : h+m=B := Nat.sub_add_cancel hm.le
  have bpos : 0<B := by dsimp [B]; positivity
  have two : a+2≤j := by
    by_contra! contra
    have le : B≤10*t := by
      calc
        B ≤ 10^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = _ := by simp [t,pow_succ,Nat.mul_comm]
    omega
  let x : ℝ := m/B
  let u : ℝ := h/t
  have rb : (0:ℝ)<B := by exact_mod_cast bpos
  have rt : (0:ℝ)<t := by exact_mod_cast ht
  have sumh : (h:ℝ)+m=B := by exact_mod_cast jm
  have bmul : (B:ℝ)*x=m := by dsimp [x]; field_simp
  have umul : (t:ℝ)*u=(B:ℝ)-m := by dsimp [u]; field_simp; linarith
  have one : 1≤u := (le_div_iff₀ rt).mpr (by simpa using (show (t:ℝ)≤h by exact_mod_cast tl))
  have ten : u≤10 := (div_le_iff₀ rt).mpr (by exact_mod_cast th.le)
  have nx : 124/125≤x := (le_div_iff₀ rb).mpr (by
    have : 125*(h:ℝ)≤B := by exact_mod_cast hnb
    linarith)
  have ox : x≤1 := (div_le_iff₀ rb).mpr (by simpa using (show (m:ℝ)≤B by exact_mod_cast hm.le))
  obtain ⟨k,kp,bound,cases⟩ := crossing one ten nx ox
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have dropval := drop_eq bmul umul l
  have Tpos : 0<(t:ℝ)*(B:ℝ)^l := by positivity
  have tr : (t:ℝ) = (10:ℝ)^a := by simp [t]
  have castpow (v : ℕ) : ((10^v:ℕ):ℝ) = (10:ℝ)^v := by norm_cast
  have atScale (d : ℕ) (hd : a+d+1≤j)
      (lo : 2*(10:ℝ)^d < (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) (l+1)) (hi : (fun k : ℕ => u * ∑ i ∈ Finset.range k, x^i) (l+1) ≤ 3*(10:ℝ)^d) :
      m^(l+1)/10^(a+d+j*l)%10=7 := by
    have split : B=10*10^(a+d)*10^(j-(a+d+1)) := by
      calc
        B = 10^((a+d+1)+(j-(a+d+1))) := by exact congrArg (fun e : ℕ => 10^e) (by omega : j = a+d+1+(j-(a+d+1)))
        _ = _ := by rw [pow_add,pow_succ]; ring
    have q := quotient_seven (m:=m) (l:=l) split bpos (by positivity)
    have low := mul_lt_mul_of_pos_left lo Tpos
    have high := mul_le_mul_of_nonneg_left hi Tpos.le
    rw [dropval] at low high
    have sc : ((10^(a+d):ℕ):ℝ) = (t:ℝ)*(10:ℝ)^d := by rw [castpow (a+d),pow_add,←tr]
    have Q := q (by rw [sc]; change 2*((t:ℝ)*(10:ℝ)^d)*(B:ℝ)^l < _; nlinarith only [low])
      (by rw [sc]; change _ ≤ 3*((t:ℝ)*(10:ℝ)^d)*(B:ℝ)^l; nlinarith only [high])
    simpa only [B,pow_add,pow_mul] using Q
  rcases cases with c|c
  · exact ⟨l+1,a+0+j*l,kp,bound,atScale 0 (by omega) (by simpa using c.1) (by simpa using c.2)⟩
  · exact ⟨l+1,a+1+j*l,kp,bound,atScale 1 (by omega) (by norm_num; exact c.1) (by norm_num; exact c.2)⟩
end OMA.R_oeis_a391205_R1_H1_R3_H1_R1.SevenNearTen

namespace OMA.R_oeis_a391205_R1_H1_R3_H1_R1

/-- If the lower and upper powers share a whole integer quotient, its final
digit is inherited by every base in the decimal interval, at any scale. -/
theorem common_quotient {m d k i : ℕ} (kp : 0<k)
    (same : (m/10^d)^k/10^i = ((m/10^d+1)^k-1)/10^i)
    (seven : (m/10^d)^k/10^i%10=7) : m^k/10^(d*k+i)%10=7 := by
  let s : ℕ := 10^d
  let a := m/s
  have sp : 0<s := pow_pos (by decide) _
  have top : m<(a+1)*s := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self _)
  have st : 0<s^k := pow_pos sp _
  have left : a^k ≤ m^k/s^k := by
    apply (Nat.le_div_iff_mul_le st).mpr
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self m s) _
  have right : m^k/s^k < (a+1)^k := by
    apply (Nat.div_lt_iff_lt_mul st).mpr
    rw [←mul_pow]
    exact Nat.pow_lt_pow_left top kp.ne'
  have lo := Nat.div_le_div_right (c:=10^i) left
  have up := Nat.div_le_div_right (c:=10^i) (show m^k/s^k≤(a+1)^k-1 by omega)
  change a^k/10^i=((a+1)^k-1)/10^i at same
  have eq := Nat.le_antisymm (up.trans_eq same.symm) lo
  simpa only [s,pow_add,pow_mul,Nat.div_div_eq_div_mul] using (show m^k/s^k/10^i%10=7 by rw [eq]; exact seven)

/-- Finite odd-unit range of the original digit problem. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m < 10^12 → m%2=1 → m%10≠5 →
    ∃ k, k≤14 ∧ 7 ∈ Nat.digits 10 (m^k)

/-- The large range, screened by the first six decimal digits, the existing
six-digit suffix screen, and a scale-invariant, one-sided decade interval. -/
def H2 : Prop := ∀ m : ℕ, 10 ^ 12 ≤ m → m%2=1 → m%10≠5 →
    (∀ d k i : ℕ, m / 10^d < 10^6 → 0<k → k≤14 → (m/10^d)^k/10^i%10=7 →
      (m/10^d)^k/10^i ≠ ((m/10^d+1)^k-1)/10^i) →
    (∀ k, k≤14 → ∀ i, i≤5 → m^k/10^i%10 ≠ 7) →
    (∀ j : ℕ, 2≤j → (10:ℤ)^j ≤ 196*((m:ℤ)-10^j)^2) →
    (∀ j : ℕ, m<10^j → 10^j < 125*(10^j-m)) →
    ∃ k, k≤14 ∧ 7 ∈ Nat.digits 10 (m^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H1_R3.H1 := by
  intro small big m hm odd unit tail near
  by_cases sm : m<10^12
  · exact small m hm sm odd unit
  by_contra miss
  have none : ¬∃ k i : ℕ, k≤14 ∧ m^k/10^i%10=7 := by
    rintro ⟨k,i,hk,h⟩
    exact miss ⟨k,hk,OMA.R_oeis_a391205_R1.mem7 i _ h⟩
  apply miss (big m (by omega) odd unit ?_ tail near ?_)
  · intro d k i _ kp hk seven eq
    exact none ⟨k,d*k+i,hk,common_quotient kp eq seven⟩
  · intro j hj
    by_contra! h
    obtain ⟨k,i,_,hk,hi⟩ := SevenNearTen.below_decade hj h
    exact none ⟨k,i,hk,hi⟩
end OMA.R_oeis_a391205_R1_H1_R3_H1_R1
