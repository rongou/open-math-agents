import OMAStatements.S_oeis_a248139
import Mathlib
-- Credit: @Aranduil
-- Thanks to @Katsurado (desk note 809920) for the r=1 witness criterion.
-- The reflection is Lemma 2.6 of F. Jarvis and H. A. Verrill, Ramanujan J. 22 (2010), 171–186.
open Finset
namespace OMA.R_oeis_a248139_R1
open OMA.S_oeis_a248139

lemma choose_row (n k : ℕ) :
    ((n:ℚ)+1)*(n.choose k:ℚ) = ((n:ℚ)+1-k)*((n+1).choose k:ℚ) := by
  by_cases hk : k ≤ n+1
  · have h := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub hk] at h
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<k),
        Nat.choose_eq_zero_of_lt (by omega : n+1<k)]
    simp

lemma choose_col (n k : ℕ) :
    ((k:ℚ)+1)*(n.choose (k+1):ℚ) = ((n:ℚ)-k)*(n.choose k:ℚ) := by
  by_cases hk : k ≤ n
  · have h := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_succ_right_eq (n:=n) (k:=k))
    push_cast [Nat.cast_sub hk] at h
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<k+1),
        Nat.choose_eq_zero_of_lt (by omega : n<k)]
    simp

lemma extended_sum (n l : ℕ) (hl : n ≤ l) :
    (f n : ℚ) = ∑ k ∈ range (l+1), (n.choose k:ℚ)^3 := by
  simp only [f,Nat.cast_sum,Nat.cast_pow]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hk'
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk'; omega)]
  norm_num

/-- A polynomial telescoping certificate for the Franel recurrence. -/
lemma franel_recurrence (n : ℕ) :
    (n+2)^2*f (n+2) = (7*n^2+21*n+16)*f (n+1) + 8*(n+1)^2*f n := by
  let t : ℚ := n+2
  let T (k : ℚ) := 10*t^2-14*t^3+(-15*t+27*t^2)*k+(6-18*t)*k^2+4*k^3
  let P := 7*t^2-7*t+2
  let C (r k : ℕ) := (r.choose k:ℚ)
  let G (k : ℕ) := (k:ℚ)^3 * (C (n+2) k)^3 * T k
  have step (k : ℕ) :
      t^3*(t-1)*(t^2*C (n+2) k^3-P*C (n+1) k^3-8*(t-1)^2*C n k^3) =
        G (k+1)-G k := by
    have r₁ : t*C (n+1) k = (t-k)*C (n+2) k := by
      simpa [t,C,add_assoc,show (1:ℚ)+1=2 by norm_num] using choose_row (n+1) k
    have r₂ : (t-1)*C n k = (t-k-1)*C (n+1) k := by
      dsimp [t,C]; linarith [choose_row n k]
    have r₃ : ((k:ℚ)+1)*C (n+2) (k+1) = (t-k)*C (n+2) k := by
      simpa [t,C] using choose_col (n+2) k
    have u := congrArg (fun x : ℚ => x^3) r₁
    have v := congrArg (fun x : ℚ => x^3) r₂
    have w := congrArg (fun x : ℚ => x^3) r₃
    simp only [G,T,P,Nat.cast_add,Nat.cast_one]
    linear_combination (-(7*t^2-7*t+2)*(t-1)-8*(t-k-1)^3)*u - 8*t^3*v
      -(10*t^2-14*t^3+(-15*t+27*t^2)*((k:ℚ)+1)+(6-18*t)*((k:ℚ)+1)^2+4*((k:ℚ)+1)^3)*w
  have hsum : t^3*(t-1)*(t^2*(f (n+2):ℚ)-P*(f (n+1):ℚ)-8*(t-1)^2*(f n:ℚ)) = 0 := by
    rw [extended_sum (n+2) (n+2) le_rfl, extended_sum (n+1) (n+2) (by omega),
        extended_sum n (n+2) (by omega)]
    calc
      _ = ∑ k ∈ range ((n+2)+1), t^3*(t-1)*(t^2*C (n+2) k^3-P*C (n+1) k^3-8*(t-1)^2*C n k^3) := by
        simp only [C,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
      _ = ∑ k ∈ range ((n+2)+1), (G (k+1)-G k) := Finset.sum_congr rfl fun k _ => step k
      _ = 0 := by rw [Finset.sum_range_sub]; simp [G,C]
  have ht : t^3*(t-1) ≠ 0 := by dsimp [t]; ring_nf; positivity
  have hh := (mul_eq_zero.mp hsum).resolve_left ht
  dsimp [t,P] at hh
  exact_mod_cast (show ((n:ℚ)+2)^2*(f (n+2):ℚ) =
    (7*(n:ℚ)^2+21*n+16)*(f (n+1):ℚ)+8*((n:ℚ)+1)^2*(f n:ℚ) by linarith)


lemma franel_rec_mod (p n : ℕ) :
    ((n:ZMod p)+2)^2*(f (n+2):ZMod p) =
      (7*(n:ZMod p)^2+21*n+16)*(f (n+1):ZMod p)+8*((n:ZMod p)+1)^2*(f n:ZMod p) := by
  exact_mod_cast congrArg (fun x : ℕ => (x:ZMod p)) (franel_recurrence n)

lemma row_minus_one {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : p.Prime := Fact.out
    have h := congrArg (fun x : ℕ => (x:ZMod p)) (Nat.choose_succ_right_eq (n:=p-1) (k:=k))
    push_cast [Nat.cast_sub (show k ≤ p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega)] at h
    rw [ZMod.natCast_self,ih (by omega)] at h
    have nz : ((k:ZMod p)+1) ≠ 0 := by
      exact_mod_cast (show ((k+1:ℕ):ZMod p) ≠ 0 from fun e =>
        (Nat.not_dvd_of_pos_of_lt (by omega) hk) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    apply mul_right_cancel₀ nz
    rw [pow_succ]
    linear_combination h

lemma franel_last {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    (f (p-1) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  simp only [f,Nat.cast_sum,Nat.cast_pow,show p-1+1=p by have := hp.two_le; omega]
  rw [sum_congr rfl fun k hk => congrArg (fun z : ZMod p => z^3) (row_minus_one k (mem_range.mp hk))]
  have alt (l : ℕ) : ∑ k ∈ range (2*l+1), ((-1:ZMod p)^k)^3 = 1 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show 2*(l+1)+1=(2*l+1)+1+1 by omega,sum_range_succ,sum_range_succ,ih,pow_succ (-1:ZMod p) (2*l+1)]
      ring
  obtain ⟨l,hl⟩ := hodd
  simpa only [← hl] using alt l

/-- Jarvis and Verrill's reflection of Franel numbers, obtained by reversing
the three-term recurrence modulo p. -/
lemma franel_reflection {p : ℕ} [Fact p.Prime] (ho : Odd p) (k : ℕ) (hk : k < p) :
    (f k : ZMod p) = (-8)^k * (f (p-1-k):ZMod p) := by
  have hp : p.Prime := Fact.out
  have h2 := hp.two_le
  induction k using Nat.twoStepInduction with
  | zero => rw [Nat.sub_zero,franel_last ho]; norm_num [f]
  | one =>
    have upper := franel_rec_mod p (p-2)
    rw [show p-2+2=p by omega,show p-2+1=p-1 by omega,franel_last ho,
        Nat.cast_sub h2] at upper
    simp only [ZMod.natCast_self, Nat.cast_ofNat] at upper
    have one : f 1 = 2 := by decide
    rw [one,show p-1-1=p-2 by omega]
    norm_num
    linear_combination -upper
  | more k ih jh =>
    have pred : k < p := by omega
    have pred' : k+1 < p := by omega
    have fwd := franel_rec_mod p k
    rw [ih pred,jh pred',pow_succ (-8:ZMod p) k] at fwd
    let j := p-1-(k+2)
    have J : j+k+3=p := by dsimp [j]; omega
    have rev := franel_rec_mod p j
    rw [show j+2=p-1-k by omega,show j+1=p-1-(k+1) by omega] at rev
    have jcast : (j:ZMod p) = -3-k := by
      have hh := congrArg (fun t : ℕ => (t:ZMod p)) J
      push_cast at hh
      rw [ZMod.natCast_self] at hh
      linear_combination hh
    rw [jcast] at rev
    have nz : ((k:ZMod p)+2)^2 ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast (show ((k+2:ℕ):ZMod p) ≠ 0 from fun e =>
        (Nat.not_dvd_of_pos_of_lt (by omega) hk) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    apply mul_left_cancel₀ nz
    change _ = _ * ((-8:ZMod p)^(k+2) * (f j:ZMod p))
    rw [pow_add]
    linear_combination fwd + 8*(-8:ZMod p)^k * rev

lemma franel_digit {p : ℕ} [Fact p.Prime] (a b : ℕ) (hb : b < p) :
    (f (p*a+b):ZMod p) = (f a:ZMod p)*(f b:ZMod p) := by
  have hp := (Fact.out : p.Prime).pos
  have padded (n l : ℕ) (hl : n < l) :
      (f n : ZMod p) = ∑ k ∈ range l, (n.choose k:ZMod p)^3 := by
    simp only [f,Nat.cast_sum,Nat.cast_pow]
    apply sum_subset (range_mono (by omega))
    intro k _ h
    simp only [mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
  have blocks (F : ℕ → ZMod p) (a : ℕ) : ∑ k ∈ range (p*a), F k =
      ∑ u ∈ range a, ∑ v ∈ range p, F (p*u+v) := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
  rw [padded (p*a+b) (p*(a+1)) (by rw [Nat.mul_succ]; omega),blocks,
      padded a (a+1) (by omega), padded b p hb, sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  have hv := mem_range.mp hv
  have cg := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=p*a+b) (k:=p*u+v) (p:=p)
  rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hv,
      Nat.mul_add_div hp,Nat.mul_add_div hp,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hv,add_zero,add_zero] at cg
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr cg
  push_cast at eq
  rw [eq]
  ring

lemma small_franel (p n : ℕ) (hcube : ∀ x : ZMod p, x^3=x) :
    (f n:ZMod p) = 2^n := by
  simp only [f,Nat.cast_sum,Nat.cast_pow,hcube]
  simpa only [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using
    congrArg (fun x : ℕ => (x:ZMod p)) (Nat.sum_range_choose n)

lemma two_franel {n : ℕ} (hn : 0 < n) : 2 ∣ f n := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [small_franel 2 n (by decide +kernel)]
  rw [show (2:ZMod 2)=0 by decide,zero_pow hn.ne']

lemma three_franel_sum {m n : ℕ} (ho : Odd (m+n)) : 3 ∣ f m+f n := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add,small_franel 3 _ (by decide +kernel),
    show (2:ZMod 3)=-1 by decide,neg_one_pow_eq_ite]
  rcases ho with ⟨k,hk⟩
  by_cases hm : Even m
  · have hn : ¬ Even n := by simp only [Nat.even_iff] at hm ⊢; omega
    simp [hm, hn]
  · have hn : Even n := by simp only [Nat.even_iff] at hm ⊢; omega
    simp [hm, hn]

/-- For p>max(n,3), the full divisibility with m+n in {p,2p,3p}
is equivalent to a large-prime divisor of an explicit integer. -/
theorem certificate_iff {p n r : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hn : 0 < n)
    (hnp : n < p) (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    r*p ∣ f (r*p-n) + f n ↔
      (p:ℤ) ∣ (-8:ℤ)^(n-1)*(f n:ℤ)+(f (r-1):ℤ)*(f (n-1):ℤ) := by
  have hp := (Fact.out : p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have rpos : 0 < r := by omega
  have lower : p ≤ r*p := by simpa using Nat.mul_le_mul_right p rpos
  have nlow : n ≤ r*p := by omega
  have mpos : 0 < r*p-n := by omega
  have eqm : r*p-n = p*(r-1)+(p-n) := by
    have e : p*(r-1)+p = r*p := by
      rw [← Nat.mul_succ, show (r-1).succ=r by omega,Nat.mul_comm]
    omega
  have luc := franel_digit (p:=p) (r-1) (p-n) (by omega)
  rw [← eqm] at luc
  have ref := franel_reflection ho (n-1) (by omega)
  rw [show p-1-(n-1)=p-n by omega] at ref
  have unit : (-8:ZMod p)^(n-1) ≠ 0 := by
    apply pow_ne_zero
    have h2 : (2:ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2:ℕ):ZMod p) ≠ 0 from fun e =>
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 2<p)) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    rw [show (-8:ZMod p) = -(2:ZMod p)^3 by ring]
    exact neg_ne_zero.mpr (pow_ne_zero 3 h2)
  have ident : (((-8:ℤ)^(n-1)*(f n:ℤ)+(f (r-1):ℤ)*(f (n-1):ℤ):ℤ):ZMod p) =
      (-8:ZMod p)^(n-1)*((f (r*p-n)+f n:ℕ):ZMod p) := by
    push_cast
    rw [luc,ref]
    ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,ident,mul_eq_zero,or_iff_right unit,
      ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    exact (dvd_mul_left p r).trans h
  · intro h
    apply (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt rpos (by omega))).symm.mul_dvd_of_dvd_of_dvd _ h
    rcases hr with h1|h2|h3
    · simp [h1]
    · subst r
      exact dvd_add (two_franel mpos) (two_franel hn)
    · subst r
      apply three_franel_sum
      rw [Nat.sub_add_cancel nlow]
      exact (by decide : Odd 3).mul ho

/-- Distinct certificates share a prime above 3 precisely when both input
integers already share it. The normalized three factors are pairwise coprime
away from 2 and 3. -/
theorem shared_factor_iff {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (A B c d : ℤ)
    (hc : c = 1 ∨ c = 2 ∨ c = 10) (hd : d = 1 ∨ d = 2 ∨ d = 10) (hne : c ≠ d) :
    ((p:ℤ) ∣ A+c*B ∧ (p:ℤ) ∣ A+d*B) ↔ ((p:ℤ) ∣ A ∧ (p:ℤ) ∣ B) := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul]
  have nonzero (k : ℕ) (hk : k=2 ∨ k=3) : (k : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : k < p)) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have n2 : (2:ZMod p)^3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast nonzero 2 (Or.inl rfl))
  have n3 : (3:ZMod p)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast nonzero 3 (Or.inr rfl))
  have nd : (c:ZMod p)-(d:ZMod p) ≠ 0 := by
    intro hh
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
      first | contradiction | (push_cast at hh; apply one_ne_zero (α:=ZMod p); first | linear_combination hh | linear_combination -hh) |
        (push_cast at hh; apply n2; first | linear_combination hh | linear_combination -hh) |
        (push_cast at hh; apply n3; first | linear_combination hh | linear_combination -hh)
  constructor
  · rintro ⟨e,g⟩
    have mul : ((c:ZMod p)-(d:ZMod p))*(B:ZMod p)=0 := by linear_combination e-g
    have bz := (mul_eq_zero.mp mul).resolve_left nd
    exact ⟨by simpa [bz] using e, bz⟩
  · rintro ⟨az,bz⟩
    simp [az,bz]

/-- At odd indices the three positive linear forms are sums. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n →
  ∃ c ∈ ({1,2,10} : Finset ℤ), ∃ p : ℕ, p.Prime ∧ n < p ∧
    (p:ℤ) ∣ (8:ℤ)^(n-1)*(f n:ℤ)+c*(f (n-1):ℤ)

/-- At even indices the corresponding positive forms are differences. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Even n →
  ∃ c ∈ ({1,2,10} : Finset ℤ), ∃ p : ℕ, p.Prime ∧ n < p ∧
    (p:ℤ) ∣ (8:ℤ)^(n-1)*(f n:ℤ)-c*(f (n-1):ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248139.main := by
  intro addcase subcase n hn
  by_cases small : n < 4
  · interval_cases n
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · let : Fact (17:ℕ).Prime := ⟨by decide⟩
      have h := (certificate_iff (p:=17) (n:=3) (r:=2) (by decide)
        (by decide) (by decide) (Or.inr (Or.inl rfl))).mpr (by decide)
      exact ⟨31,by decide,by exact h⟩
  have large : 4 ≤ n := by omega
  have signed : ∃ c ∈ ({1,2,10}:Finset ℤ), ∃ p : ℕ, p.Prime ∧ n<p ∧
      (p:ℤ) ∣ (-8:ℤ)^(n-1)*(f n:ℤ)+c*(f (n-1):ℤ) := by
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨c,hc,p,hp,hpn,hdiv⟩ := subcase n large he
      refine ⟨c,hc,p,hp,hpn,?_⟩
      have hodd : Odd (n-1) := by simp only [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
      rw [hodd.neg_pow]
      simpa only [neg_sub,sub_eq_add_neg,neg_mul,neg_add_rev,neg_neg,add_comm] using (dvd_neg.mpr hdiv)
    · have heven : Even (n-1) := by simp only [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
      simpa only [heven.neg_pow] using addcase n large ho
  obtain ⟨c,hc,p,hp,hpn,hdiv⟩ := signed
  let : Fact p.Prime := ⟨hp⟩
  have use_r (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3) (hc : (f (r-1):ℤ) = c) :
      ∃ m : ℕ, 0 < m ∧ m+n ∣ f m+f n := by
    have lo : n < r*p := lt_of_lt_of_le hpn (by simpa using Nat.mul_le_mul_right p (show 1 ≤ r by omega))
    refine ⟨r*p-n,by omega,?_⟩
    rw [Nat.sub_add_cancel lo.le]
    apply (certificate_iff (p:=p) (by omega) hn hpn hr).mpr
    rwa [hc]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl
  · exact use_r 1 (by decide) (by decide)
  · exact use_r 2 (by decide) (by decide)
  · exact use_r 3 (by decide) (by decide)

end OMA.R_oeis_a248139_R1
