import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2
import Mathlib

/-!
# Detecting complementary prime pairs by Vaughan's identity

For the lower branch of the reduction by @parton69, put v=z³, x=v⁴,
c=1+v(i+1) and d=x-c. Then p=(d+1)(x²+xc+c²)+1 and q=d(p+1)+1.
In this window p and q lie below 2v¹⁶ and are respectively 1 and -1
modulo v. An odd prime exponent at least 17 forces the base of a power
in either class to be at least v-1, which is too large. A fixed finite
field character sieve excludes the six smaller prime exponents. Hence
the von Mangoldt weights on the retained indices detect actual primes.

Vaughan's identity splits the weighted sum over these indices on its q
side. The first input involves divisors from the truncated factors of
length U, with their product at most U². The second input bounds the
signed contribution of the two complementary long factors. Neither
distribution estimate is asserted here.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- A cofinal lower bound for the Type I contribution. -/
def H1 : Prop := by
  classical
  exact ∀ B : ℕ, ∃ s ≥ B,
    let z := 2^(s+6)
    let v := z^3
    let x := v^4
    let c (i : ℕ) := 1+v*(i+1)
    let d (i : ℕ) := x-c i
    let p (i : ℕ) := (d i+1)*(x^2+x*c i+(c i)^2)+1
    let q (i : ℕ) := d i*(p i+1)+1
    let good (n : ℕ) : Prop := (n : ZMod 120121)≠0 ∧
      ∀ e ∈ ([2,3,5,7,11,13] : List ℕ), (n : ZMod 120121)^(120120/e)≠1
    let T := (range (z/4)).filter fun i => good (p i) ∧ good (q i)
    let U := 2^(s/4)
    let cut (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
      ⟨fun n => if n≤U then f n else 0, by simp⟩
    let M := cut (μ : ArithmeticFunction ℝ)
    let L := cut vonMangoldt
    (T.card : ℝ)/4 < ∑ i ∈ T, vonMangoldt (p i)*(M*ArithmeticFunction.log-M*ζ*L) (q i)

/-- An eventual lower bound for the signed Type II contribution. -/
def H2 : Prop := by
  classical
  exact ∃ B : ℕ, ∀ s ≥ B,
    let z := 2^(s+6)
    let v := z^3
    let x := v^4
    let c (i : ℕ) := 1+v*(i+1)
    let d (i : ℕ) := x-c i
    let p (i : ℕ) := (d i+1)*(x^2+x*c i+(c i)^2)+1
    let q (i : ℕ) := d i*(p i+1)+1
    let good (n : ℕ) : Prop := (n : ZMod 120121)≠0 ∧
      ∀ e ∈ ([2,3,5,7,11,13] : List ℕ), (n : ZMod 120121)^(120120/e)≠1
    let T := (range (z/4)).filter fun i => good (p i) ∧ good (q i)
    let U := 2^(s/4)
    let cut (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
      ⟨fun n => if n≤U then f n else 0, by simp⟩
    let M := cut (μ : ArithmeticFunction ℝ)
    let L := cut vonMangoldt
    0 ≤ (T.card : ℝ)/4 + ∑ i ∈ T, vonMangoldt (p i)*(((μ : ArithmeticFunction ℝ)-M)*ζ*(vonMangoldt-L)) (q i)


/-- Both numbers have opposite residues modulo the same linear factor. -/
lemma paired_forms (x c : ℕ) (hc : c ≤ x) :
    let d := x-c
    let A := x^2+x*c+c^2
    let p := (d+1)*A+1
    let q := d*(p+1)+1
    p+c^3 = x^3+x^2+c*x+c^2+1 ∧ q+1=(d+1)*(d*A+2) ∧ p.Coprime q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hc
  dsimp
  rw [Nat.add_sub_cancel_left]
  refine ⟨by ring, by ring, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  let A := (c+d)^2+(c+d)*c+c^2
  let p := (d+1)*A+1
  let q := d*(p+1)+1
  change p.gcd q ∣ 1
  have hp := Nat.gcd_dvd_left p q
  have hq := Nat.gcd_dvd_right p q
  have e : q = d*p+(d+1) := by dsimp [q]; ring
  have hd : p.gcd q ∣ d+1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hp d)).mp (show p.gcd q ∣ d*p+(d+1) from Eq.subst (motive := fun n => p.gcd q ∣ n) e hq)
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd A)).mp hp

lemma dyadic_root {h e : ℕ} (odd : Odd e) {b s : ZMod (2^(h+1))}
    (hb : IsUnit b) (hs : IsUnit s) (same : b^e=s^e) : b=s := by
  obtain ⟨u,rfl⟩ := hb
  obtain ⟨v,rfl⟩ := hs
  have co : (Nat.card (ZMod (2^(h+1)))ˣ).Coprime e := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
    simpa using (Nat.coprime_two_left.mpr odd).pow_left h
  have eqn : u^e=v^e := Units.ext (by simpa using same)
  exact congrArg Units.val ((powCoprime co).injective eqn)


lemma character_obstruction (z b : ZMod 120121) {e : ℕ} (he : 0 < e)
    (hdiv : e ∣ 120120) (hz : z ≠ 0) (test : z^(120120/e) ≠ 1) : b^e ≠ z := by
  have : Fact (Nat.Prime 120121) := ⟨by norm_num⟩
  intro eqn
  have hb : b ≠ 0 := fun h => hz (by simpa [h,zero_pow he.ne'] using eqn.symm)
  apply test
  rw [← eqn, ← pow_mul, Nat.mul_div_cancel' hdiv]
  exact ZMod.pow_card_sub_one_eq_one hb

lemma high_power {h b e : ℕ} (hb : 2 ≤ b) (large : 262144 ≤ 2^(h+1))
    (he : 17 ≤ e) (odd : Odd e)
    (sign : (b : ZMod (2^(h+1)))^e = 1 ∨ (b : ZMod (2^(h+1)))^e = -1) :
    2*(2^(h+1))^16 ≤ b^e := by
  let v := 2^(h+1)
  have : Fact (1<v) := ⟨by change 262144 ≤ v at large; omega⟩
  have size : v ≤ b+1 := by
    by_contra! small
    have bv : b < v := by omega
    rcases sign with pos | neg
    · have unit : IsUnit ((b : ZMod v)^e) := pos ▸ isUnit_one
      have fixed : (b : ZMod v)=1 := dyadic_root odd
        ((isUnit_pow_iff (by omega : e≠0)).mp unit) isUnit_one (by simpa using pos)
      have eqn := congrArg ZMod.val fixed
      rw [ZMod.val_natCast_of_lt bv, ZMod.val_one] at eqn
      omega
    · have unit : IsUnit ((b : ZMod v)^e) := neg ▸ isUnit_neg_one
      have fixed : (b : ZMod v) = -1 := dyadic_root odd
        ((isUnit_pow_iff (by omega : e≠0)).mp unit) isUnit_neg_one (by simpa [odd.neg_one_pow] using neg)
      have zero : ((b+1 : ℕ) : ZMod v)=0 := by push_cast; rw [fixed]; simp
      have dvd := (ZMod.natCast_eq_zero_iff _ _).mp zero
      exact small.not_ge (Nat.le_of_dvd (by omega) dvd)
  have huge : 131072 ≤ b := by change 262144 ≤ v at large; omega
  have cmp : v^16 ≤ (2*b)^16 := Nat.pow_le_pow_left (by omega) _
  calc
    2*v^16 ≤ 2*(2*b)^16 := by omega
    _ = 131072*b^16 := by ring
    _ ≤ b*b^16 := Nat.mul_le_mul_right _ huge
    _ = b^17 := by ring
    _ ≤ b^e := Nat.pow_le_pow_right (by omega) he

lemma no_proper_power {h n : ℕ} (large : 262144 ≤ 2^(h+1)) (cap : n < 2*(2^(h+1))^16)
    (dyadic : (n : ZMod (2^(h+1)))=1 ∨ (n : ZMod (2^(h+1)))= -1)
    (nz : (n : ZMod 120121) ≠ 0)
    (tests : ∀ e ∈ ([2,3,5,7,11,13] : List ℕ), (n : ZMod 120121)^(120120/e) ≠ 1) :
    ∀ r k : ℕ, 2≤r → 2≤k → r^k≠n := by
  rintro r k hr hk rfl
  have k1 : k≠1 := by omega
  let e := k.minFac
  have he : e.Prime := Nat.minFac_prime k1
  obtain ⟨t,ht⟩ := Nat.minFac_dvd k
  have tpos : 0<t := by
    by_contra! h
    have ht0 : t=0 := by omega
    have hk0 : k=0 := by simpa only [ht0,mul_zero] using ht
    omega
  let b := r^t
  have rep : r^k=b^e := by change r^k=(r^t)^k.minFac; rw [← pow_mul]; exact congrArg (r^·) (ht.trans (Nat.mul_comm _ _))
  have hb : 2≤b := by
    calc
      2 ≤ r := hr
      _ = r^1 := (pow_one _).symm
      _ ≤ b := Nat.pow_le_pow_right (by omega) tpos
  rw [rep] at dyadic cap
  push_cast at dyadic
  by_cases lt : e<17
  · have mem : e ∈ ([2,3,5,7,11,13] : List ℕ) := by
      have lo := he.two_le
      interval_cases e <;> norm_num at *
    have dv : e ∣ 120120 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h|h|h|h|h|h <;> rw [h] <;> decide
    apply character_obstruction _ (b : ZMod 120121) he.pos dv nz (tests e mem)
    rw [← Nat.cast_pow,← rep]
  · have odd : Odd e := he.odd_of_ne_two (by omega)
    exact cap.not_ge (high_power hb large (by omega) odd dyadic)

lemma filtered_rigidity {h n : ℕ} (large : 262144 ≤ 2^(h+1)) (cap : n < 2*(2^(h+1))^16)
    (dyadic : (n : ZMod (2^(h+1)))=1 ∨ (n : ZMod (2^(h+1)))= -1)
    (nz : (n : ZMod 120121) ≠ 0)
    (tests : ∀ e ∈ ([2,3,5,7,11,13] : List ℕ), (n : ZMod 120121)^(120120/e) ≠ 1) :
    IsPrimePow n ↔ n.Prime := by
  refine ⟨?_, fun hp => hp.prime.isPrimePow⟩
  rintro hpow
  obtain ⟨r,k,hr,hk,eqn⟩ := (isPrimePow_nat_iff n).mp hpow
  by_cases one : k=1
  · simpa [←eqn,one] using hr
  · exact False.elim (no_proper_power large cap dyadic nz tests r k hr.two_le (by omega) eqn)
lemma window_geometry {z t : ℕ} (hz : 64≤z) (ht : 2*t+2 ≤ z) (pos : 0<t) :
    let v := z^3
    let x := v^4
    let c := 1+v*t
    let d := x-c
    let A := x^2+x*c+c^2
    let p := (d+1)*A+1
    let q := d*(p+1)+1
    2 ≤ c ∧ c^3+c ≤ x+1 ∧ c≤x ∧ p+c^3=x^3+x^2+c*x+c^2+1 ∧
      p<2*v^16 ∧ q<2*v^16 ∧ z<q ∧
      (p : ZMod v)=1 ∧ (q : ZMod v)= -1 := by
  intro v x c d A p q
  have zv : z≤v := by dsimp [v]; nlinarith [Nat.pow_le_pow_left hz 2,Nat.mul_le_mul_left z (show 1≤z^2 by exact Nat.one_le_pow _ _ (by omega))]
  have vpos : 0<v := by omega
  have z3 : z^3=v := rfl
  have c2 : 2*c≤v*z := by
    have h := Nat.mul_le_mul_left v ht
    dsimp [c]
    nlinarith only [h,vpos]
  have cpos : 2≤c := by dsimp [c]; nlinarith [Nat.mul_le_mul_left v pos]
  have cb : c^3+c ≤ x+1 := by
    have h := Nat.pow_le_pow_left c2 3
    rw [mul_pow,mul_pow,z3] at h
    have cc : c≤c^3 := by nlinarith [Nat.mul_le_mul_left c (show 1≤c^2 by exact Nat.one_le_pow _ _ (by omega))]
    dsimp [x]
    nlinarith only [h,cc]
  have cx : c≤x := by have := Nat.le_self_pow (by decide : 3≠0) c; omega
  have xp : 64 ≤ x := by exact hz.trans (zv.trans (Nat.le_self_pow (by decide) v))
  have geom := paired_forms x c cx
  change p+c^3=_ ∧ q+1=(d+1)*(d*A+2) ∧ p.Coprime q at geom
  have pp := geom.1
  have csq : c^2≤x^2 := Nat.pow_le_pow_left cx 2
  have cmul := Nat.mul_le_mul_right x cx
  have pcap : p+2 ≤ 2*x^3 := by
    nlinarith only [pp,csq,cmul,Nat.mul_le_mul_left (x^2) xp,Nat.zero_le (c^3),Nat.one_le_pow 2 x (by omega)]
  have dcap : d≤x := Nat.sub_le .. 
  have sqscale : x^4 = v^16 := by dsimp [x]; ring
  have pqcap : q < 2*x^4 := by
    have h := Nat.mul_le_mul dcap (show p+1≤p+1 from le_rfl)
    have h' := Nat.mul_le_mul_left x pcap
    dsimp [q]
    nlinarith only [h,h',xp]
  have dq : 0<d := by
    dsimp [d]
    have cc : 2≤c^3 := by nlinarith [Nat.le_self_pow (by decide : 3≠0) c]
    omega
  have xl : z≤x := zv.trans (Nat.le_self_pow (by decide) v)
  have qlo : z<q := by
    have Apos : x≤A := by dsimp [A]; nlinarith [Nat.le_self_pow (by decide : 2≠0) x]
    have pbig : A<p := by dsimp [p]; nlinarith only [Nat.mul_le_mul_right A (show 1≤d+1 by omega)]
    dsimp [q]; nlinarith only [Nat.mul_le_mul_right (p+1) dq,Apos,pbig,xl]
  have xv : (x : ZMod v)=0 := by simp [x]
  have cv : (c : ZMod v)=1 := by simp [c]
  have dv : (d : ZMod v) = -1 := by rw [show (d:ZMod v)=(x:ZMod v)-c from Nat.cast_sub cx,xv,cv]; simp
  have pv : (p : ZMod v)=1 := by simp [p,dv]
  have qv : (q : ZMod v)= -1 := by push_cast [q]; rw [dv,pv]; ring
  refine ⟨cpos,cb,cx,pp,?_,sqscale ▸ pqcap,qlo,pv,qv⟩
  rw [←sqscale]
  have h := Nat.pow_le_pow_right (n:=x) (by omega) (show 3≤4 by decide)
  omega
lemma binary_character (a e : ℕ) (bound : e<2^17) :
    let f := Nat.rec (motive := fun _ => ℕ → ZMod 120121) (fun _ => 1)
      (fun _ prev k => (if k%2=1 then (a : ZMod 120121) else 1) * prev (k/2)^2)
    f 17 e ≠ 1 → (a : ZMod 120121)^e ≠ 1 := by
  intro f
  have calcPow (i k : ℕ) (hk : k<2^i) : f i k=(a : ZMod 120121)^k := by
    induction i generalizing k with
    | zero =>
      obtain rfl : k=0 := by simpa using hk
      rfl
    | succ i ih =>
      change (if k%2=1 then (a : ZMod 120121) else 1) * f i (k/2)^2=_
      rw [ih _ (by rw [pow_succ] at hk; omega), ← pow_mul]
      have bit : (if k%2=1 then (a : ZMod 120121) else 1) = (a : ZMod 120121)^(k%2) := by
        rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [h]
      rw [bit,←pow_add,show k%2+k/2*2=k by omega]
  rw [calcPow _ _ bound]
  exact id

lemma fixed_characters (e : ℕ) (mem : e ∈ ([2,3,5,7,11,13] : List ℕ)) :
    (78509 : ZMod 120121)^(120120/e)≠1 ∧ (93444 : ZMod 120121)^(120120/e)≠1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor
  · exact binary_character 78509 (120120/2) (by decide) (by decide +kernel)
  · exact binary_character 93444 (120120/2) (by decide) (by decide +kernel)
  · exact binary_character 78509 (120120/3) (by decide) (by decide +kernel)
  · exact binary_character 93444 (120120/3) (by decide) (by decide +kernel)
  · exact binary_character 78509 (120120/5) (by decide) (by decide +kernel)
  · exact binary_character 93444 (120120/5) (by decide) (by decide +kernel)
  · exact binary_character 78509 (120120/7) (by decide) (by decide +kernel)
  · exact binary_character 93444 (120120/7) (by decide) (by decide +kernel)
  · exact binary_character 78509 (120120/11) (by decide) (by decide +kernel)
  · exact binary_character 93444 (120120/11) (by decide) (by decide +kernel)
  · exact binary_character 78509 (120120/13) (by decide) (by decide +kernel)
  · exact binary_character 93444 (120120/13) (by decide) (by decide +kernel)
/-- For any odd modulus W coprime to the character modulus, arbitrarily large
dyadic scales admit a progression of N retained candidates with p=1 and
q=-1 modulo W. The progression has step 120121W in the index. -/
lemma wheel_progression (W B N : ℕ) (positive : 0<W) (odd : Odd W) (cop : W.Coprime 120121) :
    ∃ s ≥ B, ∃ a : ℕ, ∀ j < N,
      let z := 2^(s+6)
      let v := z^3
      let x := v^4
      let i := a+W*120121*j
      let c := 1+v*(i+1)
      let p := (x-c+1)*(x^2+x*c+c^2)+1
      let q := (x-c)*(p+1)+1
      i<z/4 ∧ (p : ZMod W)=1 ∧ (q : ZMod W)= -1 ∧
        (p : ZMod 120121)=78509 ∧ (q : ZMod 120121)=93444 ∧
        ∀ e ∈ ([2,3,5,7,11,13] : List ℕ),
          (p : ZMod 120121)^(120120/e)≠1 ∧ (q : ZMod 120121)^(120120/e)≠1 := by
  let r := Nat.chineseRemainder cop 0 33
  let a : ℕ := ↑r
  let D := W*120121
  let K := B+6+4*(a+D*N)+4
  let E := (Nat.totient D)*K
  have dpos : 0<D := Nat.mul_pos positive (by decide)
  have kval : K≤E := by
    have hp := Nat.totient_pos.mpr dpos
    exact Nat.le_mul_of_pos_left K hp
  have e6 : 6≤E := by dsimp [K] at kval; omega
  have per : Nat.ModEq D (2^E) 1 := by
    have hcop : Nat.Coprime 2 D := Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_two_left.mpr odd,by decide⟩
    simpa only [E,pow_mul,one_pow] using (Nat.ModEq.pow_totient hcop).pow K
  refine ⟨E-6,by dsimp [K] at kval; omega,a,?_⟩
  intro j hj z v x i c p q
  have zE : z=2^E := by dsimp [z]; congr 1; omega
  have zw : (z : ZMod W)=1 := by
    rw [zE,← Nat.cast_one]; exact (ZMod.natCast_eq_natCast_iff ..).mpr (per.of_dvd (dvd_mul_right ..))
  have zl : (z : ZMod 120121)=1 := by
    rw [zE,← Nat.cast_one]; exact (ZMod.natCast_eq_natCast_iff ..).mpr (per.of_dvd (dvd_mul_left ..))
  have aw : (a : ZMod W)=0 := by
    rw [← Nat.cast_zero]; exact (ZMod.natCast_eq_natCast_iff ..).mpr r.property.1
  have al : (a : ZMod 120121)=33 := (ZMod.natCast_eq_natCast_iff a 33 120121).mpr r.property.2
  have bound : i<z/4 := by
    have lo := Nat.mul_le_mul_left D hj.le
    have grow := E.lt_two_pow_self
    dsimp [i]
    change W*120121*j ≤ W*120121*N at lo
    dsimp [K,D] at kval
    omega
  have hz : 64≤z := Nat.pow_le_pow_right (n:=2) (by decide) (show 6≤E-6+6 by omega)
  have geom := window_geometry (t:=i+1) hz (by omega) (by omega)
  have cx : c≤x := geom.2.2.1
  have xw : (x : ZMod W)=1 := by simp [x,v,zw]
  have xl : (x : ZMod 120121)=1 := by simp [x,v,zl]
  have cw : (c : ZMod W)=2 := by simp [c,v,i,zw,aw]; ring
  have cl : (c : ZMod 120121)=35 := by
    have step : ((W*120121 : ℕ) : ZMod 120121)=0 := by rw [Nat.cast_mul,ZMod.natCast_self,mul_zero]
    have il : (i : ZMod 120121)=33 := by
      change ((a+W*120121*j : ℕ) : ZMod 120121)=33
      rw [Nat.cast_add,Nat.cast_mul,step,al,zero_mul,add_zero]
    norm_num [c,v,zl,il]
  have pw : (p : ZMod W)=1 := by push_cast [p,Nat.cast_sub cx]; rw [xw,cw]; ring
  have qw : (q : ZMod W)= -1 := by push_cast [q,Nat.cast_sub cx]; rw [xw,cw,pw]; ring
  have pl : (p : ZMod 120121)=78509 := by push_cast [p,Nat.cast_sub cx]; rw [xl,cl]; decide
  have ql : (q : ZMod 120121)=93444 := by push_cast [q,Nat.cast_sub cx]; rw [xl,cl,pl]; decide
  exact ⟨bound,pw,qw,pl,ql,fun e he => by rw [pl,ql]; exact fixed_characters e he⟩
open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Vaughan's identity for arbitrary cutoffs of mu and Lambda. -/
lemma vaughan (M L : ArithmeticFunction ℝ) :
    vonMangoldt = L + (M * ArithmeticFunction.log - M * ζ * L) +
      (((μ : ArithmeticFunction ℝ) - M) * ζ) * (vonMangoldt - L) := by
  rw [sub_mul,coe_moebius_mul_coe_zeta,show M * ArithmeticFunction.log =
    M * ζ * vonMangoldt from by rw [mul_assoc,zeta_mul_vonMangoldt]]
  ring

lemma weighted_vaughan {T : Finset ℕ} (p q : ℕ → ℕ) (M L : ArithmeticFunction ℝ)
    (cut : ∀ i ∈ T, L (q i) = 0) :
    ∑ i ∈ T, vonMangoldt (p i)*vonMangoldt (q i) =
      (∑ i ∈ T, vonMangoldt (p i)*(M*ArithmeticFunction.log-M*ζ*L) (q i)) +
      ∑ i ∈ T, vonMangoldt (p i)*(((μ : ArithmeticFunction ℝ)-M)*ζ*(vonMangoldt-L)) (q i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (q i)) (vaughan M L)
  simp only [ArithmeticFunction.add_apply,cut i hi,zero_add] at h
  rw [← mul_add,h]

lemma weighted_hit {T : Finset ℕ} (p q : ℕ → ℕ) (M L : ArithmeticFunction ℝ)
    (cut : ∀ i ∈ T, L (q i) = 0)
    (major : (T.card : ℝ)/4 < ∑ i ∈ T, vonMangoldt (p i)*(M*ArithmeticFunction.log-M*ζ*L) (q i))
    (minor : 0 ≤ (T.card : ℝ)/4 +
      ∑ i ∈ T, vonMangoldt (p i)*(((μ : ArithmeticFunction ℝ)-M)*ζ*(vonMangoldt-L)) (q i)) :
    ∃ i ∈ T, 0<vonMangoldt (p i) ∧ 0<vonMangoldt (q i) := by
  have mass := weighted_vaughan p q M L cut
  by_contra! empty
  have nonpos : ∑ i ∈ T, vonMangoldt (p i)*vonMangoldt (q i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    by_cases a : 0<vonMangoldt (p i)
    · exact mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg (empty i hi a)
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt a) vonMangoldt_nonneg
  linarith only [mass,major,minor,nonpos]

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H2 := by
  classical
  intro typeI typeII J
  obtain ⟨B, tail⟩ := typeII
  obtain ⟨s, hs, major⟩ := typeI (max B J)
  have minor := tail s (le_trans (le_max_left _ _) hs)
  let z := 2^(s+6)
  let v := z^3
  let x := v^4
  let c (i : ℕ) := 1+v*(i+1)
  let d (i : ℕ) := x-c i
  let p (i : ℕ) := (d i+1)*(x^2+x*c i+(c i)^2)+1
  let q (i : ℕ) := d i*(p i+1)+1
  let good (n : ℕ) : Prop := (n : ZMod 120121)≠0 ∧
    ∀ e ∈ ([2,3,5,7,11,13] : List ℕ), (n : ZMod 120121)^(120120/e)≠1
  let T := (range (z/4)).filter fun i => good (p i) ∧ good (q i)
  let U := 2^(s/4)
  let cut (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun n => if n≤U then f n else 0, by simp⟩
  let M := cut (μ : ArithmeticFunction ℝ)
  let L := cut vonMangoldt
  change (T.card : ℝ)/4 < ∑ i ∈ T, vonMangoldt (p i)*(M*ArithmeticFunction.log-M*ζ*L) (q i) at major
  change 0 ≤ (T.card : ℝ)/4 + ∑ i ∈ T, vonMangoldt (p i)*(((μ : ArithmeticFunction ℝ)-M)*ζ*(vonMangoldt-L)) (q i) at minor
  have hz : 64 ≤ z := Nat.pow_le_pow_right (n:=2) (by decide) (show 6 ≤ s+6 by omega)
  have uz : U≤z := Nat.pow_le_pow_right (n:=2) (by decide) (show s/4 ≤ s+6 by omega)
  have gen (i : ℕ) (hi : i∈T) := window_geometry (t:=i+1) hz
    (show 2*(i+1)+2≤z by have := mem_range.mp (mem_filter.mp hi).1; omega) (by omega)
  have noCut (i : ℕ) (hi : i∈T) : L (q i)=0 := by
    have dist : z<q i := (gen i hi).2.2.2.2.2.2.1
    change (if q i ≤ U then vonMangoldt (q i) else 0)=0
    rw [if_neg (by omega)]
  obtain ⟨i,hi,rp,lp⟩ := weighted_hit p q M L noCut major minor
  obtain ⟨cmin,cmax,_,eqn,pcap,qcap,_,pres,qres⟩ := gen i hi
  obtain ⟨_,gp,gq⟩ := mem_filter.mp hi
  have vv : v=2^((3*s+17)+1) := by
    change (2^(s+6))^3=_
    rw [← pow_mul]
    congr 1
    omega
  have large : 262144≤v := Nat.pow_le_pow_left hz 3
  have classify (n : ℕ) (cap : n<2*v^16) (sign : (n:ZMod v)=1 ∨ (n:ZMod v)= -1) (g : good n)
      (wt : 0<vonMangoldt n) : n.Prime := by
    obtain ⟨nz,tests⟩ := g
    rw [vv] at large cap sign
    exact (filtered_rigidity large cap sign nz tests).mp (vonMangoldt_pos_iff.mp wt)
  have pp : (p i).Prime := classify _ pcap (Or.inl pres) gp rp
  have qp : (q i).Prime := classify _ qcap (Or.inr qres) gq lp
  have xx : x=2^(12*(s+6)) := by
    change ((2^(s+6))^3)^4=_
    rw [←pow_mul,←pow_mul]
    congr 1
    omega
  refine ⟨12*(s+6),c i,p i,q i,by omega,by omega,pp,qp,Or.inr ?_⟩
  rw [←xx]
  exact ⟨cmin,cmax,eqn,rfl⟩

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2_H2_R1
