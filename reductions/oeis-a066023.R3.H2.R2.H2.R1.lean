import OMAReductions.R_oeis_a066023_R3_H2_R2

/-!
Two simultaneous short residues on the fifth-power chart of A066023.

For Q dividing n⁷+1 with m congruent to n⁵ modulo Q, use
B = (m²+n³)/Q and L = (n²m+1)/Q. Write S = (n⁷+1)/Q.
Modulo S, B is L times the sum of two negative seventh roots.
The resulting degree 21 norm splits into three sextics and a cubic.
The shifted part has its own sextic. Each separated cyclotomic
prime power divides a factor determined by its root index.
The prime-power root index lemma is from the merged R3 by @wesleyfei1.
When the first quotient is one, the other quotient is at least 15
and every witness prime power leaves a cofactor of at least 29.
-/

namespace OMA.R_oeis_a066023_R3_H2_R2_H2_R1

open OMA.R_oeis_a066023_R3_H2_R2
open private root_index_of_prime_power from OMAReductions.R_oeis_a066023_R3

theorem shift_dvd (n : ℕ) : n+1 ∣ n^7+1 := by
  have h := (show Odd 7 by decide).add_dvd_pow_add_pow (n:ℤ) 1
  simp only [one_pow] at h
  exact_mod_cast h

theorem short_quotients {n m Q : ℕ} (hd : Q ∣ n^7+1) (hm : m = n^5 % Q) :
    Q ∣ m^2+n^3 ∧ Q ∣ n^2*m+1 := by
  have hx : m ≡ n^5 [MOD Q] := hm ▸ Nat.mod_modEq _ _
  have hN := Nat.modEq_zero_iff_dvd.mpr hd
  constructor
  · have h : (n^5)^2+n^3 = (n^7+1)*n^3 := by ring
    apply Nat.modEq_zero_iff_dvd.mp
    refine ((hx.pow 2).add_right (n^3)).trans ?_
    rw [h]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)
  · apply Nat.modEq_zero_iff_dvd.mp
    refine ((hx.mul_left (n^2)).add_right 1).trans ?_
    rwa [show n^2*n^5=n^7 by ring]

/-- The factor L is kept here. Cancellation of L would require extra
coprimality at primes where the two seventh roots agree. -/
theorem geometric_data {n m Q S B L : ℤ} (hq : Q ≠ 0)
    (hs : Q*S=n^7+1) (hb : Q*B=m^2+n^3) (hl : Q*L=n^2*m+1)
    (hd : n^7+1 ∣ m^7+1) :
    let x := -(n^2*m)
    B = L*n^3*(1+x) + S*m^2 ∧ S ∣ L*(x^6+x^5+x^4+x^3+x^2+x+1) := by
  intro x
  constructor
  · apply mul_left_cancel₀ hq
    dsimp only [x]
    linear_combination hb - m^2*hs - n^3*(1-n^2*m)*hl
  · obtain ⟨w,hw⟩ := hd
    refine ⟨n^14*w+1-n^7, ?_⟩
    apply mul_left_cancel₀ hq
    dsimp only [x]
    linear_combination
      ((-(n^2*m))^6+(-(n^2*m))^5+(-(n^2*m))^4+(-(n^2*m))^3+
        (-(n^2*m))^2+(-(n^2*m))+1)*hl + n^14*hw - (n^14*w+1-n^7)*hs

set_option maxHeartbeats 800000 in
private theorem norm_identity {R : Type*} [CommRing R] (x : R) :
    (-(1+x)^7)^3-57*(-(1+x)^7)^2-289*(-(1+x)^7)+1 =
    (x^6+x^5+x^4+x^3+x^2+x+1) *
    (-x^15-20*x^14-189*x^13-1120*x^12-4655*x^11-14364*x^10-33915*x^9-
      62074*x^8-87971*x^7-95018*x^6-75467*x^5-40964*x^4-12635*x^3-
      532*x^2+972*x+232) := by ring

/- Norm for the full complement, without any assumption on its factorization. -/
set_option maxHeartbeats 800000 in
theorem full_norm {n m B L S x : ℤ} (hn : S ∣ n^7+1)
    (hb : B=L*n^3*(1+x)+S*m^2)
    (hg : S ∣ L*(x^6+x^5+x^4+x^3+x^2+x+1)) :
    S ∣ B^21 - 57*B^14*L^7 - 289*B^7*L^14 + L^21 := by
  have he : B ≡ L*n^3*(1+x) [ZMOD S] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-m^2, by linear_combination -hb⟩
  have hn' : n^7 ≡ -1 [ZMOD S] := by
    symm
    apply Int.modEq_iff_dvd.mpr
    simpa using hn
  have hz : B^7 ≡ L^7*(-(1+x)^7) [ZMOD S] := by
    refine (he.pow 7).trans ?_
    have hh := ((hn'.pow 3).mul_left (L^7)).mul_right ((1+x)^7)
    convert hh using 1 <;> ring
  have hv := ((hz.pow 3).sub (((hz.pow 2).mul_left 57).mul_right (L^7))).sub
    ((hz.mul_left 289).mul_right (L^14))
  apply Int.modEq_zero_iff_dvd.mp
  refine Int.ModEq.trans (b := L^21*((-(1+x)^7)^3-57*(-(1+x)^7)^2-289*(-(1+x)^7)+1)) ?_ ?_
  · convert hv.add_right (L^21) using 1 <;> ring
  · apply Int.modEq_zero_iff_dvd.mpr
    rw [norm_identity, show L^21=L^20*L by ring, mul_assoc, ← mul_assoc L, ← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg _) _

/-- On the linear factor the first root is fixed, so only one sextic occurs. -/
theorem shifted_norm {n m B L S x : ℤ} (hs : n+1 ∣ S)
    (hb : B=L*n^3*(1+x)+S*m^2)
    (hg : S ∣ L*(x^6+x^5+x^4+x^3+x^2+x+1)) :
    n+1 ∣ B^6+5*B^5*L+11*B^4*L^2+13*B^3*L^3+9*B^2*L^4+3*B*L^5+L^6 := by
  have he : B ≡ -L*(1+x) [ZMOD n+1] := by
    obtain ⟨t,ht⟩ := hs
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-L*(1+x)*(n^2-n+1)-t*m^2, by linear_combination -hb - m^2*ht⟩
  have hv := ((((((he.pow 6).add (((he.pow 5).mul_left 5).mul_right L)).add
    (((he.pow 4).mul_left 11).mul_right (L^2))).add
    (((he.pow 3).mul_left 13).mul_right (L^3))).add
    (((he.pow 2).mul_left 9).mul_right (L^4))).add
    ((he.mul_left 3).mul_right (L^5))).add_right (L^6)
  apply Int.modEq_zero_iff_dvd.mp
  refine hv.trans (Int.modEq_zero_iff_dvd.mpr ?_)
  convert! dvd_mul_of_dvd_right (hs.trans hg) (L^5) using 1
  all_goals first | rfl | ring

/-- Factorization of the full norm into the four possible local norms. -/
theorem factor_norm (B L : ℤ) :
    B^21-57*B^14*L^7-289*B^7*L^14+L^21 =
    (B^3-B^2*L-2*B*L^2+L^3) *
    (B^6-2*B^5*L+4*B^4*L^2-8*B^3*L^3+9*B^2*L^4-4*B*L^5+L^6) *
    (B^6-2*B^5*L+4*B^4*L^2-B^3*L^3+2*B^2*L^4+3*B*L^5+L^6) *
    (B^6+5*B^5*L+11*B^4*L^2+13*B^3*L^3+9*B^2*L^4+3*B*L^5+L^6) := by ring

set_option maxHeartbeats 700000 in
private theorem label0 {R : Type*} [CommRing R] {x B L : R}
    (hx : x^6+x^5+x^4+x^3+x^2+x+1=0)
    (hb : B = -L*x^3*(1+x^2*x^0)) :
    B^6-2*B^5*L+4*B^4*L^2-8*B^3*L^3+9*B^2*L^4-4*B*L^5+L^6 = 0 := by
  have he : B = -L*(x^3+x^5) := by
    linear_combination hb
  rw [he]
  linear_combination L^6*(x^24-x^23+6*x^22-6*x^21+15*x^20-13*x^19+18*x^18-9*x^17+4*x^16+11*x^15-16*x^14+25*x^13-16*x^12+11*x^11+5*x^10-10*x^9+17*x^8-8*x^7+5*x^6+4*x^5-4*x^4+4*x^3-x+1)*hx

set_option maxHeartbeats 700000 in
private theorem label1 {R : Type*} [CommRing R] {x B L : R}
    (hx : x^6+x^5+x^4+x^3+x^2+x+1=0)
    (hb : B = -L*x^3*(1+x^2*x^1)) :
    B^6-2*B^5*L+4*B^4*L^2-8*B^3*L^3+9*B^2*L^4-4*B*L^5+L^6 = 0 := by
  have he : B = -L*(x^3+x^6) := by
    linear_combination hb
  rw [he]
  linear_combination L^6*(x^30-x^29+6*x^27-6*x^26+17*x^24-16*x^23-x^22+30*x^21-24*x^20-6*x^19+39*x^18-22*x^17-16*x^16+41*x^15-12*x^14-24*x^13+37*x^12-4*x^11-22*x^10+26*x^9-x^8-12*x^7+13*x^6-4*x^4+4*x^3-x+1)*hx

set_option maxHeartbeats 700000 in
private theorem label2 {R : Type*} [CommRing R] {x B L : R}
    (hx : x^6+x^5+x^4+x^3+x^2+x+1=0) (h7 : x^7=1)
    (hb : B = -L*x^3*(1+x^2*x^2)) :
    B^6+5*B^5*L+11*B^4*L^2+13*B^3*L^3+9*B^2*L^4+3*B*L^5+L^6 = 0 := by
  have he : B = -L*(x^3+x^0) := by
    linear_combination hb - L*x^0*h7
  rw [he]
  linear_combination L^6*(x^12-x^11+x^9-x^8+x^6-x^4+x^3-x+1)*hx

set_option maxHeartbeats 700000 in
private theorem label3 {R : Type*} [CommRing R] {x B L : R}
    (hx : x^6+x^5+x^4+x^3+x^2+x+1=0) (h7 : x^7=1)
    (hb : B = -L*x^3*(1+x^2*x^3)) :
    B^6-2*B^5*L+4*B^4*L^2-B^3*L^3+2*B^2*L^4+3*B*L^5+L^6 = 0 := by
  have he : B = -L*(x^3+x^1) := by
    linear_combination hb - L*x^1*h7
  rw [he]
  linear_combination L^6*(x^12-x^11+6*x^10-4*x^9+13*x^8-5*x^7+14*x^6-3*x^5+10*x^4-4*x^3+5*x^2-4*x+1)*hx

set_option maxHeartbeats 700000 in
private theorem label4 {R : Type*} [CommRing R] {x B L : R}
    (hx : x^6+x^5+x^4+x^3+x^2+x+1=0) (h7 : x^7=1)
    (hb : B = -L*x^3*(1+x^2*x^4)) :
    B^6-2*B^5*L+4*B^4*L^2-B^3*L^3+2*B^2*L^4+3*B*L^5+L^6 = 0 := by
  have he : B = -L*(x^3+x^2) := by
    linear_combination hb - L*x^2*h7
  rw [he]
  linear_combination L^6*(x^12+5*x^11+9*x^10+7*x^9+3*x^8+x^7-x^6+2*x^5+5*x^4-3*x^2-x+1)*hx

set_option maxHeartbeats 700000 in
private theorem label6 {R : Type*} [CommRing R] {x B L : R}
    (hx : x^6+x^5+x^4+x^3+x^2+x+1=0) (h7 : x^7=1)
    (hb : B = -L*x^3*(1+x^2*x^6)) :
    B^3-B^2*L-2*B*L^2+L^3 = 0 := by
  have he : B = -L*(x^3+x^4) := by
    linear_combination hb - L*x^4*h7
  rw [he]
  linear_combination L^3*(-x^6-2*x^5+2*x^3-x+1)*hx

/-- A separated prime power divides one of the four explicit factors. -/
theorem label_norm {n m r e : ℕ} {B L : ℤ} (hr : r.Prime) (hr7 : r ≠ 7)
    (he : 0 < e) (hF : ((r^e : ℕ) : ℤ) ∣ (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1)
    (hd : n^7+1 ∣ m^7+1) (hsep : ¬ r ∣ n^5-m)
    (hb : (B : ZMod (r^e)) = (L : ZMod (r^e))*n^3*(1-((n : ZMod (r^e))^2*m))) :
    let t := ((r^e : ℕ) : ℤ)
    t ∣ B^3-B^2*L-2*B*L^2+L^3 ∨
    t ∣ B^6-2*B^5*L+4*B^4*L^2-8*B^3*L^3+9*B^2*L^4-4*B*L^5+L^6 ∨
    t ∣ B^6-2*B^5*L+4*B^4*L^2-B^3*L^3+2*B^2*L^4+3*B*L^5+L^6 ∨
    t ∣ B^6+5*B^5*L+11*B^4*L^2+13*B^3*L^3+9*B^2*L^4+3*B*L^5+L^6 := by
  intro t
  obtain ⟨i,hi,hiM⟩ := root_index_of_prime_power hr hr7 he hF hd
  let x := -(n : ZMod (r^e))
  have hx : x^6+x^5+x^4+x^3+x^2+x+1 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (r^e)).mpr hF
    push_cast at h
    dsimp only [x]
    linear_combination h
  have h7 : x^7=1 := by linear_combination (x-1)*hx
  have hb' : (B : ZMod (r^e)) = -(L : ZMod (r^e))*x^3*(1+x^2*x^i) := by
    rw [hb]
    dsimp only [x]
    rw [hiM]
    ring
  have cast_dvd (z : ℤ) (hz : (z : ZMod (r^e))=0) : t ∣ z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  interval_cases i
  · right; left
    apply cast_dvd
    push_cast
    exact label0 hx hb'
  · right; left
    apply cast_dvd
    push_cast
    exact label1 hx hb'
  · right; right; right
    apply cast_dvd
    push_cast
    exact label2 hx h7 hb'
  · right; right; left
    apply cast_dvd
    push_cast
    exact label3 hx h7 hb'
  · right; right; left
    apply cast_dvd
    push_cast
    exact label4 hx h7 hb'
  · exfalso
    apply hsep
    have hh : (r^e) ∣ n^5-m := by
      by_cases h : m ≤ n^5
      · apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub h,Nat.cast_pow]
        linear_combination -hiM
      · simp [Nat.sub_eq_zero_of_le (by omega : n^5 ≤ m)]
    exact (dvd_pow_self _ he.ne').trans hh
  · left
    apply cast_dvd
    push_cast
    exact label6 hx h7 hb'

private theorem small_factor {t w L T : ℤ} (hL : 2 ≤ L)
    (hdiv : t ∣ w) (hmod : L ∣ w-1) (hlo : -T ≤ w) (hhi : w ≤ T) : t ≤ T := by
  have hw : w ≠ 0 := by
    intro hh
    have hu : L ∣ 1 := by simpa [hh] using hmod
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) hu
    omega
  rcases lt_or_gt_of_ne hw with h | h
  · exact (Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hdiv)).trans (by omega)
  · exact (Int.le_of_dvd h hdiv).trans hhi

set_option maxHeartbeats 800000 in
theorem unit_norm_bound {L t : ℤ} (hL : 15 ≤ L)
    (hf : t ∣ 1-L-2*L^2+L^3 ∨
      t ∣ 1-2*L+4*L^2-8*L^3+9*L^4-4*L^5+L^6 ∨
      t ∣ 1-2*L+4*L^2-L^3+2*L^4+3*L^5+L^6 ∨
      t ∣ 1+5*L+11*L^2+13*L^3+9*L^4+3*L^5+L^6) :
    t ≤ 2*L^6 := by
  have hl : 0<L := by omega
  have p1 := mul_le_mul_of_nonneg_right hL hl.le
  have p2 := mul_le_mul_of_nonneg_right hL (pow_nonneg hl.le 2)
  have p3 := mul_le_mul_of_nonneg_right hL (pow_nonneg hl.le 3)
  have p4 := mul_le_mul_of_nonneg_right hL (pow_nonneg hl.le 4)
  have p5 := mul_le_mul_of_nonneg_right hL (pow_nonneg hl.le 5)
  rcases hf with h | h | h | h
  · apply small_factor (show 2 ≤ L by omega) h
    · exact ⟨-1-2*L+L^2,by ring⟩
    · linarith
    · linarith
  · apply small_factor (show 2 ≤ L by omega) h
    · exact ⟨-2+4*L-8*L^2+9*L^3-4*L^4+L^5,by ring⟩
    · linarith
    · linarith
  · apply small_factor (show 2 ≤ L by omega) h
    · exact ⟨-2+4*L-L^2+2*L^3+3*L^4+L^5,by ring⟩
    · linarith
    · linarith
  · apply small_factor (show 2 ≤ L by omega) h
    · exact ⟨5+11*L+13*L^2+9*L^3+3*L^4+L^5,by ring⟩
    · linarith
    · linarith

/-- A quadratic height bound valid before and after removing any
common divisor of the two quotients. -/
theorem height {n m D B L : ℕ} (hn : 3 ≤ n) (hm : m<n^3)
    (hb : D*B=m^2+n^3) (hl : D*L=n^2*m+1) : D*L^2<n^4*B := by
  have hn0 : 0<n := by omega
  have hlh := congrArg (fun a : ℕ => a^2) hl
  have hbh := congrArg (fun a : ℕ => a*n^4) hb
  have hn2 : 3<n^2 := by nlinarith
  have hn5 : 1<n^5 := one_lt_pow₀ (by omega) (by decide)
  have hnm := Nat.mul_lt_mul_of_pos_left hm (pow_pos hn0 2)
  have hhigh := Nat.mul_lt_mul_of_pos_left hn2 (pow_pos hn0 5)
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  nlinarith only [hlh,hbh,hnm,hhigh,hn5]

/-- The exact discriminant forces the second quotient below half the
square root of the input. -/
theorem small_discriminant {n m Q L : ℕ} (hn : 3 ≤ n)
    (hq : n^3<Q) (hsmall : Q*L^2<n^4) (he : Q=m^2+n^3)
    (hl : Q*L=n^2*m+1) :
    4*L^2≤n ∧ ((n:ℤ)^2-2*L*m)^2=(n:ℤ)^4-4*(L:ℤ)^2*n^3+4*L := by
  have hL : L<n := by
    by_contra! h
    have hh := Nat.mul_le_mul_left Q (show n ≤ L^2 by nlinarith)
    have ht := Nat.mul_lt_mul_of_pos_right hq (show 0<n by omega)
    nlinarith only [hh,ht,hsmall]
  have he' : (Q:ℤ)=(m:ℤ)^2+n^3 := by exact_mod_cast he
  have hl' : (Q:ℤ)*L=(n:ℤ)^2*m+1 := by exact_mod_cast hl
  have hd : ((n:ℤ)^2-2*L*m)^2=(n:ℤ)^4-4*(L:ℤ)^2*n^3+4*L := by
    linear_combination 4*(L:ℤ)*hl' - 4*(L:ℤ)^2*he'
  refine ⟨?_,hd⟩
  by_contra! h
  have hn' : 3 ≤ (n:ℤ) := by exact_mod_cast hn
  have hL' : (L:ℤ)<n := by exact_mod_cast hL
  have h' : (n:ℤ)+1≤4*(L:ℤ)^2 := by exact_mod_cast (show n+1≤4*L^2 by omega)
  have hi := mul_le_mul_of_nonneg_right h' (show 0 ≤ (n:ℤ)^3 by positivity)
  have ht : 4*(L:ℤ)<(n:ℤ)^3 := by
    have hv : (4:ℤ) ≤ (n:ℤ)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ (n:ℤ) by positivity), hL']
  nlinarith only [sq_nonneg ((n:ℤ)^2-2*L*m), hd,hi,ht]

/-- When the first quotient is one, every prime of S separates m from
n⁵, including those dividing n+1. Every divisor is then 1 modulo 14. -/
theorem unit_support {n m Q S : ℕ} (hn : 3 ≤ n) (hm : m<n^3)
    (hs : Q*S=n^7+1) (hc : Q.Coprime S) (hb : Q=m^2+n^3)
    (hd : n^7+1 ∣ m^7+1) :
    ∀ d : ℕ, d ∣ S → d ≡ 1 [MOD 14] := by
  have hsn : S ∣ n^7+1 := ⟨Q,by rw [← hs,mul_comm]⟩
  have hle : m ≤ n^5 := hm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hy : n^7+1 ∣ (n^5)^7+1 := by
    rw [show (n^5)^7=(n^7)^5 by ring]
    have h := (show Odd 5 by decide).add_dvd_pow_add_pow ((n:ℤ)^7) 1
    simp only [one_pow] at h
    exact_mod_cast h
  have hdiff : n^7+1 ∣ (n^5)^7-m^7 := by simpa using Nat.dvd_sub hy hd
  intro d
  induction d using Nat.recOnMul with
  | zero =>
    intro h
    have h0 := zero_dvd_iff.mp (h.trans hsn)
    omega
  | one => intro _; exact Nat.ModEq.refl 1
  | mul a b ha hb' =>
    intro h
    simpa using (ha ((dvd_mul_right a b).trans h)).mul (hb' ((dvd_mul_left b a).trans h))
  | prime r hr =>
    intro hrs
    have hrn := hrs.trans hsn
    have hne : ¬r ∣ n^5-m := by
      intro h
      have hM : m ≡ n^5 [MOD r] := (Nat.modEq_iff_dvd' hle).mpr h
      have hq : r ∣ Q := by
        rw [hb]
        apply Nat.modEq_zero_iff_dvd.mp
        refine ((hM.pow 2).add_right (n^3)).trans ?_
        rw [show (n^5)^2+n^3=(n^7+1)*n^3 by ring]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hrn _)
      exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hc hq hrs)
    have hny : ¬r ∣ n^5 := by
      intro h
      have hh := Nat.dvd_sub (hrn.trans hy) (h.trans (dvd_pow_self _ (by decide : 7 ≠ 0)))
      exact hr.not_dvd_one (by simpa using hh)
    have h7 := seven_order hr hny hle (hrn.trans hdiff) hne
    have ho := hr.odd_of_ne_two (by intro h; subst r; norm_num at h7)
    obtain ⟨k,hk⟩ := ho
    symm
    apply (Nat.modEq_iff_dvd' (show 1≤r by omega)).mpr
    omega

theorem unit_residues {n m Q S L : ℕ} (hs : Q*S=n^7+1)
    (hl : Q*L=n^2*m+1) (hd : n+1 ∣ S)
    (hsup : ∀ d : ℕ, d ∣ S → d ≡ 1 [MOD 14]) :
    14 ∣ n ∧ L ≡ 1 [MOD 14] := by
  have hn0 := hsup (n+1) hd
  have hn : 14 ∣ n := by
    simpa using (Nat.modEq_iff_dvd' (show 1≤n+1 by omega)).mp hn0.symm
  have hn' := Nat.modEq_zero_iff_dvd.mpr hn
  have hq : Q ≡ 1 [MOD 14] := by
    calc
      Q = Q*1 := (mul_one _).symm
      _ ≡ Q*S [MOD 14] := (hsup S dvd_rfl).symm.mul_left Q
      _ = n^7+1 := hs
      _ ≡ 1 [MOD 14] := by simpa using (hn'.pow 7).add_right 1
  refine ⟨hn,?_⟩
  calc
    L = 1*L := (one_mul _).symm
    _ ≡ Q*L [MOD 14] := hq.symm.mul_right L
    _ = n^2*m+1 := hl
    _ ≡ 1 [MOD 14] := by simpa using ((hn'.pow 2).mul_right m).add_right 1

theorem skip_first {n m L : ℕ} (hn : 3≤n) (hl : 0<L) (hc : L ≡ 1 [MOD 14])
    (hshift : n+1 ∣ 1+5*L+11*L^2+13*L^3+9*L^4+3*L^5+L^6)
    (hd : ((n:ℤ)^2-2*L*m)^2=(n:ℤ)^4-4*(L:ℤ)^2*n^3+4*L) : 15≤L := by
  have he : L≠1 := by
    intro h
    subst L
    norm_num at hshift
    have h42 : n=42 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 43)).mp hshift with h|h <;> omega
    subst n
    norm_num at hd
    let z := (1764:ℤ)-2*(m:ℤ)
    have hz : z^2=2815348 := by simpa [z] using hd
    have h0 : 0 ≤ (z-1677)*(z-1678) := by
      rcases le_or_gt z 1677 with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have h1 : 0 ≤ (z+1677)*(z+1678) := by
      rcases le_or_gt z (-1678) with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith only [hz,mul_nonneg h0 h1,congrArg (fun w : ℤ => w^2) hz]
  have hh := (Nat.modEq_iff_dvd' (show 1 ≤ L by omega)).mp hc.symm
  omega

/-- A second factor must remain after removing the whole witness
power, even when m² exceeds n³. -/
theorem remaining_mass {n Q S L C t : ℕ} (hn : 3≤n)
    (hsec : 4*L^2≤n) (hb : Q*L^2<n^4)
    (hs : Q*S=n^7+1) (hc : (n+1)*C=S)
    (hsup : ∀ d : ℕ, d ∣ S → d ≡ 1 [MOD 14])
    (hd : t ∣ C) (hsize : t ≤ 2*L^6) : 29*t ≤ C := by
  have hn0 : 0<n := by omega
  have hhi : 8*Q*t < n^6 := by
    have h1 := Nat.mul_le_mul_left (8*Q) hsize
    have h2 := Nat.mul_le_mul_left (Q*L^2) (Nat.pow_le_pow_left hsec 2)
    have h3 := Nat.mul_lt_mul_of_pos_right hb (pow_pos hn0 2)
    nlinarith only [h1,h2,h3]
  have hLo : n^6<2*Q*C := by
    have hh : Q*((n+1)*C)=n^7+1 := hc ▸ hs
    have h1 := Nat.mul_le_mul_right (Q*C) (show n+1≤2*n by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    nlinarith only [hh,h1]
  have hlt : 4*t < C := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*Q)
    nlinarith only [hhi,hLo]
  obtain ⟨w,hw⟩ := hd
  have hw4 : 4<w := by
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    nlinarith only [hw,hlt]
  have hwS : w ∣ S := by rw [←hc,hw]; exact dvd_mul_of_dvd_right (dvd_mul_left w t) _
  have hw1 := (Nat.modEq_iff_dvd' (show 1≤w by omega)).mp (hsup w hwS).symm
  have hw15 : w≠15 := by
    intro h
    subst w
    have h3 := hsup 3 ((by decide : 3 ∣ 15).trans hwS)
    exact (by decide : ¬3 ≡ 1 [MOD 14]) h3
  have hw29 : 29≤w := by omega
  rw [hw,mul_comm 29]
  exact Nat.mul_le_mul_left t hw29

/-- The remaining congruence has degree six in the two quotients
and does not contain the original candidate m. -/
theorem oriented_norm {n m B L S x : ℤ} (hn : S ∣ n^7+1)
    (hb : B=L*n^3*(1+x)+S*m^2)
    (hg : S ∣ L*(x^6+x^5+x^4+x^3+x^2+x+1)) :
    let y := n^4*B
    S ∣ y^6+5*y^5*L+11*y^4*L^2+13*y^3*L^3+9*y^2*L^4+3*y*L^5+L^6 := by
  intro y
  have he : y ≡ -L*(1+x) [ZMOD S] := by
    obtain ⟨t,ht⟩ := hn
    apply Int.modEq_iff_dvd.mpr
    dsimp only [y]
    exact ⟨-L*(1+x)*t-n^4*m^2, by linear_combination -n^4*hb - L*(1+x)*ht⟩
  have hv := ((((((he.pow 6).add (((he.pow 5).mul_left 5).mul_right L)).add
    (((he.pow 4).mul_left 11).mul_right (L^2))).add
    (((he.pow 3).mul_left 13).mul_right (L^3))).add
    (((he.pow 2).mul_left 9).mul_right (L^4))).add
    ((he.mul_left 3).mul_right (L^5))).add_right (L^6)
  apply Int.modEq_zero_iff_dvd.mp
  refine hv.trans (Int.modEq_zero_iff_dvd.mpr ?_)
  convert! dvd_mul_of_dvd_right hg (L^5) using 1
  all_goals first | rfl | ring

/-- Any common factor of B and L can be moved into the original divisor.
This leaves a primitive direction for the norm test. -/
theorem primitive_divisor {n m Q B L : ℕ} (hb : Q*B=m^2+n^3)
    (hl : Q*L=n^2*m+1) (hL : 0<L) :
    ∃ g b l : ℕ, 0<g ∧ B=g*b ∧ L=g*l ∧ b.Coprime l ∧
      Q*g ∣ n^7+1 ∧ Q*g ∣ n^5-m := by
  let g := B.gcd L
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hL
  have hbg : g*(B/g)=B := Nat.mul_div_cancel' (Nat.gcd_dvd_left B L)
  have hlg : g*(L/g)=L := Nat.mul_div_cancel' (Nat.gcd_dvd_right B L)
  have h1 : Q*g ∣ m^2+n^3 := ⟨B/g,by rw [mul_assoc,hbg,hb]⟩
  have h2 : Q*g ∣ n^2*m+1 := ⟨L/g,by rw [mul_assoc,hlg,hl]⟩
  have hd : Q*g ∣ n^5-m := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_left h1 (n^2)) (dvd_mul_of_dvd_left h2 m)
    rwa [show (m^2+n^3)*n^2=m^2*n^2+n^5 by ring,
      show (n^2*m+1)*m=m^2*n^2+m by ring, Nat.add_sub_add_left] at h
  have hN : Q*g ∣ n^7+1 := by
    apply Int.natCast_dvd_natCast.mp
    have ha := Int.natCast_dvd_natCast.mpr h1
    have hz := Int.natCast_dvd_natCast.mpr h2
    push_cast at ha hz ⊢
    convert! dvd_sub (dvd_mul_of_dvd_left ha ((n:ℤ)^4))
      (dvd_mul_of_dvd_left hz ((n:ℤ)^2*m-1)) using 1
    all_goals first | rfl | ring
  exact ⟨g,B/g,L/g,hg,hbg.symm,hlg.symm,Nat.coprime_div_gcd_div_gcd hg,hN,hd⟩

theorem norm_ne_zero {b l : ℕ} (h : b.Coprime l) :
    (b:ℤ)^21-57*(b:ℤ)^14*l^7-289*(b:ℤ)^7*l^14+l^21 ≠ 0 := by
  intro hh
  have hB : (b:ℤ) ∣ (l:ℤ)^21 :=
    ⟨57*(b:ℤ)^13*l^7+289*(b:ℤ)^6*l^14-b^20,by linear_combination hh⟩
  have hL : (l:ℤ) ∣ (b:ℤ)^21 :=
    ⟨57*(b:ℤ)^14*l^6+289*(b:ℤ)^7*l^13-l^20,by linear_combination hh⟩
  have h1 := Nat.eq_one_of_dvd_coprimes (h.pow_right 21) dvd_rfl (by exact_mod_cast hB)
  have h2 := Nat.eq_one_of_dvd_coprimes (h.symm.pow_right 21) dvd_rfl (by exact_mod_cast hL)
  subst b
  subst l
  norm_num at hh

/-- Eliminate the candidate from the exact size and carry relations. -/
theorem short_shape {n m D S B L : ℕ} (hn : 3≤n) (hm : m<n^3) (hd : 0<D)
    (hs : D*S=n^7+1) (hb : D*B=m^2+n^3) (hl : D*L=n^2*m+1) :
    D*L^2+S=n^4*B+2*L ∧ n^2*L<S ∧ n^2 ∣ D*L-1 := by
  have hn0 : 0<n := by omega
  refine ⟨?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hd
    have hh := congrArg (fun a : ℕ => a^2) hl
    have hv := congrArg (fun a : ℕ => n^4*a) hb
    nlinarith only [hh,hv,hs,hl]
  · apply Nat.lt_of_mul_lt_mul_left (a := D)
    have hh := Nat.mul_le_mul_left (n^4) (show m+1≤n^3 by omega)
    have hv := congrArg (fun a : ℕ => n^2*a) hl
    have hp := Nat.pow_le_pow_right hn0 (show 2≤4 by decide)
    nlinarith only [hh,hv,hp,hs]
  · rw [hl,Nat.add_sub_cancel]
    exact dvd_mul_right _ _

/-- Specialize the local norm to the complete primary component of F. -/
theorem primary_norm {n m r D S B L : ℕ} (hr : r.Prime) (hr7 : 7 ∣ r-1)
    (hrF : r ∣ (n^7+1)/(n+1)) (hrD : ¬r ∣ D)
    (hsep : ¬r ∣ n^5-m) (hd : n^7+1 ∣ m^7+1)
    (hs : D*S=n^7+1)
    (hb : (B:ℤ)=(L:ℤ)*n^3*(1+ -((n:ℤ)^2*m))+(S:ℤ)*m^2) :
    let t := r^(((n^7+1)/(n+1)).factorization r)
    let b := (B:ℤ)
    let l := (L:ℤ)
    t ∣ S ∧ ((t:ℤ) ∣ b^3-b^2*l-2*b*l^2+l^3 ∨
      (t:ℤ) ∣ b^6-2*b^5*l+4*b^4*l^2-8*b^3*l^3+9*b^2*l^4-4*b*l^5+l^6 ∨
      (t:ℤ) ∣ b^6-2*b^5*l+4*b^4*l^2-b^3*l^3+2*b^2*l^4+3*b*l^5+l^6 ∨
      (t:ℤ) ∣ b^6+5*b^5*l+11*b^4*l^2+13*b^3*l^3+9*b^2*l^4+3*b*l^5+l^6) := by
  intro t b l
  let F := (n^7+1)/(n+1)
  have hF : (n+1)*F=n^7+1 := Nat.mul_div_cancel' (shift_dvd n)
  have hF0 : F≠0 := by intro h0; simp [h0] at hF
  have he := hr.factorization_pos_of_dvd hF0 hrF
  have ht : t ∣ F := Nat.ordProj_dvd F r
  have htN : t ∣ n^7+1 := ht.trans (Nat.div_dvd_of_dvd (shift_dvd n))
  have htS : t ∣ S := by
    rw [←hs] at htN
    exact ((hr.coprime_iff_not_dvd.mpr hrD).pow_left _).dvd_of_dvd_mul_left htN
  have hFz : (F:ℤ)=(n:ℤ)^6-n^5+n^4-n^3+n^2-n+1 := by
    apply mul_left_cancel₀ (by positivity : (n:ℤ)+1 ≠ 0)
    have h : ((n:ℤ)+1)*F=(n:ℤ)^7+1 := by exact_mod_cast hF
    rw [h]
    ring
  refine ⟨htS,label_norm hr (by intro h; subst r; norm_num at hr7) he ?_ hd hsep ?_⟩
  · rw [←hFz]
    exact Int.natCast_dvd_natCast.mpr ht
  · have hh := congrArg (Int.castRingHom (ZMod t)) hb
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr htS
    simp only [Int.coe_castRingHom] at hh
    push_cast at hh
    simpa [b,l,hz,sub_eq_add_neg] using hh

/-- The unit case has a sparse discriminant, an explicit finite divisor
test for each L, and at least two distinct cyclotomic primes left. -/
def H1 : Prop :=
  ∀ n p r L : ℕ, 3≤n → p.Prime → r.Prime → r≠p →
    let N := n^7+1
    let F := N/(n+1)
    let Q := p^(N.factorization p)
    let S := N/Q
    let t := r^(F.factorization r)
    let l := (L:ℤ)
    let y := (n:ℤ)^4
    Q ∣ F → n^3<Q → 7 ∣ r-1 → r ∣ F → ¬r ∣ n+1 →
    14 ∣ n → L ≡ 1 [MOD 14] → 15≤L → 4*L^2≤n →
    Q*L^2+S=n^4+2*L → Q*L^2<n^4 → n^2 ∣ Q*L-1 → n^2*L<S →
    (∃ z : ℤ, z^2=(n:ℤ)^4-4*l^2*n^3+4*l) →
    (∀ d : ℕ, d ∣ S → d ≡ 1 [MOD 14]) →
    n+1 ∣ 1+5*L+11*L^2+13*L^3+9*L^4+3*L^5+L^6 →
    t ∣ F/Q → t≤2*L^6 → 29*t≤F/Q →
    (S:ℤ) ∣ 1-57*l^7-289*l^14+l^21 →
    ¬ (S:ℤ) ∣ y^6+5*y^5*l+11*y^4*l^2+13*y^3*l^3+9*y^2*l^4+3*y*l^5+l^6

/-- Above the unit quotient, remove all common content. The complement
is a divisor of an explicit nonzero integer depending only on B and L.
The residual sextic tests the alignment of its roots with n. -/
def H2 : Prop :=
  ∀ n p r g B L : ℕ, 3≤n → p.Prime → r.Prime → r≠p →
    let N := n^7+1
    let F := N/(n+1)
    let Q := p^(N.factorization p)
    let D := Q*g
    let S := N/D
    let t := r^(F.factorization r)
    let b := (B:ℤ)
    let l := (L:ℤ)
    let y := (n:ℤ)^4*b
    let P := b^21-57*b^14*l^7-289*b^7*l^14+l^21
    Q ∣ F → n^3<Q → Q<2*n^4 → 7 ∣ r-1 → r ∣ F → ¬r ∣ n+1 →
    0<g → 0<B → 0<L → B.Coprime L → 2≤g*B → g*B<n^3 → g*L<n^2 →
    D*S=N → D*L^2+S=n^4*B+2*L → D*L^2<n^4*B →
    n^2*L<S → n^2 ∣ D*L-1 → n^3+1<D*L → D*L<n^5+1 →
    P≠0 → (S:ℤ) ∣ P → t ∣ S →
    ((t:ℤ) ∣ b^3-b^2*l-2*b*l^2+l^3 ∨
      (t:ℤ) ∣ b^6-2*b^5*l+4*b^4*l^2-8*b^3*l^3+9*b^2*l^4-4*b*l^5+l^6 ∨
      (t:ℤ) ∣ b^6-2*b^5*l+4*b^4*l^2-b^3*l^3+2*b^2*l^4+3*b*l^5+l^6 ∨
      (t:ℤ) ∣ b^6+5*b^5*l+11*b^4*l^2+13*b^3*l^3+9*b^2*l^4+3*b*l^5+l^6) →
    ¬ (S:ℤ) ∣ y^6+5*y^5*l+11*y^4*l^2+13*y^3*l^3+9*y^2*l^4+3*y*l^5+l^6

theorem raw_bounds {n Q m B L : ℕ} (hn : 3≤n) (hm : m<n^3) (hq : n^3<Q)
    (hb : Q*B=m^2+n^3) (hl : Q*L=n^2*m+1) :
    0<B ∧ 0<L ∧ B<n^3 ∧ L<n^2 := by
  have hn0 : 0<n := by omega
  have hp : 0<n^3 := by positivity
  have hb0 : 0<B := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hb; omega)
  have hl0 : 0<L := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hl; omega)
  refine ⟨hb0,hl0,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := Q)
    have h1 := Nat.mul_le_mul_right (n^3) (show n^3+1≤Q by omega)
    have h2 := Nat.pow_lt_pow_left hm (by decide : 2≠0)
    nlinarith only [h1,h2,hb]
  · apply Nat.lt_of_mul_lt_mul_left (a := Q)
    have h1 := Nat.mul_le_mul_right (n^2) (show n^3+1≤Q by omega)
    have h2 := Nat.mul_lt_mul_of_pos_left hm (pow_pos hn0 2)
    have hh : 0<n^2 := by positivity
    nlinarith only [h1,h2,hl,hh]


set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H2_R2.H2 := by
  intro unit larger n p r hn hp hr hrp N Q M hQF hQlo hQhi hMlo hMhi hr7 hrF hrn _ hsep hrest
  let F := N/(n+1)
  let t := r^(F.factorization r)
  have hn0 : 0<n := by omega
  have hQ0 : 0<Q := by omega
  have hQN : Q ∣ n^7+1 := Nat.ordProj_dvd N p
  have hN0 : N ≠ 0 := by dsimp [N]; omega
  have hFN : (n+1)*F=N := Nat.mul_div_cancel' (shift_dvd n)
  have hd : n^7+1 ∣ M^7+1 := (complementary_test n p hp).mpr hrest
  obtain ⟨⟨B,hB⟩,⟨L,hL⟩⟩ := short_quotients (m:=M) hQN rfl
  have hb := hB.symm
  have hl := hL.symm
  obtain ⟨hB0,hL0,hBlo,hLlo⟩ := raw_bounds hn hMhi hQlo hb hl
  have hd' : (n:ℤ)^7+1 ∣ (M:ℤ)^7+1 := by exact_mod_cast hd
  by_cases hu : B=1
  · subst B
    let S := N/Q
    let C := F/Q
    have hs : Q*S=n^7+1 := Nat.mul_div_cancel' hQN
    have hns : (n+1)*C=S := by
      apply Nat.eq_of_mul_eq_mul_left hQ0
      rw [mul_left_comm,show Q*C=F from Nat.mul_div_cancel' hQF,hFN,hs]
    have hsd : n+1 ∣ S := ⟨C,hns.symm⟩
    have hco : Q.Coprime S := (Nat.coprime_ordCompl hp hN0).pow_left _
    have he : Q=M^2+n^3 := by simpa using hb
    have hsup := unit_support hn hMhi hs hco he hd
    obtain ⟨hn14,hL14⟩ := unit_residues hs hl hsd hsup
    have hheight : Q*L^2<n^4 := by simpa using height hn hMhi hb hl
    obtain ⟨h4,hdisc⟩ := small_discriminant hn hQlo hheight he hl
    obtain ⟨hshape,hbound,hmod⟩ := short_shape hn hMhi hQ0 hs hb hl
    have hs' : (Q:ℤ)*S=(n:ℤ)^7+1 := by exact_mod_cast hs
    have hnS : (S:ℤ) ∣ (n:ℤ)^7+1 := ⟨Q,by rw [mul_comm,hs']⟩
    obtain ⟨hgeo,hpoly⟩ := geometric_data (n:=(n:ℤ)) (m:=(M:ℤ)) (B:=1) (L:=(L:ℤ))
      (by positivity : (Q:ℤ) ≠ 0) hs' (by exact_mod_cast hb) (by exact_mod_cast hl) hd'
    have hsh := shifted_norm (by exact_mod_cast hsd : (n:ℤ)+1 ∣ (S:ℤ)) hgeo hpoly
    norm_num only [one_pow,one_mul,mul_one] at hsh
    have hsh' : n+1 ∣ 1+5*L+11*L^2+13*L^3+9*L^4+3*L^5+L^6 := by exact_mod_cast hsh
    have h15 := skip_first hn hL0 hL14 hsh' hdisc
    have hrQ : ¬r ∣ Q := by
      intro h
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))
    obtain ⟨_,hlocal⟩ := primary_norm (B:=1) (L:=L) hr hr7 hrF hrQ hsep hd hs (by simpa using hgeo)
    norm_num only [Nat.cast_one,one_pow,one_mul,mul_one] at hlocal
    have hts : t ≤ 2*L^6 := by
      exact_mod_cast unit_norm_bound (by exact_mod_cast h15 : (15:ℤ)≤L) hlocal
    have htC : t ∣ C := by
      apply (Nat.dvd_div_iff_mul_dvd hQF).mpr
      exact (((Nat.coprime_primes hp hr).mpr hrp.symm).pow_left _ |>.pow_right _).mul_dvd_of_dvd_of_dvd
        hQF (Nat.ordProj_dvd F r)
    have hmass := remaining_mass hn h4 hheight hs hns hsup htC hts
    have hnorm := full_norm hnS hgeo hpoly
    have htest := oriented_norm hnS hgeo hpoly
    apply unit n p r L hn hp hr hrp hQF hQlo hr7 hrF hrn hn14 hL14 h15 h4
      (by simpa using hshape) hheight hmod hbound ⟨_,hdisc⟩ hsup hsh' htC hts hmass
    · simpa only [one_pow,mul_one] using hnorm
    · simpa only [mul_one] using htest
  · obtain ⟨g,b,l,hg,hbg,hlg,hcop,hDN,hDM⟩ := primitive_divisor hb hl hL0
    let D := Q*g
    let S := N/D
    have hD0 : 0<D := Nat.mul_pos hQ0 hg
    have hs : D*S=n^7+1 := Nat.mul_div_cancel' hDN
    have hbl : 0<b := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hbg; omega)
    have hll : 0<l := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hlg; omega)
    have hb' : D*b=M^2+n^3 := by dsimp only [D]; rw [mul_assoc,←hbg,hb]
    have hl' : D*l=n^2*M+1 := by dsimp only [D]; rw [mul_assoc,←hlg,hl]
    have hheight := height hn hMhi hb' hl'
    obtain ⟨hshape,hbound,hmod⟩ := short_shape hn hMhi hD0 hs hb' hl'
    have hLo : n^3+1<D*l := by nlinarith only [hl',Nat.mul_lt_mul_of_pos_left hMlo (pow_pos hn0 2)]
    have hHi : D*l<n^5+1 := by nlinarith only [hl',Nat.mul_lt_mul_of_pos_left hMhi (pow_pos hn0 2)]
    have hs' : (D:ℤ)*S=(n:ℤ)^7+1 := by exact_mod_cast hs
    have hnS : (S:ℤ) ∣ (n:ℤ)^7+1 := ⟨D,by rw [mul_comm,hs']⟩
    obtain ⟨hgeo,hpoly⟩ := geometric_data (n:=(n:ℤ)) (m:=(M:ℤ)) (B:=(b:ℤ)) (L:=(l:ℤ))
      (by positivity : (D:ℤ) ≠ 0) hs' (by exact_mod_cast hb') (by exact_mod_cast hl') hd'
    have hrD : ¬r ∣ D := fun h => hsep (h.trans hDM)
    obtain ⟨htS,hlocal⟩ := primary_norm hr hr7 hrF hrD hsep hd hs hgeo
    exact larger n p r g b l hn hp hr hrp hQF hQlo hQhi hr7 hrF hrn hg hbl hll hcop
      (by omega) (by omega) (by omega) hs hshape hheight hbound hmod hLo hHi
      (norm_ne_zero hcop) (full_norm hnS hgeo hpoly) htS hlocal (oriented_norm hnS hgeo hpoly)

end OMA.R_oeis_a066023_R3_H2_R2_H2_R1
