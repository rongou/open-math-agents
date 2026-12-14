import OMAReductions.R_oeis_a308394_R1
import Mathlib

/-! Exclude the quadratic branch and settle odd exponents against a cube. The cube squeeze follows Mackenzie with an elementary final argument. -/

namespace OMA.R_oeis_a308394_R1_H2_R1

private theorem power_gap {x y k : ℕ} (hxy : x<y) (hk : 2≤k) :
    x^k + (y-x)*y^(k-1) ≤ y^k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have hxpow := Nat.pow_le_pow_left hxy.le m
  have hmul := Nat.mul_le_mul_left x hxpow
  have he : x + (y-x) = y := by omega
  rw [Nat.succ_sub_one,pow_succ',pow_succ']
  calc
    _ ≤ x*y^m+(y-x)*y^m := Nat.add_le_add_right hmul _
    _ = y*y^m := by rw [← add_mul,he]

/-- The exponent of the smaller base is strictly larger. -/
theorem exponent_order {p q a b : ℕ}
    (hp : 2≤p) (hpq : p<q) (hb : 2≤b) (h : (p^a+q=q^b+p)) : b<a := by
  by_contra! hab
  have hpa := Nat.pow_le_pow_right (show 0<p by omega) hab
  have hgap := power_gap hpq hb
  have hquot : 2≤q^(b-1) := by
    have hh := Nat.pow_le_pow_right (show 0<q by omega) (show 1≤b-1 by omega)
    simpa using (show 2≤q^1 from by simpa using (show 2≤q by omega)) |>.trans hh
  have hfactor := Nat.mul_le_mul_left (q-p) hquot
  change p^a+q=q^b+p at h
  omega

/-- A common exponent divisor would turn the collision into two distinct
same-degree powers with a gap at least the larger root. -/
theorem exponent_coprime {p q a b : ℕ}
    (hp : 0<p) (hq : 2≤q) (hpq : p<q) (hb : 0<b) (h : (p^a+q=q^b+p)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let d := Nat.gcd a b
  have hd0 : 0<d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a b) hb
  by_contra hD
  have hd : 2≤d := by omega
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right a b
  change a=d*u at hu
  change b=d*v at hv
  have hv0 : 1≤v := by
    by_contra! he
    have : v=0 := by omega
    simp [this] at hv
    omega
  let x := p^u
  let y := q^v
  have he : x^d+q=y^d+p := by
    change p^a+q=q^b+p at h
    simpa [hu,hv,mul_comm d,pow_mul,x,y] using h
  have hxy : x<y := by
    by_contra! hbad
    have hpw := Nat.pow_le_pow_left hbad d
    omega
  have hyq : q≤y := by simpa [y] using Nat.pow_le_pow_right (show 0<q by omega) hv0
  have hyle : y≤y^(d-1) := by
    simpa using Nat.pow_le_pow_right (show 0<y by omega) (show 1≤d-1 by omega)
  have hmul : y^(d-1) ≤ (y-x)*y^(d-1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hgap := power_gap hxy hd
  omega

/-- There is no collision with quadratic exponent at the larger odd-prime base. -/
theorem no_larger_quadratic {p q a : ℕ}
    (hp : 2<p) (hq : q.Prime) (hpq : p<q) (ha : 2≤a) :
    ¬(p^a+q=q^2+p) := by
  intro h
  have hco := exponent_coprime (by omega) (by omega) hpq (by decide : 0<2) h
  have haOdd : Odd a := by
    rcases Nat.even_or_odd a with he | ho
    · obtain ⟨j,hj⟩ := he
      have hd : 2∣a := ⟨j,by omega⟩
      have hd' := Nat.dvd_gcd hd (dvd_refl 2)
      rw [hco.gcd_eq_one] at hd'
      norm_num at hd'
    · exact ho
  obtain ⟨k,hk⟩ := haOdd
  have hk1 : 1≤k := by omega
  let x := p^k
  have hpx : p≤x := by simpa [x] using Nat.pow_le_pow_right (by omega : 0<p) hk1
  have hx : 3≤x := by omega
  have he : p*((x-1)*(x+1))+p = p^a := by
    have hsub : (x-1)*(x+1)+1=x*x := by
      zify [show 1≤x by omega]
      ring
    calc
      _ = p*(((x-1)*(x+1))+1) := by ring
      _ = p*(x*x) := by rw [hsub]
      _ = p^a := by rw [hk,pow_succ',two_mul,pow_add]
  have hbal : q*(q-1)=p*((x-1)*(x+1)) := by
    change p^a+q=q^2+p at h
    rw [← he,pow_two] at h
    rw [Nat.mul_sub,mul_one]
    omega
  have hqgt : x+1<q := by
    by_contra! hle
    have hmul := Nat.mul_le_mul hle (show q-1≤x by omega)
    have hfac : (x+1)*x < p*((x-1)*(x+1)) := by
      have hpmin : 3*(x-1) ≤ p*(x-1) := Nat.mul_le_mul_right _ (by omega)
      have hbase : x < p*(x-1) := by omega
      calc
        _ = x*(x+1) := Nat.mul_comm _ _
        _ < (p*(x-1))*(x+1) := Nat.mul_lt_mul_of_pos_right hbase (by omega)
        _ = _ := Nat.mul_assoc _ _ _
    omega
  have hd : q ∣ p*((x-1)*(x+1)) := hbal ▸ dvd_mul_right q (q-1)
  have hdp : ¬q∣p := Nat.not_dvd_of_pos_of_lt (by omega) hpq
  rcases hq.dvd_mul.mp ((hq.dvd_mul.mp hd).resolve_left hdp) with h₁ | h₂
  · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<x-1) (by omega : x-1<q)) h₁
  · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<x+1) hqgt) h₂

private theorem scaled {p q m L : ℤ} (hm : m=p*L)
    (he : p*(m^2-1)=q^3-q) : L*(q^3-q)=m^3-m := by
  rw [← he]
  calc
    _ = (p*L)*(m^2-1) := by ring
    _ = _ := by rw [← hm]; ring

private theorem small_positive_difference {p d : ℤ}
    (hp : 3≤p) (hd : 0<d) (h : p*d<4) : p=3 ∧ d=1 := by
  have hp' := mul_le_mul_of_nonneg_left (show 1≤d by omega) (show 0≤p by omega)
  have ep : p=3 := by omega
  subst p
  exact ⟨rfl,by omega⟩

/-- If the rescaled base is one above a multiple of q, the two
neighboring powers differ by one and p must be three. -/
theorem cube_plus_one_squeeze {p q m L j : ℤ} (hp : 3≤p) (hq : 5≤q) (hj : 1≤j)
    (hm : m=p*L) (he : p*(m^2-1)=q^3-q) (hjm : m=j*q+1) :
    p=3 ∧ L=j^3+1 := by
  have hq0 : 0<q := by omega
  have hcancel : p*j^2*q+2*p*j=q^2-1 := by
    apply mul_right_cancel₀ (show q≠0 by omega)
    rw [hjm] at he
    linear_combination he
  have hz := scaled hm he
  rw [hjm] at hz
  have hgap : (L-j^3)*q^2=L+3*j^2*q+2*j := by
    apply mul_right_cancel₀ (show q≠0 by omega)
    linear_combination hz
  have hL : 0<L := by
    by_contra! hbad
    have hnon := mul_nonpos_of_nonneg_of_nonpos (show 0≤p by omega) hbad
    have hpos := mul_pos (show 0<j by omega) hq0
    omega
  have hdiff : 0<L-j^3 := by
    have hR : 0<L+3*j^2*q+2*j := by positivity
    exact pos_of_mul_pos_left (hgap ▸ hR) (sq_nonneg q)
  have hpj : 0≤p*j := mul_nonneg (by omega) (by omega)
  have hcap : p*j^2<q := by
    apply lt_of_mul_lt_mul_right (a := q) ?_ hq0.le
    nlinarith only [hcancel,hpj]
  have hpj_le : p*j≤p*j^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hj,sq_nonneg (j-1)]) (by omega)
  have h3j : 3*j ≤ p*j := mul_le_mul_of_nonneg_right hp (by omega)
  have hjq : j≤q-3 := by omega
  have hmq := mul_le_mul_of_nonneg_right hjq hq0.le
  have hmul : p*(L-j^3)*q^2=m+3*(p*j^2*q)+2*p*j := by
    linear_combination p*hgap - hm
  have hscaled : p*(L-j^3)*q^2<4*q^2 := by
    rw [hmul,hjm]
    have hstrict := mul_lt_mul_of_pos_right hcap hq0
    nlinarith only [hmq,hstrict,hpj_le,hcap,hq]
  have hf := lt_of_mul_lt_mul_right hscaled (sq_nonneg q)
  obtain ⟨ep,ed⟩ := small_positive_difference hp hdiff hf
  exact ⟨ep,by omega⟩

/-- The other residue has the reversed unit gap. -/
theorem cube_minus_one_squeeze {p q m L j : ℤ} (hp : 3≤p) (hq : 5≤q) (hj : 2≤j)
    (hm : m=p*L) (he : p*(m^2-1)=q^3-q) (hjm : m=j*q-1) :
    p=3 ∧ j^3=L+1 := by
  have hq0 : 0<q := by omega
  have hcancel : p*j^2*q-2*p*j=q^2-1 := by
    apply mul_right_cancel₀ (show q≠0 by omega)
    rw [hjm] at he
    linear_combination he
  have hz := scaled hm he
  rw [hjm] at hz
  have hgap : (j^3-L)*q^2=3*j^2*q-2*j-L := by
    apply mul_right_cancel₀ (show q≠0 by omega)
    linear_combination -hz
  have hjq : (j-1)*q ≤ j*q-2 := by nlinarith only [hq]
  have hmul := mul_le_mul_of_nonneg_left hjq (show 0≤p*j by positivity)
  have hcap : p*j*(j-1)<q := by
    apply lt_of_mul_lt_mul_right (a := q) ?_ hq0.le
    nlinarith only [hmul,hcancel]
  have hprod : p*j ≤ p*j*(j-1) := by
    have h1 : (1 : ℤ) ≤ j-1 := by omega
    simpa using mul_le_mul_of_nonneg_left h1 (show 0≤p*j by positivity)
  have hpj : p*j<q := hprod.trans_lt hcap
  have hjp : j≤p*j := by
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ)≤p by omega) (show 0≤j by omega)
  have hmq := mul_lt_mul_of_pos_right (hjp.trans_lt hpj) hq0
  have hpm : 0<p*j := by positivity
  have hqSq : 4*q < q^2 := by nlinarith only [mul_pos (show 0<q-4 by omega) hq0]
  have hident : p*(j^3-L)*q^2=3*q^2-3+4*p*j-m := by
    linear_combination p*hgap + 3*hcancel + hm
  have hlow : 0 < p*(j^3-L)*q^2 := by
    rw [hident,hjm]
    nlinarith only [hmq,hpm,hqSq]
  have high : p*(j^3-L)*q^2 < 4*q^2 := by
    rw [hident]
    have hmm : 0 ≤ m := by
      rw [hjm]
      nlinarith only [mul_nonneg (show 0≤j-2 by omega) hq0.le,hq]
    nlinarith only [hpj,hmm,hqSq]
  have hdiff := pos_of_mul_pos_right (pos_of_mul_pos_left hlow (sq_nonneg q)) (show 0≤p by omega)
  have hf := lt_of_mul_lt_mul_right high (sq_nonneg q)
  obtain ⟨ep,ed⟩ := small_positive_difference hp hdiff hf
  exact ⟨ep,by omega⟩

private theorem divisor_eq_three {D t : ℕ} (hd : D∣3^t) (hm : D%9=3) : D=3 := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  by_cases h : 2≤k
  · have hv : 9∣3^k := by simpa using (pow_dvd_pow 3 h : 3^2 ∣ 3^k)
    have he := Nat.dvd_iff_mod_eq_zero.mp hv
    omega
  · interval_cases k
    · norm_num at hm
    · rfl

private theorem odd_cube_mod_three (j : ℕ) : j^3%3=j%3 := by
  have hj := Nat.mod_lt j (by decide : 0<3)
  rw [Nat.pow_mod]
  interval_cases (j%3) <;> decide

/-- The special Catalan equation 3^t = j^3+1 is elementary by factorization. -/
theorem three_pow_eq_cube_add_one {t j : ℕ} (ht : 0<t) (he : 3^t=j^3+1) :
    t=2 ∧ j=2 := by
  let D := j^2+1-j
  have hDj : D+j=j^2+1 := by
    change (j^2+1-j)+j=j^2+1
    have hsq : j ≤ j^2+1 := by nlinarith [Nat.zero_le j]
    omega
  have hF : (j+1)*D=j^3+1 := by
    calc
      _ = (j+1)*(j^2+1)-((j+1)*j) := by
        change (j+1)*(j^2+1-j) = _
        rw [Nat.mul_sub]
      _ = _ := by
        have h : (j+1)*(j^2+1) = (j+1)*j+(j^3+1) := by ring
        omega
  have hmod : j%3=2 := by
    have h3 : 3∣3^t := dvd_pow_self _ ht.ne'
    rw [he, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, odd_cube_mod_three] at h3
    omega
  have hD : D%9=3 := by
    have hmodD := congrArg (·%9) hDj
    change (D+j)%9=(j^2+1)%9 at hmodD
    rw [Nat.add_mod D j, Nat.add_mod (j^2) 1, Nat.pow_mod] at hmodD
    have hl := Nat.mod_lt j (by decide : 0<9)
    interval_cases hj9 : j%9 <;> omega
  have hdiv : D∣3^t := by rw [he,←hF]; exact dvd_mul_left _ _
  have hEq := divisor_eq_three hdiv hD
  have hj : j=2 := by
    have hj2 : 2≤j := by omega
    by_contra hh
    have h3 : 3≤j := by omega
    have hjj := Nat.mul_le_mul_right j h3
    rw [← pow_two] at hjj
    omega
  subst j
  have ht' := Nat.pow_right_injective (by decide : 2≤3) (show 3^t=3^2 by simpa using he)
  exact ⟨ht',rfl⟩

/-- No positive power of three is immediately below a positive cube. -/
theorem cube_ne_three_pow_add_one {t j : ℕ} (ht : 0<t) (he : j^3=3^t+1) : False := by
  let D := j^2+j+1
  have hj : 1≤j := by
    by_contra! h
    have hj0 : j=0 := by omega
    simp [hj0] at he
  have hF : (j-1)*D=3^t := by
    have hE : (j-1)*D+1=j^3 := by
      change (j-1)*(j^2+j+1)+1=j^3
      zify [hj]
      ring
    omega
  have hmod : j%3=1 := by
    have hh := congrArg (·%3) he
    have hd := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 ht.ne')
    rw [odd_cube_mod_three,Nat.add_mod,hd] at hh
    omega
  have hD : D%9=3 := by
    change (j^2+j+1)%9=3
    rw [Nat.add_mod (j^2+j) 1, Nat.add_mod (j^2) j, Nat.pow_mod]
    have hl := Nat.mod_lt j (by decide : 0<9)
    interval_cases hj9 : j%9 <;> omega
  have hdiv : D∣3^t := by rw [←hF]; exact dvd_mul_left _ _
  have hEq := divisor_eq_three hdiv hD
  change j^2+j+1=3 at hEq
  have hj1 : j=1 := by
    by_contra hh
    have h2 : 2≤j := by omega
    have hp := Nat.pow_le_pow_left h2 2
    omega
  rw [hj1,one_pow] at he
  have hh := pow_pos (by decide : 0<3) t
  omega

/-- An odd exponent colliding with a cube at the larger prime gives
the unique triple of bases and exponent behind 2184. -/
theorem odd_exponent_cube {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 2<p) (hpq : p<q) (ha : 3<a) (hao : Odd a) (he : (p^a+q=q^3+p)) :
    p=3 ∧ q=13 ∧ a=7 := by
  obtain ⟨k,hk⟩ := hao
  have hk2 : 2 ≤ k := by omega
  let m := p^k
  let L := p^(k-1)
  have hm : m=p*L := by
    change p^k=p*p^(k-1)
    rw [← pow_succ',show k-1+1=k by omega]
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ hp.pos
  have hq5 : 5 ≤ q := by
    have ho := hq.eq_two_or_odd.resolve_left (by omega)
    omega
  have hP : p*m^2=p^a := by
    calc
      _ = p*p^(k+k) := by simp [m,pow_add,pow_two]
      _ = _ := by rw [hk,two_mul,pow_succ']
  have hb : (p:ℤ)*((m:ℤ)^2-1)=(q:ℤ)^3-q := by
    change p^a+q=q^3+p at he
    have he' : (p:ℤ)^a+q=(q:ℤ)^3+p := by exact_mod_cast he
    have hP' : (p:ℤ)*(m:ℤ)^2=(p:ℤ)^a := by exact_mod_cast hP
    nlinarith only [he',hP']
  have hmq : q < m := by
    by_contra! hle
    have hle' : (m:ℤ) ≤ q := by exact_mod_cast hle
    have hpq' : (p:ℤ)<q := by exact_mod_cast hpq
    have hq5' : (5:ℤ) ≤ q := by exact_mod_cast hq5
    have hp0 : (0:ℤ) ≤ p := by positivity
    have hsq : (m:ℤ)^2 ≤ (q:ℤ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle') (show 0 ≤ (q:ℤ)+m by positivity)]
    have hleft := mul_le_mul_of_nonneg_left (sub_le_sub_right hsq 1) hp0
    have hright := mul_lt_mul_of_pos_right hpq' (show 0<(q:ℤ)^2-1 by nlinarith)
    nlinarith only [hleft,hright,hb]
  have hqD : q ∣ p*((m-1)*(m+1)) := by
    have hFactor : p*((m-1)*(m+1))=q*(q-1)*(q+1) := by
      zify [hm1,hq.one_le]
      linear_combination hb
    rw [hFactor, mul_assoc]
    exact dvd_mul_right _ _
  have hqNot : ¬ q∣p := Nat.not_dvd_of_pos_of_lt hp.pos hpq
  rcases hq.dvd_mul.mp ((hq.dvd_mul.mp hqD).resolve_left hqNot) with hminus | hplus
  · obtain ⟨j,hj⟩ := hminus
    have hj1 : 1 ≤ j := by
      by_contra! hh
      have : j=0 := by omega
      rw [this,mul_zero] at hj
      omega
    have hrel : (m:ℤ)=j*(q:ℤ)+1 := by
      zify [hm1] at hj
      nlinarith only [hj]
    have hm' : (m:ℤ)=p*(L:ℤ) := by exact_mod_cast hm
    obtain ⟨ep,hjL⟩ := cube_plus_one_squeeze (by exact_mod_cast (show 3 ≤ p by omega))
      (by exact_mod_cast hq5) (by exact_mod_cast hj1) hm' hb hrel
    have ep' : p=3 := by exact_mod_cast ep
    subst p
    have hLe : L=j^3+1 := by exact_mod_cast hjL
    change 3^(k-1)=j^3+1 at hLe
    obtain ⟨eT,eJ⟩ := three_pow_eq_cube_add_one (by omega) hLe
    have ek : k=3 := by omega
    have hem : m=27 := by simp [m,ek]
    have eq : q=13 := by
      rw [eJ] at hj
      omega
    exact ⟨rfl,eq,by omega⟩
  · obtain ⟨j,hj⟩ := hplus
    have j2 : 2 ≤ j := by
      by_contra! hh
      have hprod := Nat.mul_le_mul_left q (show j ≤ 1 by omega)
      rw [Nat.mul_one] at hprod
      omega
    have hrel : (m:ℤ)=j*(q:ℤ)-1 := by
      zify at hj
      nlinarith only [hj]
    have hm' : (m:ℤ)=p*(L:ℤ) := by exact_mod_cast hm
    obtain ⟨ep,hjL⟩ := cube_minus_one_squeeze (by exact_mod_cast (show 3 ≤ p by omega))
      (by exact_mod_cast hq5) (by exact_mod_cast j2) hm' hb hrel
    have ep' : p=3 := by exact_mod_cast ep
    subst p
    have hLe : j^3=L+1 := by exact_mod_cast hjL
    change j^3=3^(k-1)+1 at hLe
    exact (cube_ne_three_pow_add_one (by omega) hLe).elim

private theorem quartic_cube_congruence {p q j e : ℤ} (hp : p≠0)
    (he : e=1 ∨ e= -1) (hj : q=p*j+e) (h : p^4+q=q^3+p) :
    p ∣ 2*j+1 := by
  refine ⟨p^2-p*j^3-3*e*j^2,?_⟩
  apply mul_left_cancel₀ hp
  rw [hj] at h
  rcases he with rfl | rfl <;> linear_combination -h

private theorem quartic_cube_large {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hmin : 7≤p) (hpq : p<q) (h : (p^4+q=q^3+p)) : False := by
  have hp0 : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q:ℤ) := by exact_mod_cast hq.pos
  have hInt : (p:ℤ)^4+q=(q:ℤ)^3+p := by exact_mod_cast h
  have hfac : q*((q-1)*(q+1))=p*(p^3-1) := by
    have hp1 : 1≤p^3 := Nat.one_le_pow _ _ hp.pos
    zify [hq.one_le,hp1]
    linear_combination -hInt
  have hd : p∣q*((q-1)*(q+1)) := by rw [hfac]; exact dvd_mul_right _ _
  have hpqNo : ¬p∣q := fun hd' =>
    hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd')
  have hcases : ∃ j : ℕ, 0<j ∧ ∃ e : ℤ, (e=1 ∨ e= -1) ∧ (q:ℤ)=p*j+e := by
    rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_left hpqNo) with hminus | hplus
    · obtain ⟨j,hj⟩ := hminus
      refine ⟨j,?_ ,1,Or.inl rfl,?_⟩
      · by_contra! he
        have : j=0 := by omega
        rw [this,mul_zero] at hj
        omega
      · zify [hq.one_le] at hj
        linarith
    · obtain ⟨j,hj⟩ := hplus
      refine ⟨j,?_, -1,Or.inr rfl,?_⟩
      · by_contra! he
        have : j=0 := by omega
        rw [this,mul_zero] at hj
        omega
      · zify at hj
        linarith
  obtain ⟨j,hj,e,he,hQ⟩ := hcases
  have hcong := quartic_cube_congruence hp0.ne' he hQ hInt
  have hp_le : (p:ℤ) ≤ 2*(j:ℤ)+1 := Int.le_of_dvd (by positivity) hcong
  have hbound : (p:ℤ)*((p:ℤ)-1) ≤ 2*((q:ℤ)+1) := by
    have hmul := mul_le_mul_of_nonneg_left hp_le hp0.le
    rcases he with rfl | rfl <;> nlinarith only [hmul,hQ]
  have hp7 : (7:ℤ)≤p := by exact_mod_cast hmin
  have hQ' : (p:ℤ)^2≤3*((q:ℤ)-1) := by
    nlinarith only [hbound,hp7,mul_nonneg (show 0≤(p:ℤ)-7 by omega) hp0.le]
  have hpower : ((p:ℤ)^2)^3 ≤ (3*((q:ℤ)-1))^3 :=
    pow_le_pow_left₀ (sq_nonneg _) hQ' _
  have hcomp : ((q:ℤ)-1)^3≤(q:ℤ)^3-q := by
    nlinarith only [mul_nonneg (show 0≤(q:ℤ)-1 by omega) (show 0≤3*(q:ℤ)-1 by omega)]
  have hcomp' := mul_le_mul_of_nonneg_left hcomp (show (0:ℤ)≤27 by decide)
  have hpSq : (27:ℤ)<(p:ℤ)^2 := by
    have hprod := mul_nonneg (show 0≤(p:ℤ)-7 by omega) (show 0≤(p:ℤ)+7 by positivity)
    nlinarith only [hp7,hprod]
  have hlo := mul_lt_mul_of_pos_right hpSq (pow_pos hp0 4)
  nlinarith only [hInt,hpower,hcomp',hlo]

/-- The remaining even exponent below eight in the cube branch is excluded. -/
theorem no_quartic_cube {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 2<p) (hpq : p<q) (h : (p^4+q=q^3+p)) : False := by
  by_cases h7 : 7≤p
  · exact quartic_cube_large hp hq h7 hpq h
  have hInt : (p:ℤ)^4+q=(q:ℤ)^3+p := by exact_mod_cast h
  have hp5 : p=3 ∨ p=5 := by
    have hn4 : p≠4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have hn6 : p≠6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
    omega
  have hqBound : q<13 := by
    by_contra! hq13
    have hQ : (13:ℤ)≤q := by exact_mod_cast hq13
    have hh : (13:ℤ)^3-13≤(q:ℤ)^3-q := by
      have hh := mul_nonneg (show 0≤(q:ℤ)-13 by omega)
        (show 0≤(q:ℤ)^2+13*q+168 by positivity)
      nlinarith only [hh]
    rcases hp5 with rfl | rfl <;> norm_num at hInt hh <;> linarith
  have hq5 : 5≤q := by
    have ho := hq.eq_two_or_odd.resolve_left (by omega)
    omega
  rcases hp5 with rfl | rfl <;> interval_cases q <;> norm_num at hInt

/-- Only higher even exponents remain when the larger prime is cubed. -/
def H1 : Prop :=
  ∀ p q a : ℕ, p.Prime → q.Prime → 2 < p → p < q → 8 ≤ a →
    Even a → a.Coprime 3 → p^a + q = q^3 + p → False

/-- The branch in which the larger prime exponent is at least four. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → 2 < p → p < q → 4 ≤ b →
    b < a → a.Coprime b → p^a + q = q^b + p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R1.H2 := by
  intro cube higher p q r s cofactor hp hq hp3 hpq _ _ hr hs hleft hright
  let a := r+1
  let b := s+1
  have hl : p^a = p*q*cofactor+p := by change p^(r+1)=_; rw [pow_succ',hleft]; ring
  have hh : q^b = p*q*cofactor+q := by change q^(s+1)=_; rw [pow_succ',hright]; ring
  have h : p^a+q=q^b+p := by omega
  have hval : p^a-p=p*q*cofactor := by omega
  have ha : 2≤a := by dsimp [a]; omega
  have hb2 : 2≤b := by dsimp [b]; omega
  have hab := exponent_order hp.two_le hpq hb2 h
  have hc := exponent_coprime hp.pos hq.two_le hpq (show 0<b by omega) h
  have hb3 : 3≤b := by
    by_contra! hsmall
    have hb : b=2 := by omega
    rw [hb] at h
    exact no_larger_quadratic hp3 hq hpq ha h
  rw [← hval]
  by_cases hb : b=3
  · rw [hb] at h hc
    rcases Nat.even_or_odd a with he | ho
    · have ha8 : 8≤a := by
        obtain ⟨k,hk⟩ := he
        by_contra! hbad
        have hcase : a=4 ∨ a=6 := by omega
        rcases hcase with h4 | h6
        · rw [h4] at h
          exact no_quartic_cube hp hq hp3 hpq h
        · rw [h6] at hc
          norm_num [Nat.Coprime] at hc
      exact (cube p q a hp hq hp3 hpq ha8 he hc h).elim
    · obtain ⟨ep,_,ea⟩ := odd_exponent_cube hp hq hp3 hpq (by omega) ho h
      rw [ep,ea]
      decide
  · exact (higher p q a b hp hq hp3 hpq (by omega) hab hc h).elim

end OMA.R_oeis_a308394_R1_H2_R1
