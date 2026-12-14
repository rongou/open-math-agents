import OMAReductions.R_oeis_a066023_R4_H1_R1
import Mathlib

/- Integral carry descent following @geespe's second-descent coordinates
   from PR #217272, specialized to the merged integral adjacent split. -/

namespace OMA.R_oeis_a066023_R4_H1_R1_H1_R1

private theorem square_remainder {a b B : ℤ} (hB : 0<B) (hBa : B<a)
    (hd : (a-b)^2<a) (hmod : a∣B-b^2) : B=(a-b)^2 := by
  have hdiv : a∣B-(a-b)^2 := by
    have h : a∣b^2-(a-b)^2 := ⟨2*b-a,by ring⟩
    simpa only [sub_add_sub_cancel] using dvd_add hmod h
  have hsmall : |B-(a-b)^2|<a :=
    abs_lt.mpr ⟨by linarith only [hB,hd],by linarith only [hBa,sq_nonneg (a-b)]⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdiv hsmall)

/-- The shifted relation and the cubic carry give an integral point on
Cremona 405c1 when the second remainder is the square of the first gap. -/
private theorem point_of_square_remainder {n a b c H : ℤ} (hn : 0<n) (ha : 0<a)
    (hba : b<a) (hab : IsCoprime a b)
    (hc : c*(a*n^2+b)=n*b^3-a^3)
    (hB : n*(a-b)^2=a^2-a*b+b^2-H) (hH : H=(a-b)^2-c) :
    n*H=(a-b)*(a+b) ∧ (a-b)∣n ∧ ∃ y : ℤ, y^2+n*y=n^3-n^2+1 := by
  have hnd : n*(a-b)^2=a*b+c := by linear_combination hB-hH
  have hcub : n^2*c+n*b*(a-2*b)+(a-b)*(a+b)=0 := by
    have h : a*(n^2*c+n*b*(a-2*b)+(a-b)*(a+b))=0 := by
      linear_combination hc+b*hnd
    exact (mul_eq_zero.mp h).resolve_left ha.ne'
  have hnH : n*H=(a-b)*(a+b) := by
    have h : (n+1)*((a-b)*(a+b)-n*H)=0 := by
      linear_combination hcub-n*hB-n^2*hH
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by omega))).symm
  have had : IsCoprime a (a-b) := by
    obtain ⟨x,y,hxy⟩ := hab
    exact ⟨x+y,-y,by linear_combination hxy⟩
  have hbd : IsCoprime b (a-b) := by
    obtain ⟨x,y,hxy⟩ := hab
    exact ⟨x+y,x,by linear_combination hxy⟩
  have hDH : IsCoprime (a-b) H := by
    rw [show H=a*b+(a-b)*((1-n)*(a-b)) by linear_combination hB]
    exact (had.symm.mul_right hbd.symm).add_mul_left_right _
  have hdiv : (a-b)∣n := hDH.dvd_of_dvd_mul_right ⟨a+b,hnH⟩
  obtain ⟨N,hN⟩ := hdiv
  have hNH : N*H=a+b := by
    apply mul_left_cancel₀ (show a-b≠0 by omega)
    linear_combination hnH-H*hN
  refine ⟨hnH,⟨N,hN⟩,N*b-1,?_⟩
  have hscaled : N^2*(a^2-a*b+b^2)-N*(a+b)=n^3 := by
    calc
      _ = N^2*(a^2-a*b+b^2-H) := by linear_combination N*hNH
      _ = n^3 := by rw [←hB,hN]; ring
  rw [hN] at hscaled ⊢
  linear_combination hscaled

/-- The canonical integral chart supplies the two second-descent remainders. -/
private theorem integral_coordinates {n a b c k : ℤ} (hn : 0<n) (hb : 0<b)
    (hba : b<a) (han : a<n)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hheight : n*a<b^3)
    (hk : k*(a*n^2+b)+a=b*n^5) (hint : n+1∣k+1) :
    ∃ B H : ℤ, 0<c ∧ 0<B ∧ B<a ∧ a∣B-b^2 ∧
      n*B=a^2-a*b+b^2-H ∧ H=B-c := by
  have ha : 0<a := hb.trans hba
  have hS : 0<a*n^2+b := by positivity
  have hc0 : 0<c := by
    apply (mul_pos_iff_of_pos_right hS).mp
    have h1 := mul_lt_mul_of_pos_left hheight hn
    have h2 := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ han ha.le (by decide : 2≠0)) ha
    nlinarith only [hc,h1,h2]
  have hca : c<a := by
    apply lt_of_mul_lt_mul_right (a := a*n^2+b) _ hS.le
    have h1 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hba hb.le (by decide : 3≠0)) hn
    have h2 := mul_lt_mul_of_pos_left han (show 0<a^2*n by positivity)
    nlinarith only [hc,h1,h2,mul_pos ha hb,pow_pos ha 3]
  have hkc : a^2*k=a*b*n^3-b^2*n+c := by
    apply mul_right_cancel₀ hS.ne'
    linear_combination a^2*hk-hc
  obtain ⟨q,hq⟩ := hint
  let B := a^2*q-a*b*(n^2-n+1)+b^2
  have hr : (n+1)*B=a^2-a*b+b^2+c := by
    dsimp [B]
    linear_combination hkc-a^2*hq
  have Cpos : 0<a^2-a*b+b^2 := by
    nlinarith only [mul_pos ha (sub_pos.mpr hba),sq_nonneg b]
  have hB : 0<B := by
    apply pos_of_mul_pos_right (a := n+1) _ (by omega)
    linarith only [hr,Cpos,hc0]
  have hBa : B<a := by
    apply lt_of_mul_lt_mul_left (a := n+1) _ (by omega)
    have h1 := mul_lt_mul_of_pos_left han ha
    nlinarith only [hr,h1,hca,mul_pos hb (sub_pos.mpr hba)]
  have hmod : a∣B-b^2 := ⟨a*q-b*(n^2-n+1),by dsimp [B]; ring⟩
  refine ⟨B,B-c,hc0,hB,hBa,hmod,?_,rfl⟩
  linear_combination hr

/-- The large-carry integral child of the canonical chart maps to 405c1. -/
private theorem integral_large_chart {n a b c k : ℤ} (hn : 0<n) (hb : 0<b)
    (hba : b<a) (han : a<n) (hab : IsCoprime a b) (hd : (a-b)^2<a)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hheight : n*a<b^3)
    (hk : k*(a*n^2+b)+a=b*n^5) (hint : n+1∣k+1) :
    (a-b)∣n ∧ ∃ y : ℤ, y^2+n*y=n^3-n^2+1 := by
  obtain ⟨B,H,_,hB,hBa,hmod,hchart,hH⟩ := integral_coordinates hn hb hba han hc hheight hk hint
  have hBs : B=(a-b)^2 := square_remainder hB hBa hd hmod
  rw [hBs] at hchart hH
  exact (point_of_square_remainder hn (hb.trans hba) hba hab hc hchart hH).2

private theorem scaled_reduced_height {n a b c B H t u : ℤ} (hn : 0<n) (ha : 0<a)
    (hc : c*(a*n^2+b)=n*b^3-a^3)
    (hB : n*B=u*(a^2-a*b+b^2)-H) (hH : H=B-u*c)
    (hrem : B=u*(a-b)^2-a*t) : n*H=u*(a-b)*(a+b)-b*t := by
  have hk : u*n*(a-b)^2=u*a*b+u*c+a*t*(n+1) := by
    linear_combination hB-hH-(n+1)*hrem
  have hcub : u*(n^2*c+n*b*(a-2*b)+(a-b)*(a+b))-b*t*(n+1)=0 := by
    have h : a*(u*(n^2*c+n*b*(a-2*b)+(a-b)*(a+b))-b*t*(n+1))=0 := by
      linear_combination u*hc+b*hk
    exact (mul_eq_zero.mp h).resolve_left ha.ne'
  have h : (n+1)*(u*(a-b)*(a+b)-b*t-n*H)=0 := by
    linear_combination hcub-n*hB-n^2*hH
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by omega))).symm

/-- The original cubic carry becomes a linear identity in the second height. -/
private theorem reduced_height {n a b c B H t : ℤ} (hn : 0<n) (ha : 0<a)
    (hc : c*(a*n^2+b)=n*b^3-a^3)
    (hB : n*B=a^2-a*b+b^2-H) (hH : H=B-c)
    (hrem : B=(a-b)^2-a*t) : n*H=(a-b)*(a+b)-b*t := by
  simpa only [one_mul] using scaled_reduced_height (u := 1) hn ha hc
    (by simpa only [one_mul] using hB) (by simpa only [one_mul] using hH)
    (by simpa only [one_mul] using hrem)

private def coeffA (d t H : ℤ) : ℤ := H+2*t*d-t^2

private def coeffB (d t H : ℤ) : ℤ := -d*(2*t*d^2+2*(H-t^2)*d+t*(t^2-H))

private def coeffC (d t H : ℤ) : ℤ := H*(d^4-t*d^3+t^2*d^2-H*t^2)

private def squareDiscriminant (d t H : ℤ) : ℤ :=
  4*d^6-8*t*d^5+8*t^2*d^4-4*t*(t^2+H)*d^3
    +(t^2+3*H)*(t^2-H)*d^2+8*t*H^2*d-4*H^2*(t^2-H)

private def center (d t H : ℤ) : ℤ := 2*d^3-2*t*d^2+t^2*d-t*H

private theorem carry_quadratic {n a d t B H : ℤ}
    (hB : n*B=a^2-a*d+d^2-H)
    (hH : n*H=d*(2*a-d)-(a-d)*t) (hrem : B=d^2-a*t) :
    coeffA d t H*B^2+coeffB d t H*B+coeffC d t H=0 := by
  have h1 : n*H*t=(2*d-t)*(d^2-B)-t*d*(d-t) := by
    linear_combination t*hH+(2*d-t)*hrem
  have h2 : n*B*t^2=(d^2-B)^2-t*d*(d^2-B)+t^2*d^2-H*t^2 := by
    linear_combination t^2*hB+(a*t+d^2-B-t*d)*hrem
  unfold coeffA coeffB coeffC
  linear_combination t*B*h1-H*h2

private theorem discriminant_identity (d t H : ℤ) :
    (coeffB d t H)^2-4*coeffA d t H*coeffC d t H=t^2*squareDiscriminant d t H := by
  unfold coeffA coeffB coeffC squareDiscriminant
  ring

private theorem square_of_quadratic {d t H B : ℤ} (ht : t≠0)
    (hquad : coeffA d t H*B^2+coeffB d t H*B+coeffC d t H=0) :
    ∃ z : ℤ, z^2=squareDiscriminant d t H := by
  have hsq : (2*coeffA d t H*B+coeffB d t H)^2=t^2*squareDiscriminant d t H := by
    linear_combination 4*coeffA d t H*hquad+discriminant_identity d t H
  obtain ⟨z,hz⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp
    (show t^2 ∣ (2*coeffA d t H*B+coeffB d t H)^2 from ⟨_, hsq⟩)
  refine ⟨z,mul_left_cancel₀ (pow_ne_zero 2 ht) ?_⟩
  calc
    _ = (t*z)^2 := by ring
    _ = _ := by rwa [←hz]

/-- Any integral root of the remainder equations gives the reduced square. -/
private theorem square_of_remainders {n a d t B H : ℤ} (ht : t≠0)
    (hB : n*B=a^2-a*d+d^2-H)
    (hH : n*H=d*(2*a-d)-(a-d)*t) (hrem : B=d^2-a*t) :
    ∃ z : ℤ, z^2=squareDiscriminant d t H :=
  square_of_quadratic ht (carry_quadratic hB hH hrem)

private theorem center_identity (d t H : ℤ) :
    (center d t H)^2-squareDiscriminant d t H=
      H*((2*t^2+3*H)*d^2-2*t*(t^2+4*H)*d+H*(5*t^2-4*H)) := by
  unfold center squareDiscriminant
  ring

private theorem nonsquare_of_large_multiples {d t H z step : ℤ} (ht : 1≤t) (hH : 1≤H)
    (hstep : 0<step) (hstepd : 4*step≤d) (htd : 4*t≤d) (hHd : 4*H≤d)
    (hsd : 4*(t*H)≤d) (hsize : 4*(t*H)^2≤ step*d)
    (hz : z^2=squareDiscriminant d t H) (hzdvd : step∣z) (hPdvd : step∣center d t H) : False := by
  let s := t*H
  let P := center d t H
  change 4*s^2≤ step*d at hsize
  change 4*s ≤ d at hsd
  change step∣P at hPdvd
  have hHS : H ≤ s := by
    dsimp [s]
    nlinarith only [mul_nonneg (by omega : 0≤t-1) (by omega : 0≤H)]
  have hd : 0<d := by omega
  have h4d : 4≤d := by omega
  have hid := center_identity d t H
  rw [←hz] at hid
  change P^2-z^2=H*((2*t^2+3*H)*d^2-2*t*(t^2+4*H)*d+H*(5*t^2-4*H)) at hid
  have hlow : 0 < P^2-z^2 := by
    have h1 := mul_le_mul_of_nonneg_right htd
      (show 0≤(t^2+4*H)*d by positivity)
    have h2 := pow_le_pow_left₀ (show 0≤4*H by positivity) hHd 2
    have h3 := mul_le_mul_of_nonneg_right hH (sq_nonneg d)
    have hq : 0 < (2*t^2+3*H)*d^2-2*t*(t^2+4*H)*d+H*(5*t^2-4*H) := by
      nlinarith only [h1,h2,h3,pow_pos hd 2,show 0≤t^2*d^2 by positivity,
        show 0≤t^2*H by positivity]
    rw [hid]
    positivity
  have hhigh : 4*(P^2-z^2)≤5*step*d^3+5*step*d := by
    have h1 : H*t^2≤ s^2 := by
      dsimp [s]
      nlinarith only [mul_nonneg (by omega : 0≤H-1) (show 0≤H*t^2 by positivity)]
    have h2 := pow_le_pow_left₀ (show 0≤H by omega) hHS 2
    have h3 : 4*(H*(2*t^2+3*H))≤5*step*d := by nlinarith only [h1,h2,hsize]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg d)
    have h5 : 20*t^2*H^2≤5*step*d := by dsimp [s] at hsize; nlinarith only [hsize]
    nlinarith only [hid,h4,h5,show 0≤2*H*t*(t^2+4*H)*d by positivity,
      show 0≤H^3 by positivity]
  have hP : 6*d^3-d≤4*P := by
    have h := mul_le_mul_of_nonneg_right htd (sq_nonneg d)
    dsimp [s] at hsd
    dsimp [P,center]
    nlinarith only [h,hsd,show 0≤t^2*d by positivity]
  have hd3 : 4*d≤d^3 := by
    have h := mul_nonneg (show 0≤d-2 by omega) (show 0≤d+2 by omega)
    have h' := mul_le_mul_of_nonneg_right (show 4≤d^2 by nlinarith only [h]) hd.le
    nlinarith only [h']
  have hP0 : 0<P-step := by nlinarith only [hP,hd3,h4d,hstepd]
  have hgap : (P-step)^2<z^2 := by
    have h1 := mul_le_mul_of_nonneg_left hP (show 0≤2*step by positivity)
    have h2 := mul_le_mul_of_nonneg_left hd3 (show 0≤7*step by positivity)
    have h3 := mul_le_mul_of_nonneg_right hstepd hstep.le
    nlinarith only [hhigh,h1,h2,h3,mul_pos hstep hd]
  have hzmax : |z|<P := by
    by_contra! hh
    have h := pow_le_pow_left₀ (show 0≤P by omega) hh 2
    rw [sq_abs] at h
    nlinarith only [h,hlow]
  have hzmin : P-step < |z| := by
    by_contra! hh
    have h := pow_le_pow_left₀ (abs_nonneg z) hh 2
    rw [sq_abs] at h
    nlinarith only [h,hgap]
  have hdiv : step∣P-|z| := dvd_sub hPdvd ((dvd_abs _ _).mpr hzdvd)
  have hbig := Int.le_of_dvd (show 0 < P-|z| by omega) hdiv
  omega

/-- When the fractional remainder B is below u times the square of the first
carry gap, the reduced chart gives a uniform fifth-power height bound. -/
private theorem fractional_small_chart_bound {n a b c B H u : ℤ} (hn : 0<n) (hb : 0<b) (hba : b<a)
    (hu : 0<u) (hBpos : 0<B) (hBa : B<u*(a-b)^2) (hHpos : 0<H)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hB : n*B=u*(a^2-a*b+b^2)-H) (hH : H=B-u*c)
    (hmod : a∣B-u*b^2) : n^2<16*u^4*(a-b)^5 := by
  let d := a-b
  have hd : 0<d := by dsimp [d]; omega
  have ha := hb.trans hba
  have htdiv : a∣u*d^2-B := by
    have h : a∣u*d^2-u*b^2 := ⟨u*(a-2*b),by dsimp [d]; ring⟩
    simpa only [sub_add_sub_cancel] using dvd_add h (dvd_sub_comm.mp hmod)
  obtain ⟨t,ht⟩ := htdiv
  have hrem : B=u*d^2-a*t := by linarith only [ht]
  have htpos : 0<t := by
    apply pos_of_mul_pos_right (a := a) _ ha.le
    dsimp [d] at ht
    linarith only [ht,hBa]
  have hnH := scaled_reduced_height hn ha hc hB hH hrem
  have hB' : n*(u*B)=(u*a)^2-(u*a)*(u*d)+(u*d)^2-u*H := by
    dsimp [d]; linear_combination u*hB
  have hH' : n*(u*H)=(u*d)*(2*(u*a)-u*d)-(u*a-u*d)*t := by
    dsimp [d]; linear_combination u*hnH
  have hrem' : u*B=(u*d)^2-(u*a)*t := by linear_combination u*hrem
  obtain ⟨z,hz⟩ := square_of_quadratic htpos.ne' (carry_quadratic hB' hH' hrem')
  have hseparation : d<4*(t*H)^2 := by
    by_contra! hsize
    let s := t*H
    change 4*s^2≤d at hsize
    have hs : 1 ≤ s := by
      dsimp [s]
      have h := mul_le_mul_of_nonneg_right (show 1≤t by omega) hHpos.le
      nlinarith only [h,hHpos]
    have htS : t ≤ s := by
      dsimp [s]
      nlinarith only [mul_nonneg htpos.le (show 0≤H-1 by omega)]
    have hHS : H ≤ s := by
      dsimp [s]
      nlinarith only [mul_nonneg (show 0≤t-1 by omega) hHpos.le]
    have hsS : s ≤ s^2 := by nlinarith only [mul_nonneg (by omega : 0 ≤ s-1) (by omega : 0 ≤ s)]
    have hd4 : 4≤d := by omega
    have hsd : 4*s ≤ d := by omega
    have hUd : d≤u*d := by
      nlinarith only [mul_nonneg (show 0≤u-1 by omega) hd.le]
    have hsteps := mul_le_mul_of_nonneg_left hd4 hu.le
    have htstep : 4*t≤u*d := by omega
    have hHstep : 4*(u*H)≤u*d := by
      have h := mul_le_mul_of_nonneg_left (show 4*H≤d by omega) hu.le
      nlinarith only [h]
    have hsstep : 4*(t*(u*H))≤u*d := by
      have h := mul_le_mul_of_nonneg_left hsd hu.le
      dsimp [s] at h
      nlinarith only [h]
    have hsizestep : 4*(t*(u*H))^2≤u*(u*d) := by
      have h := mul_le_mul_of_nonneg_left hsize (sq_nonneg u)
      dsimp [s] at h
      nlinarith only [h]
    have hdisc : u^2∣squareDiscriminant (u*d) t (u*H) := by
      refine ⟨4*u^4*d^6-8*u^3*t*d^5+8*u^2*t^2*d^4-4*u*t*(t^2+u*H)*d^3
        +(t^2+3*u*H)*(t^2-u*H)*d^2+8*u*t*H^2*d-4*H^2*(t^2-u*H),?_⟩
      unfold squareDiscriminant
      ring
    have hzdvd : u∣z := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp
      (hz.symm ▸ hdisc)
    have hcenter : u∣center (u*d) t (u*H) := by
      refine ⟨2*u^2*d^3-2*u*t*d^2+t^2*d-t*H,?_⟩
      unfold center
      ring
    have hHu : 1≤u*H := by
      have h : 0<u*H := by positivity
      omega
    exact nonsquare_of_large_multiples (by omega) hHu hu
      (by linarith only [hsteps]) htstep hHstep hsstep hsizestep hz hzdvd hcenter
  have hmass : n*(t*H)<2*u^2*d^3 := by
    have h2 := mul_lt_mul_of_pos_left (show a*t<u*d^2 by linarith only [ht,hBpos])
      (show 0<2*u*d by positivity)
    have hH'' : n*H=u*d*(2*a-d)-b*t := by dsimp [d]; linear_combination hnH
    have hht := congrArg (fun x : ℤ => t*x) hH''
    nlinarith only [h2,hht,show 0≤b*t^2 by positivity,show 0≤u*d^2*t by positivity]
  have hmass2 := pow_lt_pow_left₀ hmass (show 0≤n*(t*H) by positivity) (by decide : 2≠0)
  have hsep2 := mul_lt_mul_of_pos_left hseparation (pow_pos hn 2)
  apply lt_of_mul_lt_mul_right (a := d) _ hd.le
  change n^2*d<(16*u^4*d^5)*d
  nlinarith only [hmass2,hsep2]

/-- In the integral chart with A at most the square of the first gap, the
carry and the reduced remainders give a fifth-power bound for n². -/
private theorem small_chart_bound {n a b c B H : ℤ} (hn : 0<n) (hb : 0<b) (hba : b<a)
    (hdsmall : a≤(a-b)^2) (hBpos : 0<B) (hBa : B<a) (hHpos : 0<H)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hB : n*B=a^2-a*b+b^2-H) (hH : H=B-c)
    (hmod : a∣B-b^2) : n^2<16*(a-b)^5 := by
  have h := fractional_small_chart_bound (u := 1) hn hb hba (by decide) hBpos
    (by simpa only [one_mul] using hBa.trans_le hdsmall) hHpos hc
    (by simpa only [one_mul] using hB) (by simpa only [one_mul] using hH)
    (by simpa only [one_mul] using hmod)
  simpa only [one_pow,mul_one] using h

private theorem remainder_height_pos {n a b c B H : ℤ}
    (hn : 0<n) (hb : 0<b) (hba : b<a) (hBpos : 0<B)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hB : n*B=a^2-a*b+b^2-H) (hH : H=B-c)
    (hmod : a∣B-b^2) : 0<H := by
  let d := a-b
  have ha := hb.trans hba
  have hd : 0<d := by dsimp [d]; omega
  have htdiv : a∣d^2-B := by
    have h : a∣d^2-b^2 := ⟨a-2*b,by dsimp [d]; ring⟩
    simpa only [sub_add_sub_cancel] using dvd_add h (dvd_sub_comm.mp hmod)
  obtain ⟨t,ht⟩ := htdiv
  have hrem : B=d^2-a*t := by linarith only [ht]
  have htd : t<d := by
    by_contra! hh
    have ha' : d<a := by dsimp [d]; omega
    have h1 := mul_le_mul_of_nonneg_left hh ha.le
    have h2 := mul_lt_mul_of_pos_right ha' hd
    nlinarith only [h1,h2,hrem,hBpos]
  have hnH := reduced_height hn ha hc hB hH hrem
  change n*H=d*(a+b)-b*t at hnH
  have h1 := mul_lt_mul_of_pos_left htd hb
  apply pos_of_mul_pos_right (a := n) _ hn.le
  nlinarith only [hnH,h1,mul_pos hd ha]

private theorem cubic_from_factor {n a b : ℤ} (hfactor : a*n^2+b ∣ n^7+1) :
    ∃ c : ℤ, c*(a*n^2+b)=n*b^3-a^3 := by
  obtain ⟨D,hD⟩ := hfactor
  refine ⟨n*(b^2-b*(a*n^2)+(a*n^2)^2)-a^3*D,?_⟩
  linear_combination a^3*hD

private theorem gap_two_excluded {n a b c k : ℤ} (hn : 0<n) (hb : 0<b)
    (hd : a-b=2) (han : a<n) (hab : IsCoprime a b)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hheight : n*a<b^3)
    (hk : k*(a*n^2+b)+a=b*n^5) (hint : n+1∣k+1) : False := by
  have hba : b<a := by omega
  by_cases ha : a≤4
  · rcases (show a=3 ∨ a=4 by omega) with ha3|ha4
    · have hb1 : b=1 := by omega
      subst a
      subst b
      norm_num at hheight
      omega
    · have hb2 : b=2 := by omega
      subst a
      subst b
      rw [Int.isCoprime_iff_gcd_eq_one] at hab
      norm_num at hab
  · obtain ⟨B,H,_,hB,hBa,hmod,hChart,hH⟩ :=
      integral_coordinates hn hb hba han hc hheight hk hint
    have hBS := square_remainder hB hBa (show (a-b)^2<a by rw [hd]; norm_num; omega) hmod
    rw [hBS] at hChart hH
    obtain ⟨hNH,⟨N,hN⟩,_⟩ :=
      point_of_square_remainder hn (hb.trans hba) hba hab hc hChart hH
    rw [hd] at hChart hNH hN
    have hN0 : 0<N := by omega
    have hSum : N*H=a+b := by
      have hTwice : 2*(N*H-(a+b))=0 := by linear_combination hNH-H*hN
      linarith only [hTwice]
    have hH0 : 0<H := by
      apply pos_of_mul_pos_right (a := n) _ hn.le
      nlinarith only [hNH,hb,hba]
    have hH4 : H<4 := by
      apply lt_of_mul_lt_mul_left (a := n) _ hn.le
      nlinarith only [hNH,han,hba]
    have hSquare : (N*H)^2=32*N-12+4*H := by
      rw [hSum]
      nlinarith only [hN,hChart,congrArg (fun x : ℤ => x^2) hd]
    rcases (show H=1 ∨ H=2 ∨ H=3 by omega) with h1|h2|h3
    · rw [h1] at hSquare
      have h : (N-16)^2=248 := by nlinarith only [hSquare]
      by_cases hLow : |N-16|≤15
      · have hBound := pow_le_pow_left₀ (abs_nonneg (N-16)) hLow 2
        rw [sq_abs,h] at hBound
        norm_num at hBound
      · have hBound := pow_le_pow_left₀ (show (0:ℤ)≤16 by decide)
          (show 16≤|N-16| by omega) 2
        rw [sq_abs,h] at hBound
        norm_num at hBound
    · rw [h2] at hSquare
      have h : (N-4)^2=15 := by nlinarith only [hSquare]
      by_cases hLow : |N-4|≤3
      · have hBound := pow_le_pow_left₀ (abs_nonneg (N-4)) hLow 2
        rw [sq_abs,h] at hBound
        norm_num at hBound
      · have hBound := pow_le_pow_left₀ (show (0:ℤ)≤4 by decide)
          (show 4≤|N-4| by omega) 2
        rw [sq_abs,h] at hBound
        norm_num at hBound
    · rw [h3] at hSquare
      have hCancel : N*(9*N-32)=0 := by nlinarith only [hSquare]
      have hImpossible := (mul_eq_zero.mp hCancel).resolve_left hN0.ne'
      omega

/-- Small leading carry, with an explicit fifth-power base bound. -/
def H1 : Prop :=
  ∀ n A L D k : ℕ, 1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) →
    n+1∣k+1 → n+1∣D →
    n^7+1=D*(A*n^2+L) → A*n^2+L∣A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 →
    L+3≤A → A≤(A-L)^2 → n^2<16*(A-L)^5 → ¬(n^7+1∣k^7+1)

/-- Large leading carry, with its integral point on the explicit cubic curve. -/
def H2 : Prop :=
  ∀ n A L D k : ℕ, 1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) →
    n+1∣k+1 → n+1∣D →
    n^7+1=D*(A*n^2+L) → A*n^2+L∣A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 →
    L+3≤A → (A-L)^2<A → A-L∣n →
    (∃ y : ℤ, y^2+(n:ℤ)*y=(n:ℤ)^3-(n:ℤ)^2+1) → ¬(n^7+1∣k^7+1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H1_R1.H1 := by
  intro small large n A L D k hn hL hGap hC hAn hSquare hHeight hCoupled hInt hDivD
    hProduct hPow hD2 hAD hLD hnk hk3
  have hnZ : (0:ℤ)<n := by exact_mod_cast (show 0<n by omega)
  have hLZ : (0:ℤ)<L := by exact_mod_cast hL
  have hLAZ : (L:ℤ)<A := by exact_mod_cast (show L<A by omega)
  have hAnZ : (A:ℤ)<n := by exact_mod_cast hAn
  have hCz : IsCoprime (A:ℤ) (L:ℤ) := hC.isCoprime
  have hHeightZ : (n:ℤ)*A<(L:ℤ)^3 := by exact_mod_cast hHeight
  have hIntZ : (n:ℤ)+1∣(k:ℤ)+1 := by exact_mod_cast hInt
  have hFactor : (A:ℤ)*(n:ℤ)^2+L∣(n:ℤ)^7+1 := by
    exact_mod_cast (show A*n^2+L∣n^7+1 from ⟨D,by simpa only [mul_comm D] using hProduct⟩)
  have hMoment : (k:ℤ)*((A:ℤ)*(n:ℤ)^2+L)+A=(L:ℤ)*(n:ℤ)^5 := by
    exact_mod_cast (calc
      k*(A*n^2+L)+A = A*(k*n^2+1)+k*L := by ring
      _ = L*(A*D+k) := by rw [←hLD]; ring
      _ = L*n^5 := by rw [hAD])
  obtain ⟨c,hc⟩ := cubic_from_factor hFactor
  have hGapThree : L+3≤A := by
    by_contra! hNot
    exact gap_two_excluded hnZ hLZ (by omega) hAnZ hCz hc hHeightZ hMoment hIntZ
  have hCastGap : ((A-L:ℕ):ℤ)=(A:ℤ)-(L:ℤ) := Nat.cast_sub (by omega)
  by_cases hSmall : A≤(A-L)^2
  · have hSmallZ : (A:ℤ)≤((A:ℤ)-(L:ℤ))^2 := by
      rw [←hCastGap]
      exact_mod_cast hSmall
    obtain ⟨B,H,_,hB,hBa,hMod,hChart,hRemainder⟩ :=
      integral_coordinates hnZ hLZ hLAZ hAnZ hc hHeightZ hMoment hIntZ
    have hPos := remainder_height_pos hnZ hLZ hLAZ hB hc hChart hRemainder hMod
    have hBound := small_chart_bound hnZ hLZ hLAZ hSmallZ hB hBa hPos hc hChart hRemainder hMod
    rw [←hCastGap] at hBound
    exact small n A L D k hn hL hGap hC hAn hSquare hHeight hCoupled hInt hDivD
      hProduct hPow hD2 hAD hLD hnk hk3 hGapThree hSmall (by exact_mod_cast hBound)
  · have hLarge : (A-L)^2<A := lt_of_not_ge hSmall
    have hLargeZ : ((A:ℤ)-(L:ℤ))^2<(A:ℤ) := by
      rw [←hCastGap]
      exact_mod_cast hLarge
    obtain ⟨hDivide,hPoint⟩ :=
      integral_large_chart hnZ hLZ hLAZ hAnZ hCz hLargeZ hc hHeightZ hMoment hIntZ
    rw [←hCastGap] at hDivide
    exact large n A L D k hn hL hGap hC hAn hSquare hHeight hCoupled hInt hDivD
      hProduct hPow hD2 hAD hLD hnk hk3 hGapThree hLarge (by exact_mod_cast hDivide) hPoint

end OMA.R_oeis_a066023_R4_H1_R1_H1_R1
