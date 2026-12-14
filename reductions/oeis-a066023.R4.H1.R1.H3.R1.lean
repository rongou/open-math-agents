import OMAReductions.R_oeis_a066023_R4_H1_R1
import Mathlib

/- Uses the second descent coordinates introduced by @geespe in PR #217272,
   and the exact fractional split in the merged parent. -/

namespace A066023.FractionalFixedPhase


private def cyclotomic (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def phase (n : ℤ) : ℤ := -n^5+2*n^3+n^2+n

private theorem phase_at_shift (n : ℤ) : phase n+1=(n+1)*(-n^4+n^3+n^2+1) := by
  unfold phase
  ring

private theorem modulus_coprime {n a b : ℤ} (hAB : IsCoprime a b) : IsCoprime (a*n^2+b) a := by
  rw [add_comm]
  exact (hAB.add_mul_left_right _).symm

private theorem modulus_partition {n a b D k g u v : ℤ} (hg : g≠0) (hu : u≠0)
    (hAB : IsCoprime a b) (hUV : IsCoprime u v)
    (hn : n+1=g*u) (hk : k+1=g*v) (hFactor : n^7+1=D*(a*n^2+b))
    (hAD : a*D+k=n^5) (hBD : b*D=k*n^2+1) :
    ∃ Q T : ℤ, D=g*Q ∧ a*n^2+b=u*T ∧ cyclotomic n=Q*T ∧ IsCoprime u Q := by
  let P := n^4-n^3+n^2-n+1
  have hA : a*D=g*(u*P-v) := by
    dsimp [P]
    linear_combination hAD-hk+(n^4-n^3+n^2-n+1)*hn
  have hB : b*D=g*(v*n^2-u*(n-1)) := by
    linear_combination hBD+n^2*hk-(n-1)*hn
  obtain ⟨x,y,hOne⟩ := hAB
  let Q := x*(u*P-v)+y*(v*n^2-u*(n-1))
  have hD : D=g*Q := by
    dsimp [Q]
    linear_combination x*hA+y*hB-D*hOne
  have hAQ : a*Q=u*P-v := by
    apply mul_left_cancel₀ hg
    linear_combination hA-a*hD
  have hUQ : IsCoprime u Q := by
    obtain ⟨r,s,h⟩ := hUV
    refine ⟨r+s*P,-s*a,?_⟩
    linear_combination h-s*hAQ
  have hUSF : Q*(a*n^2+b)=u*cyclotomic n := by
    apply mul_left_cancel₀ hg
    unfold cyclotomic
    linear_combination -hFactor-(a*n^2+b)*hD+(n^6-n^5+n^4-n^3+n^2-n+1)*hn
  have hUS : u∣a*n^2+b := hUQ.dvd_of_dvd_mul_left ⟨cyclotomic n,hUSF⟩
  obtain ⟨T,hS⟩ := hUS
  refine ⟨Q,T,hD,hS,?_ ,hUQ⟩
  apply mul_left_cancel₀ hu
  rw [hS] at hUSF
  linear_combination -hUSF

private theorem carry_identity {n a b c k : ℤ} (hS : 0<a*n^2+b)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hk : k*(a*n^2+b)+a=b*n^5) :
    a^2*k=a*b*n^3-b^2*n+c := by
  apply mul_right_cancel₀ hS.ne'
  linear_combination a^2*hk-hc

private theorem second_remainder {n a b c k g u v : ℤ}
    (hn : 0<n) (hb : 0<b) (hba : b<a) (han : a<n) (hHeight : n*a<b^3)
    (hg : 0<g) (hu : 0<u) (hUV : IsCoprime u v) (hUA : IsCoprime u a)
    (hnShift : n+1=g*u) (hkShift : k+1=g*v)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hk : k*(a*n^2+b)+a=b*n^5) :
    ∃ B H t : ℤ, 0<H ∧ H<B ∧ B<u*a ∧ IsCoprime u B ∧
      n*B=u*(a^2-a*b+b^2)-H ∧ H=B-u*c ∧ B=u*(a-b)^2-a*t ∧
      a*(k-n)=b*(n^3-2*n-1)-g*t := by
  have ha := hb.trans hba
  have hS : 0<a*n^2+b := by positivity
  have hc0 : 0<c := by
    apply (mul_pos_iff_of_pos_right hS).mp
    have h1 := mul_lt_mul_of_pos_left hHeight hn
    have h2 := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ han ha.le (by decide : 2≠0)) ha
    nlinarith only [hc,h1,h2]
  have hca : c<a := by
    apply lt_of_mul_lt_mul_right (a := a*n^2+b) _ hS.le
    have h1 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hba hb.le (by decide : 3≠0)) hn
    have h2 := mul_lt_mul_of_pos_left han (show 0<a^2*n by positivity)
    nlinarith only [hc,h1,h2,mul_pos ha hb,pow_pos ha 3]
  let B := a^2*v-a*b*u*(n^2-n+1)+u*b^2
  let H := B-u*c
  let t := u*(a-2*b)-a*v+b*u*(n^2-n+1)
  have hkc := carry_identity hS hc hk
  have hBraw : g*B=a^2-a*b+b^2+c := by
    dsimp [B]
    linear_combination hkc-a^2*hkShift+a*b*(n^2-n+1)*hnShift-b^2*hnShift
  have hChart : n*B=u*(a^2-a*b+b^2)-H := by
    dsimp [H]
    linear_combination B*hnShift+u*hBraw
  have ht : B=u*(a-b)^2-a*t := by
    dsimp [B,t]
    ring
  have hBbound : B<u*a := by
    apply lt_of_mul_lt_mul_left (a := g) _ hg.le
    have h1 := mul_lt_mul_of_pos_left han ha
    have h2 := mul_pos hb (sub_pos.mpr hba)
    rw [hBraw,show g*(u*a)=(n+1)*a by rw [hnShift]; ring]
    nlinarith only [hca,h1,h2]
  have hBpos : 0<B := by
    apply pos_of_mul_pos_right (a := g) _ hg.le
    rw [hBraw]
    nlinarith only [hc0,mul_pos ha (sub_pos.mpr hba),sq_nonneg b]
  have htcap : t<u*(a-b) := by
    apply lt_of_mul_lt_mul_left (a := a) _ ha.le
    have hdiff := mul_pos (show 0<u*(a-b) by positivity) hb
    nlinarith only [hdiff,ht,hBpos]
  have hNHeight : n*H=u*(a-b)*(a+b)-b*t := by
    have hShift : u*n*(a-b)^2=u*a*b+u*c+a*t*(n+1) := by
      dsimp [H] at hChart
      linear_combination hChart-(n+1)*ht
    have hCub : u*(n^2*c+n*b*(a-2*b)+(a-b)*(a+b))-b*t*(n+1)=0 := by
      apply mul_left_cancel₀ ha.ne'
      linear_combination u*hc+b*hShift
    apply mul_left_cancel₀ (show n+1≠0 by omega)
    dsimp [H] at hChart ⊢
    linear_combination -hCub+n*hChart
  have hHpos : 0<H := by
    apply pos_of_mul_pos_right (a := n) _ hn.le
    have htB := mul_lt_mul_of_pos_left htcap hb
    nlinarith only [htB,hNHeight,show 0<u*(a-b)*a by positivity]
  have hUB : IsCoprime u B := by
    rw [show B=a^2*v+u*(-a*b*(n^2-n+1)+b^2) by dsimp [B]; ring]
    exact ((hUA.pow_right (n:=2)).mul_right hUV).add_mul_left_right _
  have hJ : c=n*(a-b)^2-a*b-a*g*t := by
    dsimp [H] at hChart
    apply mul_left_cancel₀ hu.ne'
    linear_combination -hChart+(n+1)*ht-a*t*hnShift
  have hLinear : a*(k-n)=b*(n^3-2*n-1)-g*t := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination hkc+hJ
  exact ⟨B,H,t,hHpos,by dsimp [H]; nlinarith only [mul_pos hu hc0],hBbound,hUB,hChart,rfl,ht,hLinear⟩

private theorem fractional_phase {n a b g t k : ℤ}
    (hLinear : a*(k-n)=b*(n^3-2*n-1)-g*t) :
    a*n^2+b∣a*(k-phase n)+g*t := by
  refine ⟨n^3-2*n-1,?_⟩
  unfold phase
  linear_combination hLinear

private theorem fixed_phase_powers {n a b g t k p q u : ℤ}
    (hAB : IsCoprime a b) (hUN : u∣n+1) (hUS : u∣a*n^2+b)
    (hRoot : a*n^2+b∣k^7+1)
    (hLinear : a*(k-n)=b*(n^3-2*n-1)-g*t) (hRat : a*p=q*g*t) :
    (a*n^2+b∣(q*phase n-p)^7+q^7) ∧ u∣(p+q)^7-q^7 := by
  let S := a*n^2+b
  have hRaw := (fractional_phase hLinear).mul_left q
  rw [show q*(a*(k-phase n)+g*t)=a*(q*k-(q*phase n-p)) by
    linear_combination -hRat] at hRaw
  have hPhase := (modulus_coprime (n:=n) hAB).dvd_of_dvd_mul_left hRaw
  have hMod := Int.modEq_iff_dvd.mpr hPhase
  have hDiff := Int.modEq_iff_dvd.mp (hMod.pow 7)
  have hPow : S∣(q*k)^7+q^7 := by
    rw [show (q*k)^7+q^7=q^7*(k^7+1) by ring]
    exact hRoot.mul_left _
  have hExpr := dvd_sub hPow hDiff
  rw [show (q*k)^7+q^7-((q*k)^7-(q*phase n-p)^7)=(q*phase n-p)^7+q^7 by ring] at hExpr
  refine ⟨hExpr,?_⟩
  have hShift := (hUN.trans (show n+1∣phase n+1 from ⟨_,phase_at_shift n⟩)).mul_left q
  rw [show q*(phase n+1)=(q*phase n-p)-(-(p+q)) by ring] at hShift
  have hPowShift := Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr hShift).pow 7)
  have hPure := dvd_sub (hUS.trans hExpr) hPowShift
  rw [show (q*phase n-p)^7+q^7-((q*phase n-p)^7- (-(p+q))^7)= -((p+q)^7-q^7) by ring] at hPure
  exact dvd_neg.mp hPure

/-- A negative remainder has a strictly negative phase of magnitude below one. -/
private theorem negative_phase_window {n a b B H g u t k : ℤ}
    (hn : 0<n) (hb : 0<b) (hba : b<a) (hg : 0<g) (hu : 1<u)
    (hMain : n+1=g*u) (hHpos : 0<H) (htNeg : t<0) (hBbound : B<u*a)
    (hChart : n*B=u*(a^2-a*b+b^2)-H) (hB : B=u*(a-b)^2-a*t)
    (hAB : IsCoprime a b) (hUS : u∣a*n^2+b) (hRoot : a*n^2+b∣k^7+1)
    (hLinear : a*(k-n)=b*(n^3-2*n-1)-g*t) :
    -a<g*t ∧ g*t<0 := by
  let s := -t
  have hs : 0<s := neg_pos.mpr htNeg
  have ha := hb.trans hba
  have hu0 : 0<u := by omega
  have hBs : B=u*(a-b)^2+a*s := by dsimp [s]; linear_combination hB
  have hSquare : 0<u*(a-b)^2 := by positivity
  have hSu : s<u := by
    apply lt_of_mul_lt_mul_left (a := a) _ ha.le
    nlinarith only [hSquare,hBbound,hBs]
  have hMass : n*s<u*a := by
    apply lt_of_mul_lt_mul_left (a := a) _ ha.le
    have h1 := mul_lt_mul_of_pos_left (show a*s<B by linarith only [hBs,hSquare]) hn
    have h2 := mul_pos (show 0<u*b by positivity) (sub_pos.mpr hba)
    nlinarith only [h1,h2,hChart,hHpos]
  have hBound : g*s≤a := by
    by_contra! h
    have hScale := mul_le_mul_of_nonneg_left (show a+1≤g*s by omega) hu0.le
    have hEq : u*(g*s)=(n+1)*s := by linear_combination -s*hMain
    nlinarith only [hScale,hEq,hMass,hSu]
  have hStrict : g*s<a := by
    by_contra! hToo
    have he : g*s=a := le_antisymm hBound hToo
    have hr : a*(-1)=1*g*t := by
      dsimp [s] at he
      linear_combination he
    have h := (fixed_phase_powers hAB (show u∣n+1 from ⟨g,by simpa only [mul_comm] using hMain⟩)
      hUS hRoot hLinear hr).2
    norm_num at h
    have hnOne : u∣(1:ℤ) := by simpa using dvd_neg.mpr h
    have hLe := Int.le_of_dvd (by decide : (0:ℤ)<1) hnOne
    omega
  exact ⟨by dsimp [s] at hStrict; linarith only [hStrict],mul_neg_of_pos_of_neg hg htNeg⟩

private def unitRem (n : ℤ) : ℤ := 1609-6153*n+3647*n^2+994*n^3+4599*n^4-6076*n^5

private def unitQuot (n : ℤ) : ℤ := (-1609)*n^0 + (4551)*n^1 + (2499)*n^2 + (-4648)*n^3 + (-5621)*n^4 + (1547)*n^5 + (6202)*n^6 + (1596)*n^7 + (-4998)*n^8 + (-3122)*n^9 + (5054)*n^10 + (7532)*n^11 + (315)*n^12 + (-7616)*n^13 + (-6747)*n^14 + (827)*n^15 + (5544)*n^16 + (3500)*n^17 + (-924)*n^18 + (-2478)*n^19 + (-966)*n^20 + (554)*n^21 + (638)*n^22 + (84)*n^23 + (-168)*n^24 + (-70)*n^25 + (21)*n^26 + (14)*n^27 + (-1)*n^28 + (-1)*n^29
private def unitBezoutPhi (n : ℤ) : ℤ := (2487149452753)*n^0 + (-33239029448436)*n^1 + (258632002129802)*n^2 + (-392369208168273)*n^3 + (183533105144228)*n^4
private def unitBezoutRem (n : ℤ) : ℤ := (2272134709)*n^0 + (30892867474)*n^1 + (-69957018488)*n^2 + (87853986864)*n^3 + (-71919654779)*n^4 + (30206238503)*n^5

set_option maxHeartbeats 1000000 in
private theorem unit_division (n : ℤ) :
    (phase n-1)^7+1=cyclotomic n*unitQuot n+unitRem n := by
  unfold phase cyclotomic unitQuot unitRem
  ring

private theorem unit_bezout (n : ℤ) :
    cyclotomic n*unitBezoutPhi n+unitRem n*unitBezoutRem n=6143014199534 := by
  unfold cyclotomic unitRem unitBezoutPhi unitBezoutRem
  ring

private def base (g : ℕ) : ℕ := 127*g-1

private def combined (g : ℕ) : ℕ :=
  (6143014199534:ℕ).gcd ((cyclotomic (base g)).natAbs.gcd (unitRem (base g)).natAbs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem unit_table :
    ((List.range 3644).all fun g => decide (g=0 ∨ 127*combined g≤g*(base g)^2)) = true := by
  decide +kernel

/-- The fractional phase displacement g*t/a=1 is impossible at every base. -/
private theorem unit_phase_excluded {n a b g u T : ℕ} {t k : ℤ}
    (hg : 0<g) (hb : 0<b) (ha : 0<a) (hu : 1<u)
    (hNU : n+1=g*u) (hS : a*n^2+b=u*T) (hAB : a.Coprime b)
    (hPhi : (T:ℤ)∣cyclotomic (n:ℤ)) (hRoot : (a:ℤ)*(n:ℤ)^2+b∣k^7+1)
    (hLinear : (a:ℤ)*(k-n)=(b:ℤ)*((n:ℤ)^3-2*n-1)-g*t)
    (hUnit : (a:ℤ)=(g:ℤ)*t) : False := by
  have hNUz : (n:ℤ)+1=(g:ℤ)*u := by exact_mod_cast hNU
  have hSz : (a:ℤ)*(n:ℤ)^2+b=(u:ℤ)*T := by exact_mod_cast hS
  have hUdivN : (u:ℤ)∣(n:ℤ)+1 := ⟨g,by simpa only [mul_comm] using hNUz⟩
  have hUdivS : (u:ℤ)∣(a:ℤ)*(n:ℤ)^2+b := ⟨T,hSz⟩
  obtain ⟨hE,hShift⟩ := fixed_phase_powers hAB.isCoprime hUdivN hUdivS hRoot hLinear
    (p:=1) (q:=1) (by simpa using hUnit)
  have hU127 : u∣127 := by
    norm_num at hShift
    exact_mod_cast hShift
  have hU : u=127 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 127)).mp hU127).resolve_left (by omega)
  subst u
  have hTdiv : (T:ℤ)∣(a:ℤ)*(n:ℤ)^2+b := ⟨((127:ℕ):ℤ),by simpa only [mul_comm] using hSz⟩
  have hValue : (T:ℤ)∣(phase (n:ℤ)-1)^7+1 := hTdiv.trans (by simpa using hE)
  have hRem : (T:ℤ)∣unitRem (n:ℤ) := by
    have h := dvd_sub hValue (hPhi.mul_right (unitQuot (n:ℤ)))
    rw [unit_division,add_sub_cancel_left] at h
    exact h
  have hConstZ : (T:ℤ)∣6143014199534 := by
    have h := dvd_add (hPhi.mul_right (unitBezoutPhi (n:ℤ))) (hRem.mul_right (unitBezoutRem (n:ℤ)))
    rwa [unit_bezout] at h
  have hConst : T∣6143014199534 := by exact_mod_cast hConstZ
  have hgt : 0<(g:ℤ)*t := by rw [←hUnit]; exact_mod_cast ha
  have ht : 0<t := pos_of_mul_pos_right hgt (by exact_mod_cast hg.le)
  have hAG : g≤a := by
    have h := mul_le_mul_of_nonneg_left (show 1≤t by omega) (show (0:ℤ)≤g by exact_mod_cast hg.le)
    rw [mul_one,←hUnit] at h
    exact_mod_cast h
  have hLower : g*n^2<127*T := by
    rw [←hS]
    have h := Nat.mul_le_mul_right (n^2) hAG
    omega
  have hT := Nat.le_of_dvd (by decide : 0<6143014199534) hConst
  have hGcap : g<3644 := by
    by_contra! hGlarge
    have hNlarge : 127*3644-1≤n := by omega
    have hProd := Nat.mul_le_mul hGlarge (Nat.pow_le_pow_left hNlarge 2)
    norm_num at hProd
    omega
  have hBase : n=base g := by unfold base; omega
  have hCombined : T∣combined g := by
    unfold combined
    rw [←hBase]
    exact Nat.dvd_gcd hConst (Nat.dvd_gcd (Int.natCast_dvd.mp hPhi) (Int.natCast_dvd.mp hRem))
  have hTable := (of_decide_eq_true ((List.all_eq_true.mp unit_table) g
    (List.mem_range.mpr hGcap))).resolve_left hg.ne'
  rw [←hBase] at hTable
  have hPos : 0<combined g := Nat.gcd_pos_of_pos_left _ (by decide)
  have hTComb := Nat.le_of_dvd hPos hCombined
  omega

private theorem cubic_from_modulus {n a b : ℤ} (hfactor : a*n^2+b∣n^7+1) :
    ∃ c : ℤ, c*(a*n^2+b)=n*b^3-a^3 := by
  obtain ⟨D,hD⟩ := hfactor
  refine ⟨n*(b^2-b*(a*n^2)+(a*n^2)^2)-a^3*D,?_⟩
  linear_combination a^3*hD

/-- Full original-root hypotheses in the nonadjacent fractional chart
supply the signed fixed phase and a saturated shifted quotient. -/
private theorem canonical_fractional_phase {n A L D k : ℕ} (hn : 1<n)
    (hL : 0<L) (hGap : L+2≤A) (hAB : A.Coprime L) (hAn : A<n)
    (hHeight : n*A<L^3) (hFraction : ¬(n+1∣k+1))
    (hProduct : n^7+1=D*(A*n^2+L)) (hAD : A*D+k=n^5)
    (hLD : L*D=k*n^2+1) (hRoot : n^7+1∣k^7+1) :
    let g := ((Nat.gcd (n+1) (k+1):ℕ):ℤ)
    let u := (((n+1)/(Nat.gcd (n+1) (k+1)):ℕ):ℤ)
    let S := (A:ℤ)*(n:ℤ)^2+L
    ∃ B H t T : ℤ, 1<u ∧ 0<H ∧ H<B ∧ B<u*(A:ℤ) ∧ IsCoprime u B ∧
      (n:ℤ)*B=u*((A:ℤ)^2-A*L+(L:ℤ)^2)-H ∧ B=u*((A:ℤ)-L)^2-A*t ∧
      IsCoprime u t ∧ t≠0 ∧ S=u*T ∧ T∣cyclotomic (n:ℤ) ∧
      (A:ℤ)*((k:ℤ)-n)=(L:ℤ)*((n:ℤ)^3-2*n-1)-g*t ∧ g*t≠(A:ℤ) ∧
      (t<0 → -(A:ℤ)<g*t ∧ g*t<0) := by
  intro g u S
  let G := Nat.gcd (n+1) (k+1)
  let U := (n+1)/G
  let V := (k+1)/G
  have hgNat : 0<G := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos n)
  have hNU : n+1=G*U := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hKV : k+1=G*V := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hUpos : 1<U := by
    have hPos : 0<U := by
      apply Nat.pos_of_ne_zero
      intro hZero
      rw [hZero,mul_zero] at hNU
      exact Nat.succ_ne_zero n hNU
    by_contra! h
    have hOne : U=1 := by omega
    rw [hOne,mul_one] at hNU
    exact hFraction ⟨V,hNU ▸ hKV⟩
  have hnZ : (0:ℤ)<n := by exact_mod_cast (show 0<n by omega)
  have hLZ : (0:ℤ)<L := by exact_mod_cast hL
  have hLAZ : (L:ℤ)<A := by exact_mod_cast (show L<A by omega)
  have hAnZ : (A:ℤ)<n := by exact_mod_cast hAn
  have hCz : IsCoprime (A:ℤ) (L:ℤ) := hAB.isCoprime
  have hHeightZ : (n:ℤ)*A<(L:ℤ)^3 := by exact_mod_cast hHeight
  have hg : 0<g := by
    change (0:ℤ)<(G:ℤ)
    exact_mod_cast hgNat
  have hu : 1<u := by
    change (1:ℤ)<(U:ℤ)
    exact_mod_cast hUpos
  have hUV : IsCoprime u (V:ℤ) :=
    (show U.Coprime V from Nat.coprime_div_gcd_div_gcd hgNat).isCoprime
  have hNUz : (n:ℤ)+1=g*u := by
    change (n:ℤ)+1=(G:ℤ)*(U:ℤ)
    exact_mod_cast hNU
  have hKVz : (k:ℤ)+1=g*(V:ℤ) := by
    change (k:ℤ)+1=(G:ℤ)*(V:ℤ)
    exact_mod_cast hKV
  have hProductZ : (n:ℤ)^7+1=(D:ℤ)*S := by
    dsimp only [S]
    exact_mod_cast hProduct
  have hADZ : (A:ℤ)*D+k=(n:ℤ)^5 := by exact_mod_cast hAD
  have hLDZ : (L:ℤ)*D=k*(n:ℤ)^2+1 := by exact_mod_cast hLD
  obtain ⟨Q,T,_,hS,hPhi,_⟩ :=
    modulus_partition hg.ne' (show u≠0 by omega) hCz hUV hNUz hKVz hProductZ hADZ hLDZ
  have hUS : u∣S := ⟨T,hS⟩
  have hSA : IsCoprime S (A:ℤ) := by
    dsimp only [S]
    rw [add_comm]
    exact (hCz.add_mul_left_right _).symm
  have hUA := hSA.of_isCoprime_of_dvd_left hUS
  have hTphi : T∣cyclotomic (n:ℤ) := ⟨Q,by rw [hPhi,mul_comm]⟩
  have hNS : S∣(n:ℤ)^7+1 := ⟨D,by simpa only [mul_comm (D:ℤ)] using hProductZ⟩
  have hSK : S∣(k:ℤ)^7+1 := hNS.trans (by exact_mod_cast hRoot)
  have hMoment : (k:ℤ)*S+A=(L:ℤ)*(n:ℤ)^5 := by
    dsimp only [S]
    exact_mod_cast (calc
      k*(A*n^2+L)+A = A*(k*n^2+1)+k*L := by ring
      _ = L*(A*D+k) := by rw [←hLD]; ring
      _ = L*n^5 := by rw [hAD])
  obtain ⟨c,hc⟩ := cubic_from_modulus hNS
  obtain ⟨B,H,t,hH,hHB,hB,hUB,hChart,_,hBForm,hLinear⟩ :=
    second_remainder hnZ hLZ hLAZ hAnZ hHeightZ hg (show 0<u by omega) hUV hUA hNUz hKVz hc hMoment
  have hUT : IsCoprime u t := by
    obtain ⟨x,y,hxy⟩ := hUB
    exact ⟨x+y*((A:ℤ)-L)^2,-y*(A:ℤ),by linear_combination hxy-y*hBForm⟩
  have ht : t≠0 := by
    intro hZero
    have hd : u∣(1:ℤ) := by
      obtain ⟨r,s,he⟩ := hUT
      refine ⟨r,?_⟩
      rw [hZero] at he
      linear_combination -he
    have hLe := Int.le_of_dvd (by decide : (0:ℤ)<1) hd
    omega
  have hNotUnit : g*t≠(A:ℤ) := by
    intro hUnit
    let Tnat := T.toNat
    have hTpos : 0<T := by
      have hSpos : 0<S := by dsimp only [S]; positivity
      exact pos_of_mul_pos_right (hS ▸ hSpos) (show 0≤u by omega)
    have hTN : (Tnat:ℤ)=T := Int.toNat_of_nonneg hTpos.le
    have hSN : A*n^2+L=U*Tnat := by
      have hSz : (A:ℤ)*(n:ℤ)^2+L=(U:ℤ)*(Tnat:ℤ) := by
        rw [hTN]
        exact hS
      exact_mod_cast hSz
    have hTP : (Tnat:ℤ)∣cyclotomic (n:ℤ) := by rw [hTN]; exact hTphi
    exact unit_phase_excluded hgNat hL (show 0<A by omega) hUpos hNU hSN hAB hTP hSK hLinear hUnit.symm
  refine ⟨B,H,t,T,hu,hH,hHB,hB,hUB,hChart,hBForm,hUT,ht,hS,hTphi,hLinear,hNotUnit,?_⟩
  intro htNegative
  exact negative_phase_window hnZ hLZ hLAZ hg hu hNUz hH htNegative hB hChart hBForm hCz hUS hSK hLinear

end A066023.FractionalFixedPhase


namespace OMA.R_oeis_a066023_R4_H1_R1_H3_R1

open A066023.FractionalFixedPhase

/-- Negative phase, with its strict interval and the saturated remainder. -/
def H1 : Prop :=
  ∀ (n A L D k : ℕ) (B H t T : ℤ),
    1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) → (¬ (n+1∣k+1)) →
    n^7+1=D*(A*n^2+L) → A*n^2+L∣A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 →
    let g : ℤ := (n+1).gcd (k+1)
    let u : ℤ := (n+1)/((n+1).gcd (k+1))
    1<u → 0<H → H<B → B<u*(A:ℤ) → IsCoprime u B →
    (n:ℤ)*B=u*((A:ℤ)^2-A*L+(L:ℤ)^2)-H → B=u*((A:ℤ)-L)^2-A*t →
    IsCoprime u t → (A:ℤ)*(n:ℤ)^2+L=u*T →
    T∣((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1) →
    (A:ℤ)*((k:ℤ)-n)=(L:ℤ)*((n:ℤ)^3-2*n-1)-g*t →
    t<0 → -(A:ℤ)<g*t → g*t<0 → ¬(n^7+1∣k^7+1)

/-- Positive phase, with the unit phase excluded. -/
def H2 : Prop :=
  ∀ (n A L D k : ℕ) (B H t T : ℤ),
    1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) → (¬ (n+1∣k+1)) →
    n^7+1=D*(A*n^2+L) → A*n^2+L∣A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 →
    let g : ℤ := (n+1).gcd (k+1)
    let u : ℤ := (n+1)/((n+1).gcd (k+1))
    1<u → 0<H → H<B → B<u*(A:ℤ) → IsCoprime u B →
    (n:ℤ)*B=u*((A:ℤ)^2-A*L+(L:ℤ)^2)-H → B=u*((A:ℤ)-L)^2-A*t →
    IsCoprime u t → (A:ℤ)*(n:ℤ)^2+L=u*T →
    T∣((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1) →
    (A:ℤ)*((k:ℤ)-n)=(L:ℤ)*((n:ℤ)^3-2*n-1)-g*t →
    0<t → g*t≠(A:ℤ) → ¬(n^7+1∣k^7+1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H1_R1.H3 := by
  intro negative positive n A L D k hn hL hGap hCop hAn hSquare hHeight hCoupled hFraction
    hProduct hFermat hD2 hAD hLD hnk hk3 hRoot
  obtain ⟨B,H,t,T,hu,hH,hHB,hB,hUB,hChart,hBForm,hUT,ht,hS,hTphi,hLinear,hNotUnit,hNegative⟩ :=
    canonical_fractional_phase hn hL hGap hCop hAn hHeight hFraction hProduct hAD hLD hRoot
  unfold cyclotomic at hTphi
  rcases lt_or_gt_of_ne ht with htNeg|htPos
  · obtain ⟨hLow,hHigh⟩ := hNegative htNeg
    exact negative n A L D k B H t T hn hL hGap hCop hAn hSquare hHeight hCoupled hFraction
      hProduct hFermat hD2 hAD hLD hnk hk3
      hu hH hHB hB hUB hChart hBForm hUT hS hTphi hLinear htNeg hLow hHigh hRoot
  · exact positive n A L D k B H t T hn hL hGap hCop hAn hSquare hHeight hCoupled hFraction
      hProduct hFermat hD2 hAD hLD hnk hk3
      hu hH hHB hB hUB hChart hBForm hUT hS hTphi hLinear htPos hNotUnit hRoot

end OMA.R_oeis_a066023_R4_H1_R1_H3_R1
