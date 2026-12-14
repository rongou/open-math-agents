import OMAReductions.R_oeis_a066023_R4_H1_R1_H3_R1
import Mathlib

/- The signed phase uses @geespe's second descent coordinates from PR #217272. -/

namespace A066023.FractionalFixedPhase

private def cyclotomic (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def phase (n : ℤ) : ℤ := -n^5+2*n^3+n^2+n

private theorem phase_at_shift (n : ℤ) : phase n+1=(n+1)*(-n^4+n^3+n^2+1) := by
  unfold phase
  ring

private theorem modulus_coprime {n a b : ℤ} (hAB : IsCoprime a b) : IsCoprime (a*n^2+b) a := by
  rw [add_comm]
  exact (hAB.add_mul_left_right _).symm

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

end A066023.FractionalFixedPhase

namespace A066023.CyclotomicHalfMass

private def phi (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private theorem split_seventh (x : ℤ) : x^7+1=(x+1)*phi x := by unfold phi; ring

private theorem phi_mod_shift (x : ℤ) :
    phi x=7+(x+1)*(x^5-2*x^4+3*x^3-4*x^2+5*x-6) := by unfold phi; ring

private theorem seven_shift_of_factor {m : ℤ} (h : (7:ℤ) ∣ phi m) : (7:ℤ) ∣ m+1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (phi m) 7).2 h
  dsimp [phi] at hz
  push_cast at hz
  have hRoot : ∀ x : ZMod 7, x^6-x^5+x^4-x^3+x^2-x+1=0 → x+1=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m+1) 7).1
  push_cast
  exact hRoot (m:ZMod 7) hz

private theorem ramified_factor {m : ℤ} (h : (7:ℤ) ∣ m+1) :
    ∃ q : ℤ, IsCoprime (7:ℤ) q ∧ phi m=7*q := by
  obtain ⟨s,hs⟩ := h
  have hm : m=7*s-1 := by omega
  let c := 2401*s^6-2401*s^5+1029*s^4-245*s^3+35*s^2-3*s
  refine ⟨1+7*c, ⟨-c,1,by ring⟩,?_⟩
  rw [hm]
  dsimp [phi,c]
  ring

private theorem denominator_data {n m g u v : ℤ} (hg : g≠0)
    (hn : n+1=g*u) (hm : m+1=g*v) (hcop : IsCoprime u v)
    (hroot : n^7+1 ∣ m^7+1) :
    ¬(7:ℤ) ∣ u ∧ IsCoprime u (g*phi n) ∧ u ∣ phi m ∧ phi n ∣ v*phi m := by
  rw [split_seventh n,split_seventh m,hn,hm,mul_assoc,mul_assoc,
    mul_dvd_mul_iff_left hg] at hroot
  have huF : u∣phi m := hcop.dvd_of_dvd_mul_left ((dvd_mul_right u (phi n)).trans hroot)
  have h7 : ¬(7:ℤ) ∣ u := by
    intro hU
    have hN : (7:ℤ)∣n+1 := hn.symm ▸ dvd_mul_of_dvd_right hU g
    have hM : (7:ℤ)∣m+1 := seven_shift_of_factor (hU.trans huF)
    obtain ⟨a,_,haF⟩ := ramified_factor hN
    obtain ⟨b,hb,hbF⟩ := ramified_factor hM
    have hd' : (7:ℤ)*(u*a)∣7*(v*b) := by
      simpa [haF,hbF,mul_assoc,mul_left_comm,mul_comm] using hroot
    have hdb := (mul_dvd_mul_iff_left (by norm_num : (7:ℤ)≠0)).mp hd'
    have hub : u∣b := hcop.dvd_of_dvd_mul_left ((dvd_mul_right u a).trans hdb)
    obtain ⟨s,t,hEq⟩ := hb
    have hOne : (7:ℤ)∣1 := by
      rw [←hEq]
      exact dvd_add (dvd_mul_left (7:ℤ) s) (dvd_mul_of_dvd_right (hU.trans hub) t)
    norm_num at hOne
  have hp : Prime (7:ℤ) := by norm_num
  have hU : IsCoprime u (7:ℤ) := (hp.coprime_iff_not_dvd.mpr h7).symm
  have hUF : IsCoprime u (phi n) := by
    obtain ⟨c,d,hOne⟩ := hU
    let e := n^5-2*n^4+3*n^3-4*n^2+5*n-6
    have hF : phi n=7+(g*u)*e := by rw [←hn]; exact phi_mod_shift n
    exact ⟨c-d*g*e,d,by linear_combination hOne+d*hF⟩
  have hUG : IsCoprime u g := by
    obtain ⟨w,hw⟩ := huF
    obtain ⟨c,d,hOne⟩ := hU
    let e := m^5-2*m^4+3*m^3-4*m^2+5*m-6
    have hF : phi m=7+(g*v)*e := by rw [←hm]; exact phi_mod_shift m
    have hUGV : IsCoprime u (g*v) := by
      refine ⟨c+d*w,-d*e,?_⟩
      linear_combination hOne+d*hF-d*hw
    exact hUGV.of_mul_right_left
  exact ⟨h7,hUG.mul_right hUF,huF,(dvd_mul_left (phi n) u).trans hroot⟩

/-- The normalized shifted denominator is coprime to the full shifted value and to 14. -/
private theorem canonical_shift_factors {n M : ℕ} (hRoot : n^7+1 ∣ M^7+1) :
    let g := Nat.gcd (n+1) (M+1)
    let u := (n+1)/g
    (n:ℤ)+1=(g:ℤ)*(u:ℤ) ∧ ((g:ℤ)∣(M:ℤ)+1) ∧
      u.Coprime (((M:ℤ)+1).natAbs) ∧ u.Coprime 14 := by
  intro g u
  let a := (M+1)/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos n)
  have hnN : n+1=g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hmN : M+1=g*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hUV : u.Coprime a := Nat.coprime_div_gcd_div_gcd hg
  have hUZ : IsCoprime (u:ℤ) (a:ℤ) := Nat.isCoprime_iff_coprime.mpr hUV
  have hnZ : (n:ℤ)+1=(g:ℤ)*(u:ℤ) := by exact_mod_cast hnN
  have hmZ : (M:ℤ)+1=(g:ℤ)*(a:ℤ) := by exact_mod_cast hmN
  have hgZ : (0:ℤ) < g := by exact_mod_cast hg
  have hRootZ : (n:ℤ)^7+1 ∣ (M:ℤ)^7+1 := by exact_mod_cast hRoot
  obtain ⟨h7,_,huF,_⟩ := denominator_data hgZ.ne' hnZ hmZ hUZ hRootZ
  have hu7 : IsCoprime (u:ℤ) (7:ℤ) :=
    ((by norm_num : Prime (7:ℤ)).coprime_iff_not_dvd.mpr h7).symm
  have huMZ : IsCoprime (u:ℤ) ((M:ℤ)+1) := by
    obtain ⟨r,t,he⟩ := hu7
    obtain ⟨w,hw⟩ := huF
    refine ⟨r+t*w,-t*((M:ℤ)^5-2*(M:ℤ)^4+3*(M:ℤ)^3-4*(M:ℤ)^2+5*(M:ℤ)-6),?_⟩
    linear_combination he+t*phi_mod_shift (M:ℤ)-t*hw
  have hn2 : ¬ (2:ℤ)∣(u:ℤ) := by
    intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (phi (M:ℤ)) 2).2 (hd.trans huF)
    dsimp [phi] at hz
    push_cast at hz
    exact (show ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1 ≠ 0 by decide) (M:ZMod 2) hz
  have hu2 : IsCoprime (u:ℤ) (2:ℤ) :=
    ((by norm_num : Prime (2:ℤ)).coprime_iff_not_dvd.mpr hn2).symm
  have hu14 : u.Coprime 14 := by
    have hz := (hu2.mul_right hu7).natCoprime
    simpa using hz
  exact ⟨hnZ,⟨a,hmZ⟩,huMZ.natCoprime,hu14⟩

end A066023.CyclotomicHalfMass

namespace A066023.NegativePhaseFrontier

private theorem cubic_from_factor {n a b : ℤ} (hFactor : a*n^2+b∣n^7+1) :
    ∃ c : ℤ, c*(a*n^2+b)=n*b^3-a^3 := by
  obtain ⟨D,hD⟩ := hFactor
  refine ⟨n*(b^2-b*(a*n^2)+(a*n^2)^2)-a^3*D,?_⟩
  linear_combination a^3*hD

/-- The signed phase determines the Euclidean quotient of the top deficit
times the square of the first carry gap. -/
private theorem phase_deficit_coordinates {n a b k g t : ℤ}
    (hb : 0<b) (hba : b<a) (han : a<n) (hHeight : n*a<b^3)
    (hFactor : a*n^2+b∣n^7+1) (hMoment : k*(a*n^2+b)+a=b*n^5)
    (hPhase : a*(k-n)=b*(n^3-2*n-1)-g*t) :
    let d := a-b
    let e := a+g*t-d^2-d
    0≤e ∧ ∃ c : ℤ, 0<c ∧ c<a ∧ (n-a)*d^2=a*e+c := by
  intro d e
  have ha := hb.trans hba
  have hn := ha.trans han
  have hS : 0<a*n^2+b := by positivity
  obtain ⟨c,hc⟩ := cubic_from_factor hFactor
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
  have hRaw : a^2*k=a*b*n^3-b^2*n+c := by
    apply mul_right_cancel₀ hS.ne'
    linear_combination a^2*hMoment-hc
  have hEuclid : (n-a)*d^2=a*e+c := by
    dsimp [d,e]
    linear_combination hRaw-a*hPhase
  have hPos : 0<(n-a)*d^2 := by positivity
  refine ⟨?_,c,hc0,hca,hEuclid⟩
  by_contra! hNeg
  have hLower := mul_le_mul_of_nonneg_left (show e≤-1 by omega) ha.le
  nlinarith only [hEuclid,hLower,hPos,hca]

/-- A negative phase stays at least d(d+1)/a away from the endpoint -1. -/
private theorem negative_endpoint {n a b k g t : ℤ}
    (hb : 0<b) (hba : b<a) (han : a<n) (hHeight : n*a<b^3)
    (hFactor : a*n^2+b∣n^7+1) (hMoment : k*(a*n^2+b)+a=b*n^5)
    (hPhase : a*(k-n)=b*(n^3-2*n-1)-g*t) (hg : 0<g) (ht : t<0) :
    (a-b)^2+(a-b)≤a+g*t ∧ (a-b)^2+(a-b)<a := by
  have h := (phase_deficit_coordinates hb hba han hHeight hFactor hMoment hPhase).1
  change 0≤a+g*t-(a-b)^2-(a-b) at h
  have hNeg := mul_neg_of_pos_of_neg hg ht
  constructor <;> linarith only [h,hNeg]

/-- In reduced rational coordinates, the normalized distance from -1
must absorb both the first carry gap and its square. -/
private theorem normalized_negative_endpoint {a b g t p q : ℤ}
    (hq : 0<q) (hEq : a*p= -q*g*t) (hOld : (a-b)^2+(a-b)≤a+g*t) :
    q*((a-b)^2+(a-b))≤(q-p)*a := by
  have h := mul_le_mul_of_nonneg_left hOld hq.le
  nlinarith only [h,hEq]

end A066023.NegativePhaseFrontier

namespace A066023.NegativePhaseFrontier

open A066023.FractionalFixedPhase

private def shiftedSextic (q h : ℤ) : ℤ :=
  q^6+q^5*h+q^4*h^2+q^3*h^3+q^2*h^4+q*h^5+h^6

private theorem cyclotomic_phase_at_shift (n : ℤ) :
    phase n+1=(n+1)*(-n^4+n^3+n^2+1) := by
  unfold phase
  ring

/-- The original root removes the numerator from the shifted seventh-power
difference. It also makes all three primitive phase coordinates units. -/
private theorem primitive_negative_shift {n a b k g t p q u : ℤ}
    (hAB : IsCoprime a b) (hQP : IsCoprime q p) (hUK : IsCoprime u (k+1))
    (hUN : u∣n+1) (hUS : u∣a*n^2+b) (hRoot : a*n^2+b∣k^7+1)
    (hLinear : a*(k-n)=b*(n^3-2*n-1)-g*t) (hRat : a*p= -q*g*t) :
    u∣shiftedSextic q (q-p) ∧
      IsCoprime u q ∧ IsCoprime u p ∧ IsCoprime u (q-p) := by
  have hSA : IsCoprime (a*n^2+b) a := by
    rw [add_comm]
    exact (hAB.add_mul_left_right _).symm
  have hUA := hSA.of_isCoprime_of_dvd_left hUS
  have hQA : q∣a := hQP.dvd_of_dvd_mul_right ⟨-g*t,by linear_combination hRat⟩
  have hUQ := hUA.of_isCoprime_of_dvd_right hQA
  have hRaw := (hUS.trans (fractional_phase hLinear)).mul_left q
  rw [show q*(a*(k-phase n)+g*t)=a*(q*(k+1)-p)-a*q*(phase n+1) by
    linear_combination hRat] at hRaw
  have hShift := (hUN.trans (show n+1∣phase n+1 from ⟨_,cyclotomic_phase_at_shift n⟩)).mul_left (a*q)
  have hPcon : u∣q*(k+1)-p :=
    hUA.dvd_of_dvd_mul_left (by simpa only [sub_add_cancel] using dvd_add hRaw hShift)
  obtain ⟨z,hz⟩ := hPcon
  have hUP : IsCoprime u p := by
    rw [show p=q*(k+1)+u*(-z) by linear_combination -hz]
    exact (hUQ.mul_right hUK).add_mul_left_right _
  have hURoot : u∣k^7+1 := hUS.trans hRoot
  have hUK0 : IsCoprime u k := by
    obtain ⟨w,hw⟩ := hURoot
    exact ⟨w,-k^6,by linear_combination -hw⟩
  have hUH : IsCoprime u (q-p) := by
    rw [show q-p=-(q*k)+u*z by linear_combination hz]
    exact ((hUQ.mul_right hUK0).neg_right).add_mul_left_right _
  have hPow := (fixed_phase_powers hAB hUN hUS hRoot hLinear
    (show a*(-p)=q*g*t by linear_combination -hRat)).2
  have hDifference : u∣q^7-(q-p)^7 := by
    rw [show q^7-(q-p)^7=-((-p+q)^7-q^7) by ring]
    exact dvd_neg.mpr hPow
  rw [show q^7-(q-p)^7=p*shiftedSextic q (q-p) by unfold shiftedSextic; ring] at hDifference
  exact ⟨hUP.dvd_of_dvd_mul_left hDifference,hUQ,hUP,hUH⟩

/-- The denominator restriction from the shifted chart improves from degree
seven to degree six in the primitive phase denominator. -/
private theorem primitive_negative_shift_height {p q u : ℤ}
    (hp : 0<p) (hpq : p<q) (hDiv : u∣shiftedSextic q (q-p)) :
    u≤q^6+6*q^5*(q-p) ∧ u<7*q^6 := by
  let h := q-p
  have h0 : 0<h := by dsimp [h]; omega
  have hh : h<q := by dsimp [h]; omega
  have hq : 0<q := h0.trans hh
  have hBound (i : ℕ) (hi : i≤5) : q^(5-i)*h^(i+1)≤q^5*h := calc
    _ = (q^(5-i)*h^i)*h := by rw [pow_succ]; ring
    _ ≤ (q^(5-i)*q^i)*h := by
      gcongr
    _ = q^5*h := by
      rw [←pow_add, Nat.sub_add_cancel hi]
  have h2 := hBound 1 (by decide)
  have h3 := hBound 2 (by decide)
  have h4 := hBound 3 (by decide)
  have h5 := hBound 4 (by decide)
  have h6 := hBound 5 (by decide)
  norm_num at h2 h3 h4 h5 h6
  have hMax : shiftedSextic q h≤q^6+6*q^5*h := by
    unfold shiftedSextic
    linarith only [h2,h3,h4,h5,h6]
  have hPos : 0<shiftedSextic q h := by unfold shiftedSextic; positivity
  have hLe := Int.le_of_dvd hPos hDiv
  refine ⟨hLe.trans hMax,?_⟩
  have hlt := mul_lt_mul_of_pos_left hh (show 0<6*q^5 by positivity)
  nlinarith only [hLe,hMax,hlt]

end A066023.NegativePhaseFrontier

namespace A066023.NegativePhaseFrontier

/-- The exact negative signed child has a primitive rational phase with an
explicit endpoint gap and a saturated degree-six shifted divisor. -/
private theorem canonical_negative_phase {n A L D k : ℕ} {t T : ℤ}
    (_hn : 1<n) (hL : 0<L) (hGap : L+2≤A) (hAB : A.Coprime L) (hAn : A<n)
    (hHeight : n*A<L^3) (hProduct : n^7+1=D*(A*n^2+L))
    (hAD : A*D+k=n^5) (hLD : L*D=k*n^2+1) (hRoot : n^7+1∣k^7+1) :
    let g : ℤ := (n+1).gcd (k+1)
    let u : ℤ := (((n+1)/((n+1).gcd (k+1)):ℕ):ℤ)
    1<u → t<0 → (A:ℤ)*(n:ℤ)^2+L=u*T →
    (A:ℤ)*((k:ℤ)-n)=(L:ℤ)*((n:ℤ)^3-2*n-1)-g*t →
    ∃ p q : ℤ, 0<p ∧ p<q ∧ IsCoprime q p ∧ (A:ℤ)*p= -q*g*t ∧
      (-t)*q<p*u ∧ q*(((A:ℤ)-L)^2+(A:ℤ)-L)≤(q-p)*A ∧
      u∣shiftedSextic q (q-p) ∧ IsCoprime u q ∧ IsCoprime u p ∧ IsCoprime u (q-p) ∧
      u≤q^6+6*q^5*(q-p) ∧ u<7*q^6 := by
  intro g u _hu ht hS hLinear
  let a : ℤ := A
  let b : ℤ := L
  have hb : 0<b := by dsimp [b]; exact_mod_cast hL
  have hba : b<a := by dsimp [a,b]; exact_mod_cast (show L<A by omega)
  have ha : 0<a := hb.trans hba
  have hAnZ : a<(n:ℤ) := by dsimp [a]; exact_mod_cast hAn
  have hHC : (n:ℤ)*a<b^3 := by dsimp [a,b]; exact_mod_cast hHeight
  have hCz : IsCoprime a b := hAB.isCoprime
  have hg : 0<g := by
    dsimp only [g]
    exact_mod_cast Nat.gcd_pos_of_pos_left (k+1) (Nat.succ_pos n)
  obtain ⟨hShift,_,hUk,_⟩ := A066023.CyclotomicHalfMass.canonical_shift_factors hRoot
  change (n:ℤ)+1=g*u at hShift
  have hUN : u∣(n:ℤ)+1 := ⟨g,by simpa only [mul_comm] using hShift⟩
  have hUS : u∣a*(n:ℤ)^2+b := ⟨T,hS⟩
  have hUK : IsCoprime u ((k:ℤ)+1) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      unfold u
      rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
      exact hUk.gcd_eq_one)
  have hProductZ : (n:ℤ)^7+1=(D:ℤ)*(a*(n:ℤ)^2+b) := by
    dsimp [a,b]
    exact_mod_cast hProduct
  have hFactor : a*(n:ℤ)^2+b∣(n:ℤ)^7+1 :=
    ⟨D,by simpa only [mul_comm (D:ℤ)] using hProductZ⟩
  have hRootS : a*(n:ℤ)^2+b∣(k:ℤ)^7+1 := hFactor.trans (by exact_mod_cast hRoot)
  have hMoment : (k:ℤ)*(a*(n:ℤ)^2+b)+a=b*(n:ℤ)^5 := by
    dsimp [a,b]
    exact_mod_cast (calc
      k*(A*n^2+L)+A = A*(k*n^2+1)+k*L := by ring
      _ = L*(A*D+k) := by rw [←hLD]; ring
      _ = L*n^5 := by rw [hAD])
  have hEndpoint := (negative_endpoint hb hba hAnZ hHC hFactor hMoment hLinear hg ht).1
  let w := -(g*t)
  have hw : 0<w := neg_pos.mpr (mul_neg_of_pos_of_neg hg ht)
  have hwa : w<a := by
    dsimp [w]
    nlinarith only [hEndpoint,sq_nonneg (a-b),sub_pos.mpr hba]
  let e : ℤ := a.gcd w
  have heNat := Int.gcd_pos_of_ne_zero_left w ha.ne'
  have he : 0<e := by dsimp only [e]; exact_mod_cast heNat
  obtain ⟨q,p,hC,hAQ,hWP⟩ := Int.exists_gcd_one heNat
  change a=q*e at hAQ
  change w=p*e at hWP
  have hp : 0<p := by
    have h := hw
    rw [hWP] at h
    exact pos_of_mul_pos_left h he.le
  have hpq : p<q := by
    apply lt_of_mul_lt_mul_right (a:=e) _ he.le
    simpa only [←hAQ,←hWP] using hwa
  have hRat : a*p= -q*g*t := by
    dsimp [w] at hWP
    linear_combination p*hAQ-q*hWP
  have hLower : (-t)*q<p*u := by
    apply lt_of_mul_lt_mul_left (a:=g) _ hg.le
    have hLT := mul_lt_mul_of_pos_right (show a<(n:ℤ)+1 by linarith only [hAnZ]) hp
    have hLeft : g*((-t)*q)=a*p := by linear_combination -hRat
    have hRight : g*(p*u)=((n:ℤ)+1)*p := by linear_combination -p*hShift
    simpa only [hLeft,hRight] using hLT
  have hCo := Int.isCoprime_iff_gcd_eq_one.mpr hC
  have hGapQ := normalized_negative_endpoint (hp.trans hpq) hRat hEndpoint
  obtain ⟨hD,hQ,hP,hH⟩ := primitive_negative_shift hCz hCo hUK hUN hUS hRootS hLinear hRat
  obtain ⟨hBound,hBoundStrict⟩ := primitive_negative_shift_height hp hpq hD
  refine ⟨p,q,hp,hpq,hCo,hRat,hLower,?_,hD,hQ,hP,hH,hBound,hBoundStrict⟩
  dsimp [a,b] at hGapQ
  nlinarith only [hGapQ]

end A066023.NegativePhaseFrontier

namespace A066023.NegativePhaseKernel

private abbrev Row := ℕ × ℕ

private def appendRow (x y : Row) : Row :=
  if hc : x.1.Coprime y.1 then
    (x.1*y.1,(Nat.chineseRemainder hc x.2 y.2).val)
  else (0,0)

private def combine (left right : List Row) : List Row :=
  left.flatMap fun x => right.map (appendRow x)

private def Covered (n m : ℕ) (rows : List Row) : Prop :=
  Exists (fun r : ℕ => (m,r) ∈ rows ∧ Nat.ModEq m n r ∧ LT.lt r m)

private theorem cover_one (n : ℕ) {rows : List Row} (h : (1,0)∈rows) :
    Covered n 1 rows := ⟨0,h,Nat.modEq_one,by decide⟩

private theorem cover_mul {n a b : ℕ} {xs ys : List Row} (hCop : a.Coprime b)
    (hx : Covered n a xs) (hy : Covered n b ys) : Covered n (a*b) (combine xs ys) := by
  obtain ⟨r,hr,hrMod,hrLt⟩ := hx
  obtain ⟨s,hs,hsMod,hsLt⟩ := hy
  let z := (Nat.chineseRemainder hCop r s).val
  have hz : appendRow (a,r) (b,s)=(a*b,z) := by
    unfold appendRow
    dsimp only
    split
    · rfl
    · contradiction
  refine ⟨z,?_,Nat.chineseRemainder_modEq_unique hCop hrMod hsMod,
    Nat.chineseRemainder_lt_mul hCop r s (by omega) (by omega)⟩
  apply List.mem_flatMap.mpr
  exact ⟨(a,r),hr,List.mem_map.mpr ⟨(b,s),hs,hz⟩⟩

private def Certified (n : ℕ) (valueF valueR : ℤ) (cap : ℕ) (rows : List Row) : Prop :=
  ∀ {m : ℕ}, m∣cap → (m:ℤ)∣valueF → (m:ℤ)∣valueR → Covered n m rows

private theorem combine_certified {n a b : ℕ} {F R : ℤ} {xs ys : List Row} (hCop : a.Coprime b)
    (hx : Certified n F R a xs) (hy : Certified n F R b ys) :
    Certified n F R (a*b) (combine xs ys) := by
  intro m hm hF hR
  have hM := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hCop).mpr hm
  have hLeft : m.gcd a∣m := Nat.gcd_dvd_left _ _
  have hRight : m.gcd b∣m := Nat.gcd_dvd_left _ _
  rw [←hM]
  exact cover_mul (hCop.gcd_both _ _)
    (hx (Nat.gcd_dvd_right _ _) ((Int.natCast_dvd_natCast.mpr hLeft).trans hF)
      ((Int.natCast_dvd_natCast.mpr hLeft).trans hR))
    (hy (Nat.gcd_dvd_right _ _) ((Int.natCast_dvd_natCast.mpr hRight).trans hF)
      ((Int.natCast_dvd_natCast.mpr hRight).trans hR))

private theorem prime_certified {n p : ℕ} {F R : ℤ} {rs : List ℕ} (hp : p.Prime)
    (hRoots : (p:ℤ)∣F → (p:ℤ)∣R → ∃ r∈rs, Nat.ModEq p n r ∧ r<p) :
    Certified n F R p ((1,0)::rs.map fun r => (p,r)) := by
  intro m hm hF hR
  rcases (Nat.dvd_prime hp).mp hm with hOne|hPrime
  · rw [hOne]
    exact cover_one n List.mem_cons_self
  · subst m
    obtain ⟨r,hr,hMod,hLt⟩ := hRoots hF hR
    exact ⟨r,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩),hMod,hLt⟩

private theorem prime_square_certified {n p : ℕ} {F R : ℤ} {rs ss : List ℕ} (hp : p.Prime)
    (hRoots : (p:ℤ)∣F → (p:ℤ)∣R → ∃ r∈rs, Nat.ModEq p n r ∧ r<p)
    (hSquare : (p^2:ℤ)∣F → (p^2:ℤ)∣R → ∃ s∈ss, Nat.ModEq (p^2) n s ∧ s<p^2) :
    Certified n F R (p^2) ((1,0)::(rs.map fun r => (p,r)) ++ ss.map (fun s => (p^2,s))) := by
  intro m hm hF hR
  obtain ⟨e,he,hm⟩ := (Nat.dvd_prime_pow hp).mp hm
  subst m
  interval_cases e
  · simp only [pow_zero]
    exact cover_one n List.mem_cons_self
  · simp only [pow_one] at hF hR ⊢
    obtain ⟨r,hr,hMod,hLt⟩ := hRoots hF hR
    exact ⟨r,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)),hMod,hLt⟩
  · push_cast at hF hR
    obtain ⟨s,hs,hMod,hLt⟩ := hSquare hF hR
    exact ⟨s,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)),hMod,hLt⟩

private def safe (q : ℕ) (row : Row) : Bool :=
  decide (row.2≤1 ∨ row.1≤q*row.2^2 ∨ row.1^2≤row.2^5)

private theorem no_geometry_from_table {n S q : ℕ} {rows : List Row}
    (hCover : Covered n S rows) (hTable : rows.all (safe q)=true)
    (hn : 1<n) (hBelow : n<S) (hCut : q*n^2<S) (hFifth : n^5<S^2) : False := by
  obtain ⟨r,hr,hrMod,hrLt⟩ := hCover
  have he : n=r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hBelow,Nat.mod_eq_of_lt hrLt] using hrMod
  subst r
  have hRow := (List.all_eq_true.mp hTable) (S,n) hr
  have h : n≤1 ∨ S≤q*n^2 ∨ S^2≤n^5 := of_decide_eq_true hRow
  omega

end A066023.NegativePhaseKernel

namespace A066023.NegativePhaseKernel

/-- A single pair of CRT weights for the full caps gives a merge for any
two divisors of those caps. No extended gcd is needed per table row. -/
private structure CRTWeights (a b x y : ℕ) : Prop where
  xLeft : Nat.ModEq a x 0
  xRight : Nat.ModEq b x 1
  yLeft : Nat.ModEq a y 1
  yRight : Nat.ModEq b y 0

private def appendWeighted (x y : ℕ) (r s : Row) : Row :=
  (r.1*s.1,(x*s.2+y*r.2)%(r.1*s.1))

private def combineWeighted (x y : ℕ) (left right : List Row) : List Row :=
  left.flatMap fun r => right.map (appendWeighted x y r)

private theorem cover_mul_weighted {n a b A B x y : ℕ} {xs ys : List Row}
    (hw : CRTWeights A B x y) (ha : a∣A) (hb : b∣B) (hCop : a.Coprime b)
    (hx : Covered n a xs) (hy : Covered n b ys) :
    Covered n (a*b) (combineWeighted x y xs ys) := by
  obtain ⟨r,hr,hrMod,hrLt⟩ := hx
  obtain ⟨s,hs,hsMod,hsLt⟩ := hy
  let z := (x*s+y*r)%(a*b)
  have hz : appendWeighted x y (a,r) (b,s)=(a*b,z) := rfl
  have hza : Nat.ModEq a z r := by
    have h := (((hw.xLeft.of_dvd ha).mul_right s).add ((hw.yLeft.of_dvd ha).mul_right r))
    exact ((Nat.mod_modEq (x*s+y*r) (a*b)).of_dvd (dvd_mul_right a b)).trans (by simpa using h)
  have hzb : Nat.ModEq b z s := by
    have h := (((hw.xRight.of_dvd hb).mul_right s).add ((hw.yRight.of_dvd hb).mul_right r))
    exact ((Nat.mod_modEq (x*s+y*r) (a*b)).of_dvd (dvd_mul_left b a)).trans (by simpa using h)
  refine ⟨z,?_,(Nat.modEq_and_modEq_iff_modEq_mul hCop).mp
    ⟨hrMod.trans hza.symm,hsMod.trans hzb.symm⟩,Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
  apply List.mem_flatMap.mpr
  exact ⟨(a,r),hr,List.mem_map.mpr ⟨(b,s),hs,hz⟩⟩

private theorem combine_certified_weighted {n a b x y : ℕ} {F R : ℤ} {xs ys : List Row}
    (hCop : a.Coprime b) (hw : CRTWeights a b x y)
    (hx : Certified n F R a xs) (hy : Certified n F R b ys) :
    Certified n F R (a*b) (combineWeighted x y xs ys) := by
  intro m hm hF hR
  have hM := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hCop).mpr hm
  have hLeft : m.gcd a∣m := Nat.gcd_dvd_left _ _
  have hRight : m.gcd b∣m := Nat.gcd_dvd_left _ _
  rw [←hM]
  exact cover_mul_weighted hw (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) (hCop.gcd_both _ _)
    (hx (Nat.gcd_dvd_right _ _) ((Int.natCast_dvd_natCast.mpr hLeft).trans hF)
      ((Int.natCast_dvd_natCast.mpr hLeft).trans hR))
    (hy (Nat.gcd_dvd_right _ _) ((Int.natCast_dvd_natCast.mpr hRight).trans hF)
      ((Int.natCast_dvd_natCast.mpr hRight).trans hR))

end A066023.NegativePhaseKernel

namespace A066023.NegativePhaseKernel

open A066023.FractionalFixedPhase

private theorem roots_from_product {p n : ℕ} (hp : p.Prime) :
    ∀ rs : List ℕ, (∀ r∈rs, r<p) →
      (p:ℤ)∣(rs.map fun r : ℕ => (n:ℤ)-(r:ℤ)).prod →
      ∃ r∈rs, Nat.ModEq p n r ∧ r<p := by
  intro rs
  induction rs with
  | nil =>
    intro _ h
    change (p:ℤ)∣1 at h
    have hBad : p∣1 := by exact_mod_cast h
    exact (hp.not_dvd_one hBad).elim
  | cons r rs ih =>
    intro hLt h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h with hOne|hRest
    · exact ⟨r,List.mem_cons_self,Nat.modEq_iff_dvd.mpr (dvd_sub_comm.mp hOne),hLt r List.mem_cons_self⟩
    · obtain ⟨s,hs,hMod,hsLt⟩ := ih (fun s hs => hLt s (List.mem_cons_of_mem _ hs)) hRest
      exact ⟨s,List.mem_cons_of_mem _ hs,hMod,hsLt⟩

private theorem weighted_append (x y : ℕ) (ls lt right : List Row) :
    combineWeighted x y (ls++lt) right =
      combineWeighted x y ls right ++ combineWeighted x y lt right := by
  simp only [combineWeighted,List.flatMap_append]

private theorem local_one (n : ℕ) (F R : ℤ) : Certified n F R 1 [(1,0)] := by
  intro m hm _ _
  rw [Nat.dvd_one.mp hm]
  exact ⟨0,List.mem_cons_self,Nat.modEq_one,by decide⟩

private theorem cover_shift {n u : ℕ} (hu : 0<u) (hUN : u∣n+1) :
    Covered n u [(u,u-1)] := by
  refine ⟨u-1,List.mem_cons_self,?_,by omega⟩
  obtain ⟨d,hd⟩ := hUN
  have hz : (n:ℤ)+1=(u:ℤ)*d := by exact_mod_cast hd
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨1-d,?_⟩
  rw [Nat.cast_sub (by omega : 1≤u),Nat.cast_one]
  linear_combination -hz

private theorem shifted_product_cover {n u T A B x y z w : ℕ} {F R : ℤ} {xs ys : List Row}
    (hCA : u.Coprime A) (hCB : u.Coprime B) (hAB : A.Coprime B)
    (hW1 : CRTWeights u A x y) (hW2 : CRTWeights (u*A) B z w)
    (sx : Certified n F R A xs) (sy : Certified n F R B ys)
    (hu : 0<u) (hUN : u∣n+1) (hT : T∣A*B)
    (hF : (T:ℤ)∣F) (hR : (T:ℤ)∣R) :
    Covered n (u*T) (combineWeighted z w (combineWeighted x y [(u,u-1)] xs) ys) := by
  let i := T.gcd A
  let j := T.gcd B
  have hTi : i∣T := Nat.gcd_dvd_left _ _
  have hTj : j∣T := Nat.gcd_dvd_left _ _
  have hi : i∣A := Nat.gcd_dvd_right _ _
  have hj : j∣B := Nat.gcd_dvd_right _ _
  have hEq : i*j=T := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hAB).mpr hT
  have hCovI := sx hi ((Int.natCast_dvd_natCast.mpr hTi).trans hF)
    ((Int.natCast_dvd_natCast.mpr hTi).trans hR)
  have hCovJ := sy hj ((Int.natCast_dvd_natCast.mpr hTj).trans hF)
    ((Int.natCast_dvd_natCast.mpr hTj).trans hR)
  have hFirst := cover_mul_weighted hW1 (dvd_refl u) hi (hCA.of_dvd_right hi) (cover_shift hu hUN) hCovI
  have hSecond : (u*i).Coprime j :=
    (hCB.of_dvd_right hj).mul_left ((hAB.of_dvd_left hi).of_dvd_right hj)
  have hRes := cover_mul_weighted hW2 (Nat.mul_dvd_mul (dvd_refl u) hi) hj hSecond hFirst hCovJ
  simpa only [mul_assoc,hEq] using hRes

private theorem two_prime_options {u l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hC : l.Coprime r) (hD : u∣l*r) (hu : 1<u) :
    u=l ∨ u=r ∨ u=l*r := by
  have hEq := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hC).mpr hD
  rcases (Nat.dvd_prime hl).mp (Nat.gcd_dvd_right u l) with ha|ha <;>
    rcases (Nat.dvd_prime hr).mp (Nat.gcd_dvd_right u r) with hb|hb <;>
    rw [ha,hb] at hEq
  · omega
  · exact Or.inr (Or.inl (by simpa using hEq.symm))
  · exact Or.inl (by simpa using hEq.symm)
  · exact Or.inr (Or.inr hEq.symm)

private theorem coprime_shift_phi {u n T : ℕ} (hu7 : u.Coprime 7) (hUN : u∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) : u.Coprime T := by
  obtain ⟨w,hw⟩ := hUN
  have hz : (n:ℤ)+1=(u:ℤ)*w := by exact_mod_cast hw
  have hPhi : cyclotomic n=7+(u:ℤ)*(w*((n:ℤ)^5-2*(n:ℤ)^4+3*(n:ℤ)^3-4*(n:ℤ)^2+5*n-6)) := by
    unfold cyclotomic
    linear_combination ((n:ℤ)^5-2*(n:ℤ)^4+3*(n:ℤ)^3-4*(n:ℤ)^2+5*n-6)*hz
  have hUC : IsCoprime (u:ℤ) (cyclotomic n) := by
    rw [hPhi]
    exact hu7.isCoprime.add_mul_left_right _
  have hh := (hUC.of_isCoprime_of_dvd_right hF).natCoprime
  simpa only [Int.natAbs_natCast] using hh

private theorem geometry_cut {n a b q : ℕ} (hn : 1<n) (ha : 0<a) (hb : 0<b)
    (hSq : n<a^2) (hQ : 0<q) (hQa : q∣a) :
    n<a*n^2+b ∧ q*n^2<a*n^2+b ∧ n^5<(a*n^2+b)^2 := by
  have hqa := Nat.le_of_dvd ha hQa
  have hCut : q*n^2<a*n^2+b := by
    have h := Nat.mul_le_mul_right (n^2) hqa
    omega
  have hBelow : n<a*n^2+b := by
    have hL := Nat.mul_le_mul_right (n^2) (show 1≤q by omega)
    have hN := Nat.mul_le_mul_left n (show 1≤n by omega)
    nlinarith only [hN,hL,hCut]
  have hL := Nat.mul_lt_mul_of_pos_right hSq (show 0<n^4 by positivity)
  have hRight : (a*n^2)^2≤(a*n^2+b)^2 :=
    Nat.pow_le_pow_left (show a*n^2≤a*n^2+b by omega) 2
  refine ⟨hBelow,hCut,lt_of_lt_of_le ?_ hRight⟩
  nlinarith only [hL]

end A066023.NegativePhaseKernel

namespace A066023.NegativePhaseKernel

private def fastPow (m a e : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 1 (fun b _ z => (z*z*(if b then a else 1))%m) e

private theorem fastPow_bit {m a e : ℕ} (hm : 1 < m) (b : Bool) :
    fastPow m a (e.bit b)=(fastPow m a e*fastPow m a e*(if b then a else 1))%m := by
  unfold fastPow
  rw [Nat.binaryRec_eq b e (Or.inl (by
    change (1:ℕ)%m=1
    exact Nat.mod_eq_of_lt hm))]

private theorem fastPow_lt {m : ℕ} (hm : 1 < m) (a e : ℕ) : fastPow m a e < m := by
  induction e using Nat.binaryRec with
  | zero => exact hm
  | bit b e _ =>
    rw [fastPow_bit hm]
    exact Nat.mod_lt _ (by omega)

private theorem fastPow_cast {m : ℕ} (hm : 1 < m) (a e : ℕ) :
    (fastPow m a e:ZMod m)=(a:ZMod m)^e := by
  induction e using Nat.binaryRec with
  | zero => simp [fastPow]
  | bit b e ih =>
    rw [fastPow_bit hm,ZMod.natCast_mod]
    push_cast
    rw [ih]
    cases b <;> simp [Nat.bit,pow_add,pow_mul,mul_comm 2 e,sq,mul_assoc]

private theorem prime_factor_from_prod {p : ℕ} (hp : p.Prime) :
    ∀ xs : List ℕ, p∣xs.prod → ∃ q∈xs, p∣q := by
  intro xs
  induction xs with
  | nil =>
    intro h
    exact (hp.not_dvd_one h).elim
  | cons q qs ih =>
    intro h
    rcases hp.dvd_mul.mp h with hd|hd
    · exact ⟨q,List.mem_cons_self,hd⟩
    · obtain ⟨r,hr,hrD⟩ := ih hd
      exact ⟨r,List.mem_cons_of_mem _ hr,hrD⟩

private theorem prime_of_certificate {m a : ℕ} (hm : 1 < m) (ls : List ℕ)
    (hProd : ls.prod=m-1) (hPrimes : ∀ q∈ls, q.Prime)
    (hFull : fastPow m a (m-1)=1)
    (hProper : ls.all (fun q => decide (fastPow m a ((m-1)/q)≠1))=true) : m.Prime := by
  apply lucas_primality m (a:ZMod m)
  · rw [←fastPow_cast hm,hFull,Nat.cast_one]
  · intro q hq hqD he
    rw [←hProd] at hqD
    obtain ⟨r,hr,hrD⟩ := prime_factor_from_prod hq ls hqD
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hPrimes r hr)).1 hrD
    subst r
    have hNon : fastPow m a ((m-1)/q)≠1 :=
      of_decide_eq_true ((List.all_eq_true.mp hProper) q hr)
    apply hNon
    rw [←fastPow_cast hm] at he
    have hCast : (fastPow m a ((m-1)/q):ZMod m)=((1:ℕ):ZMod m) := by
      simpa only [Nat.cast_one] using he
    have hMod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hCast
    unfold Nat.ModEq at hMod
    rwa [Nat.mod_eq_of_lt (fastPow_lt hm _ _),Nat.mod_eq_of_lt hm] at hMod

end A066023.NegativePhaseKernel

namespace A066023.NegativePhaseKernel

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_41 : Nat.Prime 41 := by norm_num

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem prime_59 : Nat.Prime 59 := by norm_num

private theorem prime_61 : Nat.Prime 61 := by norm_num

private theorem prime_71 : Nat.Prime 71 := by norm_num

private theorem prime_73 : Nat.Prime 73 := by norm_num

private theorem prime_79 : Nat.Prime 79 := by norm_num

private theorem prime_89 : Nat.Prime 89 := by norm_num

private theorem prime_97 : Nat.Prime 97 := by norm_num

private theorem prime_101 : Nat.Prime 101 := by norm_num

private theorem prime_107 : Nat.Prime 107 := by norm_num

private theorem prime_109 : Nat.Prime 109 := by norm_num

private theorem prime_113 : Nat.Prime 113 := by norm_num

private theorem prime_127 : Nat.Prime 127 := by norm_num

private theorem prime_131 : Nat.Prime 131 := by norm_num

private theorem prime_149 : Nat.Prime 149 := by norm_num

private theorem prime_173 : Nat.Prime 173 := by norm_num

private theorem prime_179 : Nat.Prime 179 := by norm_num

private theorem prime_191 : Nat.Prime 191 := by norm_num

private theorem prime_197 : Nat.Prime 197 := by norm_num

private theorem prime_199 : Nat.Prime 199 := by norm_num

private theorem prime_211 : Nat.Prime 211 := by norm_num

private theorem prime_239 : Nat.Prime 239 := by norm_num

private theorem prime_281 : Nat.Prime 281 := by norm_num

private theorem prime_313 : Nat.Prime 313 := by norm_num

private theorem prime_337 : Nat.Prime 337 := by norm_num

private theorem prime_379 : Nat.Prime 379 := by norm_num

private theorem prime_397 : Nat.Prime 397 := by norm_num

private theorem prime_421 : Nat.Prime 421 := by norm_num

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem prime_463 : Nat.Prime 463 := by norm_num

private theorem prime_499 : Nat.Prime 499 := by norm_num

private theorem prime_547 : Nat.Prime 547 := by norm_num

private theorem prime_617 : Nat.Prime 617 := by norm_num

private theorem prime_631 : Nat.Prime 631 := by norm_num

private theorem prime_733 : Nat.Prime 733 := by norm_num

private theorem prime_743 : Nat.Prime 743 := by norm_num

private theorem prime_757 : Nat.Prime 757 := by norm_num

private theorem prime_827 : Nat.Prime 827 := by norm_num

private theorem prime_829 : Nat.Prime 829 := by norm_num

private theorem prime_859 : Nat.Prime 859 := by norm_num

private theorem prime_883 : Nat.Prime 883 := by norm_num

private theorem prime_953 : Nat.Prime 953 := by norm_num

private theorem prime_967 : Nat.Prime 967 := by norm_num

private theorem prime_1009 : Nat.Prime 1009 := by norm_num

private theorem prime_1049 : Nat.Prime 1049 := by norm_num

private theorem prime_1051 : Nat.Prime 1051 := by norm_num

private theorem prime_1093 : Nat.Prime 1093 := by norm_num

private theorem prime_1103 : Nat.Prime 1103 := by norm_num

private theorem prime_1223 : Nat.Prime 1223 := by norm_num

private theorem prime_1277 : Nat.Prime 1277 := by norm_num

private theorem prime_1289 : Nat.Prime 1289 := by norm_num

private theorem prime_1303 : Nat.Prime 1303 := by norm_num

private theorem prime_1399 : Nat.Prime 1399 := by norm_num

private theorem prime_1499 : Nat.Prime 1499 := by norm_num

private theorem prime_1571 : Nat.Prime 1571 := by norm_num

private theorem prime_1583 : Nat.Prime 1583 := by norm_num

private theorem prime_1619 : Nat.Prime 1619 := by norm_num

private theorem prime_1637 : Nat.Prime 1637 := by norm_num

private theorem prime_1697 : Nat.Prime 1697 := by norm_num

private theorem prime_1877 : Nat.Prime 1877 := by norm_num

private theorem prime_1913 : Nat.Prime 1913 := by norm_num

private theorem prime_2129 : Nat.Prime 2129 := by norm_num

private theorem prime_2213 : Nat.Prime 2213 := by norm_num

private theorem prime_2381 : Nat.Prime 2381 := by norm_num

private theorem prime_2423 : Nat.Prime 2423 := by norm_num

private theorem prime_2767 : Nat.Prime 2767 := by norm_num

private theorem prime_2801 : Nat.Prime 2801 := by norm_num

private theorem prime_2917 : Nat.Prime 2917 := by norm_num

private theorem prime_3011 : Nat.Prime 3011 := by norm_num

private theorem prime_3347 : Nat.Prime 3347 := by norm_num

private theorem prime_3361 : Nat.Prime 3361 := by norm_num

private theorem prime_3457 : Nat.Prime 3457 := by norm_num

private theorem prime_3557 : Nat.Prime 3557 := by norm_num

private theorem prime_3607 : Nat.Prime 3607 := by norm_num

private theorem prime_3637 : Nat.Prime 3637 := by norm_num

private theorem prime_4019 : Nat.Prime 4019 := by norm_num

private theorem prime_4051 : Nat.Prime 4051 := by norm_num

private theorem prime_4229 : Nat.Prime 4229 := by norm_num

private theorem prime_4271 : Nat.Prime 4271 := by norm_num

private theorem prime_4327 : Nat.Prime 4327 := by norm_num

private theorem prime_4481 : Nat.Prime 4481 := by norm_num

private theorem prime_4733 : Nat.Prime 4733 := by norm_num

private theorem prime_5113 : Nat.Prime 5113 := by norm_num

private theorem prime_5741 : Nat.Prime 5741 := by norm_num

private theorem prime_6133 : Nat.Prime 6133 := by norm_num

private theorem prime_6263 : Nat.Prime 6263 := by norm_num

private theorem prime_6427 : Nat.Prime 6427 := by norm_num

private theorem prime_6763 : Nat.Prime 6763 := by norm_num

private theorem prime_6959 : Nat.Prime 6959 := by norm_num

private theorem prime_7043 : Nat.Prime 7043 := by norm_num

private theorem prime_8681 : Nat.Prime 8681 := by norm_num

private theorem prime_8933 : Nat.Prime 8933 := by norm_num

private theorem prime_9479 : Nat.Prime 9479 := by norm_num

private theorem prime_9833 : Nat.Prime 9833 := by norm_num

private theorem prime_10061 : Nat.Prime 10061 := by norm_num

private theorem prime_10459 : Nat.Prime 10459 := by norm_num

private theorem prime_11467 : Nat.Prime 11467 := by norm_num

private theorem prime_12239 : Nat.Prime 12239 := by norm_num

private theorem prime_12433 : Nat.Prime 12433 := by norm_num

private theorem prime_12713 : Nat.Prime 12713 := by norm_num

private theorem prime_13567 : Nat.Prime 13567 := by norm_num

private theorem prime_14197 : Nat.Prime 14197 := by norm_num

private theorem prime_14519 : Nat.Prime 14519 := by norm_num

private theorem prime_16633 : Nat.Prime 16633 := by norm_num

private theorem prime_17011 : Nat.Prime 17011 := by norm_num

private theorem prime_18047 : Nat.Prime 18047 := by norm_num

private theorem prime_18341 : Nat.Prime 18341 := by norm_num

private theorem prime_19391 : Nat.Prime 19391 := by norm_num

private theorem prime_19531 : Nat.Prime 19531 := by norm_num

private theorem prime_19559 : Nat.Prime 19559 := by norm_num

private theorem prime_21617 : Nat.Prime 21617 := by norm_num

private theorem prime_22639 : Nat.Prime 22639 := by norm_num

private theorem prime_22709 : Nat.Prime 22709 := by norm_num

private theorem prime_22727 : Nat.Prime 22727 := by norm_num

private theorem prime_24571 : Nat.Prime 24571 := by norm_num

private theorem prime_24809 : Nat.Prime 24809 := by norm_num

private theorem prime_25999 : Nat.Prime 25999 := by norm_num

private theorem prime_27259 : Nat.Prime 27259 := by norm_num

private theorem prime_27791 : Nat.Prime 27791 := by norm_num

private theorem prime_31151 : Nat.Prime 31151 := by norm_num

private theorem prime_32719 : Nat.Prime 32719 := by norm_num

private theorem prime_33937 : Nat.Prime 33937 := by norm_num

private theorem prime_36037 : Nat.Prime 36037 := by norm_num

private theorem prime_36821 : Nat.Prime 36821 := by norm_num

private theorem prime_44017 : Nat.Prime 44017 := by norm_num

private theorem prime_44129 : Nat.Prime 44129 := by norm_num

private theorem prime_46687 : Nat.Prime 46687 := by norm_num

private theorem prime_48679 : Nat.Prime 48679 := by norm_num

private theorem prime_48847 : Nat.Prime 48847 := by norm_num

private theorem prime_52067 : Nat.Prime 52067 := by norm_num

private theorem prime_55987 : Nat.Prime 55987 := by norm_num

private theorem prime_56197 : Nat.Prime 56197 := by norm_num

private theorem prime_62987 : Nat.Prime 62987 := by norm_num

private theorem prime_71443 : Nat.Prime 71443 := by norm_num

private theorem prime_72901 : Nat.Prime 72901 := by norm_num

private theorem prime_78989 : Nat.Prime 78989 := by norm_num

private theorem prime_83777 : Nat.Prime 83777 := by norm_num

private theorem prime_90631 : Nat.Prime 90631 := by norm_num

private theorem prime_96587 : Nat.Prime 96587 := by norm_num

private theorem prime_99989 : Nat.Prime 99989 := by norm_num

private theorem prime_100931 : Nat.Prime 100931 := by norm_num

private theorem prime_109201 : Nat.Prime 109201 := by norm_num

private theorem prime_126037 : Nat.Prime 126037 := by norm_num

private theorem prime_142031 : Nat.Prime 142031 := by norm_num

private theorem prime_160091 : Nat.Prime 160091 := by norm_num

private theorem prime_164683 : Nat.Prime 164683 := by norm_num

private theorem prime_170101 : Nat.Prime 170101 := by norm_num

private theorem prime_170227 : Nat.Prime 170227 := by norm_num

private theorem prime_172439 : Nat.Prime 172439 := by norm_num

private theorem prime_187433 : Nat.Prime 187433 := by norm_num

private theorem prime_189421 : Nat.Prime 189421 := by norm_num

private theorem prime_205339 : Nat.Prime 205339 := by norm_num

private theorem prime_268759 : Nat.Prime 268759 := by norm_num

private theorem prime_319831 : Nat.Prime 319831 := by norm_num

private theorem prime_372149 : Nat.Prime 372149 := by norm_num

private theorem prime_372709 : Nat.Prime 372709 := by norm_num

private theorem prime_418993 : Nat.Prime 418993 := by norm_num

private theorem prime_507347 : Nat.Prime 507347 := by norm_num

private theorem prime_543607 : Nat.Prime 543607 := by norm_num

private theorem prime_573679 : Nat.Prime 573679 := by norm_num

private theorem prime_583367 : Nat.Prime 583367 := by norm_num

private theorem prime_632857 : Nat.Prime 632857 := by norm_num

private theorem prime_668417 : Nat.Prime 668417 := by norm_num

private theorem prime_669971 : Nat.Prime 669971 := by norm_num

private theorem prime_734189 : Nat.Prime 734189 := by norm_num

private theorem prime_736429 : Nat.Prime 736429 := by norm_num

private theorem prime_811651 : Nat.Prime 811651 := by norm_num

private theorem prime_950867 : Nat.Prime 950867 := by norm_num

private theorem prime_1044443 : Nat.Prime 1044443 := by
  apply prime_of_certificate (a:=2) (by decide) [2,7,61,1223] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_61
    · subst r; exact prime_1223
  · decide +kernel
  · decide +kernel

private theorem prime_1056007 : Nat.Prime 1056007 := by
  apply prime_of_certificate (a:=5) (by decide) [2,3,3,7,17,17,29] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_17
    · subst r; exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_1063441 : Nat.Prime 1063441 := by
  apply prime_of_certificate (a:=13) (by decide) [2,2,2,2,3,3,5,7,211] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_211
  · decide +kernel
  · decide +kernel

private theorem prime_1080941 : Nat.Prime 1080941 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,5,7,7,1103] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_1103
  · decide +kernel
  · decide +kernel

private theorem prime_1108423 : Nat.Prime 1108423 := by
  apply prime_of_certificate (a:=3) (by decide) [2,3,3,7,19,463] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_19
    · subst r; exact prime_463
  · decide +kernel
  · decide +kernel

private theorem prime_1273609 : Nat.Prime 1273609 := by
  apply prime_of_certificate (a:=11) (by decide) [2,2,2,3,3,7,7,19,19] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_1345037 : Nat.Prime 1345037 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,7,11,11,397] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_11
    · subst r; exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_1399847 : Nat.Prime 1399847 := by
  apply prime_of_certificate (a:=5) (by decide) [2,7,99989] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_99989
  · decide +kernel
  · decide +kernel

private theorem prime_1443331 : Nat.Prime 1443331 := by
  apply prime_of_certificate (a:=15) (by decide) [2,3,3,5,7,29,79] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_29
    · subst r; exact prime_79
  · decide +kernel
  · decide +kernel

private theorem prime_1635817 : Nat.Prime 1635817 := by
  apply prime_of_certificate (a:=15) (by decide) [2,2,2,3,7,7,13,107] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_13
    · subst r; exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_1658119 : Nat.Prime 1658119 := by
  apply prime_of_certificate (a:=6) (by decide) [2,3,7,11,37,97] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_11
    · subst r; exact prime_37
    · subst r; exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_1839601 : Nat.Prime 1839601 := by
  apply prime_of_certificate (a:=31) (by decide) [2,2,2,2,3,3,5,5,7,73] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_2543899 : Nat.Prime 2543899 := by
  apply prime_of_certificate (a:=7) (by decide) [2,3,7,37,1637] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_37
    · subst r; exact prime_1637
  · decide +kernel
  · decide +kernel

private theorem prime_2559077 : Nat.Prime 2559077 := by
  apply prime_of_certificate (a:=2) (by decide) [2,2,13,29,1697] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_13
    · subst r; exact prime_29
    · subst r; exact prime_1697
  · decide +kernel
  · decide +kernel

private theorem prime_2571949 : Nat.Prime 2571949 := by
  apply prime_of_certificate (a:=10) (by decide) [2,2,3,3,71443] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_71443
  · decide +kernel
  · decide +kernel

private theorem prime_3181781 : Nat.Prime 3181781 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,5,7,22727] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_22727
  · decide +kernel
  · decide +kernel

private theorem prime_3252481 : Nat.Prime 3252481 := by
  apply prime_of_certificate (a:=13) (by decide) [2,2,2,2,2,2,2,2,3,5,7,11,11] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_3529037 : Nat.Prime 3529037 := by
  apply prime_of_certificate (a:=2) (by decide) [2,2,7,126037] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_126037
  · decide +kernel
  · decide +kernel

private theorem prime_3548213 : Nat.Prime 3548213 := by
  apply prime_of_certificate (a:=2) (by decide) [2,2,19,46687] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_19
    · subst r; exact prime_46687
  · decide +kernel
  · decide +kernel

private theorem prime_3559697 : Nat.Prime 3559697 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,2,2,7,37,859] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_37
    · subst r; exact prime_859
  · decide +kernel
  · decide +kernel

private theorem prime_4842251 : Nat.Prime 4842251 := by
  apply prime_of_certificate (a:=2) (by decide) [2,5,5,5,7,2767] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_2767
  · decide +kernel
  · decide +kernel

private theorem prime_5145589 : Nat.Prime 5145589 := by
  apply prime_of_certificate (a:=2) (by decide) [2,2,3,3,7,7,2917] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_2917
  · decide +kernel
  · decide +kernel

private theorem prime_5226901 : Nat.Prime 5226901 := by
  apply prime_of_certificate (a:=6) (by decide) [2,2,3,5,5,7,19,131] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_19
    · subst r; exact prime_131
  · decide +kernel
  · decide +kernel

private theorem prime_5417189 : Nat.Prime 5417189 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,7,31,79,79] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_31
    · subst r; exact prime_79
  · decide +kernel
  · decide +kernel

private theorem prime_5473679 : Nat.Prime 5473679 := by
  apply prime_of_certificate (a:=7) (by decide) [2,7,23,89,191] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_23
    · subst r; exact prime_89
    · subst r; exact prime_191
  · decide +kernel
  · decide +kernel

private theorem prime_5859617 : Nat.Prime 5859617 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,2,2,2,7,7,37,101] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_37
    · subst r; exact prime_101
  · decide +kernel
  · decide +kernel

private theorem prime_6059761 : Nat.Prime 6059761 := by
  apply prime_of_certificate (a:=13) (by decide) [2,2,2,2,3,5,7,3607] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_3607
  · decide +kernel
  · decide +kernel

private theorem prime_6078521 : Nat.Prime 6078521 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,2,5,7,17,1277] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_17
    · subst r; exact prime_1277
  · decide +kernel
  · decide +kernel

private theorem prime_6297593 : Nat.Prime 6297593 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,2,7,107,1051] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_107
    · subst r; exact prime_1051
  · decide +kernel
  · decide +kernel

private theorem prime_6326279 : Nat.Prime 6326279 := by
  apply prime_of_certificate (a:=7) (by decide) [2,7,17,19,1399] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_17
    · subst r; exact prime_19
    · subst r; exact prime_1399
  · decide +kernel
  · decide +kernel

private theorem prime_6344171 : Nat.Prime 6344171 := by
  apply prime_of_certificate (a:=2) (by decide) [2,5,7,90631] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_90631
  · decide +kernel
  · decide +kernel

private theorem prime_6670259 : Nat.Prime 6670259 := by
  apply prime_of_certificate (a:=2) (by decide) [2,7,131,3637] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_131
    · subst r; exact prime_3637
  · decide +kernel
  · decide +kernel

private theorem prime_7148051 : Nat.Prime 7148051 := by
  apply prime_of_certificate (a:=2) (by decide) [2,5,5,7,13,1571] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_13
    · subst r; exact prime_1571
  · decide +kernel
  · decide +kernel

private theorem prime_7632871 : Nat.Prime 7632871 := by
  apply prime_of_certificate (a:=3) (by decide) [2,3,5,7,19,1913] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_19
    · subst r; exact prime_1913
  · decide +kernel
  · decide +kernel

private theorem prime_11191573 : Nat.Prime 11191573 := by
  apply prime_of_certificate (a:=2) (by decide) [2,2,3,3,7,89,499] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_89
    · subst r; exact prime_499
  · decide +kernel
  · decide +kernel

private theorem prime_11631313 : Nat.Prime 11631313 := by
  apply prime_of_certificate (a:=5) (by decide) [2,2,2,2,3,3,7,11,1049] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_11
    · subst r; exact prime_1049
  · decide +kernel
  · decide +kernel

private theorem prime_12160471 : Nat.Prime 12160471 := by
  apply prime_of_certificate (a:=6) (by decide) [2,3,5,7,79,733] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_79
    · subst r; exact prime_733
  · decide +kernel
  · decide +kernel

private theorem prime_12247369 : Nat.Prime 12247369 := by
  apply prime_of_certificate (a:=29) (by decide) [2,2,2,3,7,72901] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_72901
  · decide +kernel
  · decide +kernel

private theorem prime_13873217 : Nat.Prime 13873217 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,2,2,2,2,7,173,179] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_173
    · subst r; exact prime_179
  · decide +kernel
  · decide +kernel

private theorem prime_14403047 : Nat.Prime 14403047 := by
  apply prime_of_certificate (a:=5) (by decide) [2,7,17,73,829] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_17
    · subst r; exact prime_73
    · subst r; exact prime_829
  · decide +kernel
  · decide +kernel

private theorem prime_23422393 : Nat.Prime 23422393 := by
  apply prime_of_certificate (a:=10) (by decide) [2,2,2,3,3,3,7,7,2213] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_2213
  · decide +kernel
  · decide +kernel

private theorem prime_28893607 : Nat.Prime 28893607 := by
  apply prime_of_certificate (a:=3) (by decide) [2,3,7,199,3457] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_199
    · subst r; exact prime_3457
  · decide +kernel
  · decide +kernel

private theorem prime_33912817 : Nat.Prime 33912817 := by
  apply prime_of_certificate (a:=5) (by decide) [2,2,2,2,3,7,100931] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_100931
  · decide +kernel
  · decide +kernel

private theorem prime_35827079 : Nat.Prime 35827079 := by
  apply prime_of_certificate (a:=7) (by decide) [2,7,2559077] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_2559077
  · decide +kernel
  · decide +kernel

private theorem prime_37010737 : Nat.Prime 37010737 := by
  apply prime_of_certificate (a:=10) (by decide) [2,2,2,2,3,3,3,7,12239] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_12239
  · decide +kernel
  · decide +kernel

private theorem prime_39332833 : Nat.Prime 39332833 := by
  apply prime_of_certificate (a:=10) (by decide) [2,2,2,2,2,3,7,11,17,313] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_11
    · subst r; exact prime_17
    · subst r; exact prime_313
  · decide +kernel
  · decide +kernel

private theorem prime_40298707 : Nat.Prime 40298707 := by
  apply prime_of_certificate (a:=19) (by decide) [2,3,3,7,319831] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_319831
  · decide +kernel
  · decide +kernel

private theorem prime_45363473 : Nat.Prime 45363473 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,2,2,7,11,36821] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_11
    · subst r; exact prime_36821
  · decide +kernel
  · decide +kernel

private theorem prime_46559143 : Nat.Prime 46559143 := by
  apply prime_of_certificate (a:=5) (by decide) [2,3,3,7,59,6263] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_59
    · subst r; exact prime_6263
  · decide +kernel
  · decide +kernel

private theorem prime_47960641 : Nat.Prime 47960641 := by
  apply prime_of_certificate (a:=43) (by decide) [2,2,2,2,2,2,3,3,3,5,7,13,61] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_13
    · subst r; exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_49674983 : Nat.Prime 49674983 := by
  apply prime_of_certificate (a:=5) (by decide) [2,7,3548213] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_3548213
  · decide +kernel
  · decide +kernel

private theorem prime_52176881 : Nat.Prime 52176881 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,2,2,5,7,23,4051] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_23
    · subst r; exact prime_4051
  · decide +kernel
  · decide +kernel

private theorem prime_58476839 : Nat.Prime 58476839 := by
  apply prime_of_certificate (a:=7) (by decide) [2,7,17,17,97,149] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_17
    · subst r; exact prime_97
    · subst r; exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_60375617 : Nat.Prime 60375617 := by
  apply prime_of_certificate (a:=3) (by decide) [2,2,2,2,2,2,7,19,41,173] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_7
    · subst r; exact prime_19
    · subst r; exact prime_41
    · subst r; exact prime_173
  · decide +kernel
  · decide +kernel

private theorem prime_65919673 : Nat.Prime 65919673 := by
  apply prime_of_certificate (a:=5) (by decide) [2,2,2,3,3,7,13,10061] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_13
    · subst r; exact prime_10061
  · decide +kernel
  · decide +kernel

private theorem prime_93293257 : Nat.Prime 93293257 := by
  apply prime_of_certificate (a:=11) (by decide) [2,2,2,3,7,7,7,7,1619] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_1619
  · decide +kernel
  · decide +kernel

private theorem prime_93629257 : Nat.Prime 93629257 := by
  apply prime_of_certificate (a:=5) (by decide) [2,2,2,3,7,109,5113] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_3
    · subst r; exact prime_7
    · subst r; exact prime_109
    · subst r; exact prime_5113
  · decide +kernel
  · decide +kernel

private theorem prime_112882841 : Nat.Prime 112882841 := by
  apply prime_of_certificate (a:=6) (by decide) [2,2,2,5,7,41,9833] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_41
    · subst r; exact prime_9833
  · decide +kernel
  · decide +kernel

private theorem prime_180036431 : Nat.Prime 180036431 := by
  apply prime_of_certificate (a:=7) (by decide) [2,5,7,2571949] (by decide)
  · intro r h
    simp at h
    rcases h with h|h|h|h
    · subst r; exact prime_2
    · subst r; exact prime_5
    · subst r; exact prime_7
    · subst r; exact prime_2571949
  · decide +kernel
  · decide +kernel

end A066023.NegativePhaseKernel

namespace A066023.NegativePhaseKernel.Half

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (127457)*n^0 + (-466746)*n^1 + (-264278)*n^2 + (-664216)*n^3 + (-289548)*n^4 + (-538958)*n^5

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (2*phase n+1)^7+2^7=cyclotomic n*((-127328)*n^0 + (339432)*n^1 + (731136)*n^2 + (929068)*n^3 + (956060)*n^4 + (836080)*n^5 + (560168)*n^6 + (178752)*n^7 + (-230328)*n^8 + (-527800)*n^9 + (-596288)*n^10 + (-481376)*n^11 + (-257376)*n^12 + (18032)*n^13 + (241488)*n^14 + (337024)*n^15 + (254688)*n^16 + (30016)*n^17 + (-149856)*n^18 + (-161952)*n^19 + (-59136)*n^20 + (46720)*n^21 + (65536)*n^22 + (12096)*n^23 + (-20160)*n^24 + (-8960)*n^25 + (2688)*n^26 + (1792)*n^27 + (-128)*n^28 + (-128)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣913397588277389340089311313 := by
  let U := (475845450858015517940575936)*n^0 + (1524406907779720030448824680)*n^1 + (5082684736537605256508950256)*n^2 + (1366364865190857374065589772)*n^3 + (9734473227680297729773084868)*n^4
  let V := (3432939245544566576561)*n^0 + (4344596249552710002866)*n^1 + (-8622908436477750106174)*n^2 + (16252106788098890968980)*n^3 + (-25229840399514832356688)*n^4 + (18061654577314554621646)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=913397588277389340089311313 by unfold cyclotomic rem U V; ring] at h

private theorem roots_from_product {p n : ℕ} (hp : p.Prime) :
    ∀ rs : List ℕ, (∀ r∈rs, r<p) →
      (p:ℤ)∣(rs.map fun r : ℕ => (n:ℤ)-(r:ℤ)).prod →
      ∃ r∈rs, Nat.ModEq p n r ∧ r<p := by
  intro rs
  induction rs with
  | nil =>
    intro _ h
    change (p:ℤ)∣1 at h
    have hBad : p∣1 := by exact_mod_cast h
    exact (hp.not_dvd_one hBad).elim
  | cons r rs ih =>
    intro hLt h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h with hOne|hRest
    · exact ⟨r,List.mem_cons_self,Nat.modEq_iff_dvd.mpr (dvd_sub_comm.mp hOne),hLt r List.mem_cons_self⟩
    · obtain ⟨s,hs,hMod,hsLt⟩ := ih (fun s hs => hLt s (List.mem_cons_of_mem _ hs)) hRest
      exact ⟨s,List.mem_cons_of_mem _ hs,hMod,hsLt⟩

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem roots_29 {n : ℕ} (hF : (29:ℤ)∣cyclotomic n)
    (hR : (29:ℤ)∣rem n) : ∃ r∈([4]:List ℕ), Nat.ModEq 29 n r ∧ r<29 := by
  let x : ℤ := n
  let A := (20)*x^0 + (17)*x^1 + (26)*x^2 + (19)*x^3
  let B := (17)*x^0 + (27)*x^1 + (3)*x^2 + (5)*x^3 + (18)*x^4
  let C := (74717)*x^0 + (-154943)*x^1 + (-576292)*x^2 + (-661729)*x^3 + (-816844)*x^4 + (-989502)*x^5 + (-810296)*x^6 + (-517948)*x^7 + (-272643)*x^8 + (-334525)*x^9
  have eq : (x-4)=cyclotomic x*A+rem x*B-29*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (29:ℤ)∣(x-4) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 29 C)
  apply roots_from_product prime_29 [4] (by decide)
  norm_num at hD ⊢
  exact hD

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem table29square :
    ∀ x : ZMod 841,
      x^6-x^5+x^4-x^3+x^2-x+1=0 → (127457)*x^0 + (-466746)*x^1 + (-264278)*x^2 + (-664216)*x^3 + (-289548)*x^4 + (-538958)*x^5=0 → x=236 := by
  decide +kernel

private theorem roots29square {n : ℕ} (hF : (841:ℤ)∣cyclotomic n) (hR : (841:ℤ)∣rem n) :
    ∃ r∈([236]:List ℕ), Nat.ModEq 841 n r ∧ r<841 := by
  have hzF := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 841).2 hF
  have hzR := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 841).2 hR
  unfold cyclotomic at hzF
  unfold rem at hzR
  push_cast at hzF hzR
  have hz := table29square (n:ZMod 841) hzF hzR
  refine ⟨236,List.mem_cons_self,?_,by decide⟩
  exact (ZMod.natCast_eq_natCast_iff n 236 841).1 hz

private def rows_29 : List Row :=
  (1,0)::([4]:List ℕ).map (fun r => (29,r)) ++ [(841,236)]

private theorem cover_29 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 841 rows_29 :=
  prime_square_certified (rs:=[4]) (ss:=[236]) prime_29 roots_29 roots29square

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem roots_43 {n : ℕ} (hF : (43:ℤ)∣cyclotomic n)
    (hR : (43:ℤ)∣rem n) : ∃ r∈([22,39]:List ℕ), Nat.ModEq 43 n r ∧ r<43 := by
  let x : ℤ := n
  let A := (30)*x^0 + (26)*x^1 + (3)*x^2
  let B := (28)*x^0 + (37)*x^1 + (13)*x^2 + (10)*x^3
  let C := (82976)*x^0 + (-194254)*x^1 + (-535173)*x^2 + (-771383)*x^3 + (-948521)*x^4 + (-862365)*x^5 + (-705761)*x^6 + (-230277)*x^7 + (-125339)*x^8
  have eq : (x-22)*(x-39)=cyclotomic x*A+rem x*B-43*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (43:ℤ)∣(x-22)*(x-39) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 43 C)
  apply roots_from_product prime_43 [22,39] (by decide)
  norm_num at hD ⊢
  exact hD

private def rows_43 : List Row := (1,0)::([22,39]:List ℕ).map (fun r => (43,r))

private theorem cover_43 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 43 rows_43 :=
  prime_certified prime_43 roots_43

private theorem prime_71 : Nat.Prime 71 := by norm_num

private theorem roots_71 {n : ℕ} (hF : (71:ℤ)∣cyclotomic n)
    (hR : (71:ℤ)∣rem n) : ∃ r∈([41]:List ℕ), Nat.ModEq 71 n r ∧ r<71 := by
  let x : ℤ := n
  let A := (37)*x^1 + (49)*x^2 + (29)*x^3
  let B := (38)*x^0 + (19)*x^1 + (37)*x^2 + (40)*x^3 + (14)*x^4
  let C := (68217)*x^0 + (-215699)*x^1 + (-199927)*x^2 + (-597645)*x^3 + (-708263)*x^4 + (-953005)*x^5 + (-721437)*x^6 + (-574963)*x^7 + (-360732)*x^8 + (-106273)*x^9
  have eq : (x-41)=cyclotomic x*A+rem x*B-71*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (71:ℤ)∣(x-41) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 71 C)
  apply roots_from_product prime_71 [41] (by decide)
  norm_num at hD ⊢
  exact hD

private def rows_71 : List Row := (1,0)::([41]:List ℕ).map (fun r => (71,r))

private theorem cover_71 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 71 rows_71 :=
  prime_certified prime_71 roots_71

private theorem prime_113 : Nat.Prime 113 := by norm_num

private theorem roots_113 {n : ℕ} (hF : (113:ℤ)∣cyclotomic n)
    (hR : (113:ℤ)∣rem n) : ∃ r∈([4,97]:List ℕ), Nat.ModEq 113 n r ∧ r<113 := by
  let x : ℤ := n
  let A := (95)*x^0 + (84)*x^1 + (92)*x^2
  let B := (55)*x^0 + (41)*x^1 + (92)*x^2 + (33)*x^3
  let C := (62034)*x^0 + (-180931)*x^1 + (-194210)*x^2 + (-761964)*x^3 + (-733399)*x^4 + (-985339)*x^5 + (-625263)*x^6 + (-523356)*x^7 + (-157394)*x^8
  have eq : (x-4)*(x-97)=cyclotomic x*A+rem x*B-113*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (113:ℤ)∣(x-4)*(x-97) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 113 C)
  apply roots_from_product prime_113 [4,97] (by decide)
  norm_num at hD ⊢
  exact hD

private def rows_113 : List Row := (1,0)::([4,97]:List ℕ).map (fun r => (113,r))

private theorem cover_113 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 113 rows_113 :=
  prime_certified prime_113 roots_113

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem roots_449 {n : ℕ} (hF : (449:ℤ)∣cyclotomic n)
    (hR : (449:ℤ)∣rem n) : ∃ r∈([424]:List ℕ), Nat.ModEq 449 n r ∧ r<449 := by
  let x : ℤ := n
  let A := (145)*x^0 + (226)*x^1 + (224)*x^2 + (413)*x^3
  let B := (276)*x^0 + (74)*x^1 + (305)*x^2 + (312)*x^3 + (301)*x^4
  let C := (78349)*x^0 + (-265902)*x^1 + (-152796)*x^2 + (-680336)*x^3 + (-705863)*x^4 + (-1326748)*x^5 + (-924228)*x^6 + (-1012583)*x^7 + (-568617)*x^8 + (-361305)*x^9
  have eq : (x-424)=cyclotomic x*A+rem x*B-449*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (449:ℤ)∣(x-424) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 449 C)
  apply roots_from_product prime_449 [424] (by decide)
  norm_num at hD ⊢
  exact hD

private def rows_449 : List Row := (1,0)::([424]:List ℕ).map (fun r => (449,r))

private theorem cover_449 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 449 rows_449 :=
  prime_certified prime_449 roots_449

private theorem prime_547 : Nat.Prime 547 := by norm_num

private theorem roots_547 {n : ℕ} (hF : (547:ℤ)∣cyclotomic n)
    (hR : (547:ℤ)∣rem n) : ∃ r∈([365]:List ℕ), Nat.ModEq 547 n r ∧ r<547 := by
  let x : ℤ := n
  let A := (271)*x^0 + (66)*x^1 + (244)*x^2 + (90)*x^3
  let B := (441)*x^0 + (31)*x^1 + (95)*x^2 + (394)*x^3 + (316)*x^4
  let C := (102759)*x^0 + (-369075)*x^1 + (-217380)*x^2 + (-539735)*x^3 + (-579541)*x^4 + (-1026279)*x^5 + (-711933)*x^6 + (-685878)*x^7 + (-555478)*x^8 + (-311354)*x^9
  have eq : (x-365)=cyclotomic x*A+rem x*B-547*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (547:ℤ)∣(x-365) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 547 C)
  apply roots_from_product prime_547 [365] (by decide)
  norm_num at hD ⊢
  exact hD

private def rows_547 : List Row := (1,0)::([365]:List ℕ).map (fun r => (547,r))

private theorem cover_547 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 547 rows_547 :=
  prime_certified prime_547 roots_547

private theorem prime_20693 : Nat.Prime 20693 := by norm_num

private theorem roots_20693 {n : ℕ} (hF : (20693:ℤ)∣cyclotomic n)
    (hR : (20693:ℤ)∣rem n) : ∃ r∈([15793]:List ℕ), Nat.ModEq 20693 n r ∧ r<20693 := by
  let x : ℤ := n
  let A := (19950)*x^0 + (15970)*x^1 + (1223)*x^2 + (1696)*x^3
  let B := (20218)*x^0 + (14955)*x^1 + (17748)*x^2 + (11940)*x^3 + (9864)*x^4
  let C := (124533)*x^0 + (-363918)*x^1 + (-486215)*x^2 + (-1166741)*x^3 + (-1198161)*x^4 + (-1680511)*x^5 + (-1147083)*x^6 + (-945945)*x^7 + (-449005)*x^8 + (-256912)*x^9
  have eq : (x-15793)=cyclotomic x*A+rem x*B-20693*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (20693:ℤ)∣(x-15793) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 20693 C)
  apply roots_from_product prime_20693 [15793] (by decide)
  norm_num at hD ⊢
  exact hD

private def rows_20693 : List Row := (1,0)::([15793]:List ℕ).map (fun r => (20693,r))

private theorem cover_20693 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 20693 rows_20693 :=
  prime_certified prime_20693 roots_20693

private theorem prime_23311 : Nat.Prime 23311 := by norm_num

private theorem roots_23311 {n : ℕ} (hF : (23311:ℤ)∣cyclotomic n)
    (hR : (23311:ℤ)∣rem n) : ∃ r∈([13071]:List ℕ), Nat.ModEq 23311 n r ∧ r<23311 := by
  let x : ℤ := n
  let A := (22702)*x^0 + (8826)*x^1 + (23181)*x^2 + (9859)*x^3
  let B := (2244)*x^0 + (18586)*x^1 + (16578)*x^2 + (20017)*x^3 + (8447)*x^4
  let C := (12271)*x^0 + (56691)*x^1 + (-306935)*x^2 + (-497139)*x^3 + (-1100007)*x^4 + (-1151174)*x^5 + (-1301752)*x^6 + (-872608)*x^7 + (-567720)*x^8 + (-195297)*x^9
  have eq : (x-13071)=cyclotomic x*A+rem x*B-23311*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (23311:ℤ)∣(x-13071) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 23311 C)
  apply roots_from_product prime_23311 [13071] (by decide)
  norm_num at hD ⊢
  exact hD

private def rows_23311 : List Row := (1,0)::([13071]:List ℕ).map (fun r => (23311,r))

private theorem cover_23311 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 23311 rows_23311 :=
  prime_certified prime_23311 roots_23311

private theorem prime_26573 : Nat.Prime 26573 := by norm_num

private theorem roots_26573 {n : ℕ} (hF : (26573:ℤ)∣cyclotomic n)
    (hR : (26573:ℤ)∣rem n) : ∃ r∈([4893]:List ℕ), Nat.ModEq 26573 n r ∧ r<26573 := by
  let x : ℤ := n
  let A := (16717)*x^0 + (20242)*x^1 + (19840)*x^2 + (25239)*x^3
  let B := (24130)*x^0 + (21800)*x^1 + (8620)*x^2 + (3484)*x^3 + (7825)*x^4
  let C := (115740)*x^0 + (-319272)*x^1 + (-581545)*x^2 + (-954656)*x^3 + (-917231)*x^4 + (-1114506)*x^5 + (-700986)*x^6 + (-408387)*x^7 + (-155927)*x^8 + (-158707)*x^9
  have eq : (x-4893)=cyclotomic x*A+rem x*B-26573*C := by
    unfold cyclotomic rem A B C
    ring
  have hD : (26573:ℤ)∣(x-4893) := by
    rw [eq]
    exact dvd_sub (dvd_add (hF.mul_right A) (hR.mul_right B)) (dvd_mul_right 26573 C)
  apply roots_from_product prime_26573 [4893] (by decide)
  norm_num at hD ⊢
  exact hD

private def rows_26573 : List Row := (1,0)::([4893]:List ℕ).map (fun r => (26573,r))

private theorem cover_26573 (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 26573 rows_26573 :=
  prime_certified prime_26573 roots_26573

private def part1 : List Row := combine rows_29 rows_43

private theorem part1_cover (n : ℕ) : Certified n (cyclotomic n) (rem n) 36163 part1 :=
  combine_certified (show Nat.Coprime 841 43 by decide) (cover_29 n) (cover_43 n)

private def part2 : List Row := combine part1 rows_71

private theorem part2_cover (n : ℕ) : Certified n (cyclotomic n) (rem n) 2567573 part2 :=
  combine_certified (show Nat.Coprime 36163 71 by decide) (part1_cover n) (cover_71 n)

private def part3 : List Row := combine part2 rows_113

private theorem part3_cover (n : ℕ) : Certified n (cyclotomic n) (rem n) 290135749 part3 :=
  combine_certified (show Nat.Coprime 2567573 113 by decide) (part2_cover n) (cover_113 n)

private def part4 : List Row := combine part3 rows_449

private theorem part4_cover (n : ℕ) : Certified n (cyclotomic n) (rem n) 130270951301 part4 :=
  combine_certified (show Nat.Coprime 290135749 449 by decide) (part3_cover n) (cover_449 n)

private def part5 : List Row := combine part4 rows_547

private theorem part5_cover (n : ℕ) : Certified n (cyclotomic n) (rem n) 71258210361647 part5 :=
  combine_certified (show Nat.Coprime 130270951301 547 by decide) (part4_cover n) (cover_547 n)

private def part6 : List Row := combine part5 rows_20693

private theorem part6_cover (n : ℕ) : Certified n (cyclotomic n) (rem n) 1474546147013561371 part6 :=
  combine_certified (show Nat.Coprime 71258210361647 20693 by decide) (part5_cover n) (cover_20693 n)

private def part7 : List Row := combine part6 rows_23311

private theorem part7_cover (n : ℕ) : Certified n (cyclotomic n) (rem n) 34373145233033129119381 part7 :=
  combine_certified (show Nat.Coprime 1474546147013561371 23311 by decide) (part6_cover n) (cover_23311 n)

private def part8 : List Row := combine part7 rows_26573

private theorem part8_cover (n : ℕ) : Certified n (cyclotomic n) (rem n) 913397588277389340089311313 part8 :=
  combine_certified (show Nat.Coprime 34373145233033129119381 26573 by decide) (part7_cover n) (cover_26573 n)

private def allRows : List Row := combine [(127,126)] part8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem table : allRows.all (safe 2)=true := by
  decide +kernel

private theorem verified_table {n T : ℕ} (hF : (T:ℤ)∣cyclotomic n)
    (hR : (T:ℤ)∣rem n) (hUN : 127∣n+1)
    (hn : 1<n) (hBelow : n<127*T) (hCut : 2*n^2<127*T) (hFifth : n^5<(127*T)^2) : False := by
  have hConst : T∣913397588277389340089311313 := by exact_mod_cast bezout hF hR
  have hshift : Covered n 127 [(127,126)] := by
    refine ⟨126,List.mem_cons_self,?_,by decide⟩
    obtain ⟨d,hd⟩ := hUN
    change n%127=126%127
    omega
  have hCop : Nat.Coprime 127 T :=
    (show Nat.Coprime 127 913397588277389340089311313 by decide).of_dvd_right hConst
  have hCert := (part8_cover n) hConst hF hR
  exact no_geometry_from_table (cover_mul hCop hshift hCert) table hn hBelow hCut hFifth

/-- An exact original-root chart cannot have negative primitive phase -1/2. -/
private theorem no_negative_half {n a b u T : ℕ} {k g t : ℤ}
    (hn : 1<n) (ha : 0<a) (hb : 0<b) (hSquare : n<a^2)
    (hu : 1<u) (hUN : u∣n+1) (hS : a*n^2+b=u*T) (hAB : a.Coprime b)
    (hF : (T:ℤ)∣cyclotomic (n:ℤ))
    (hRoot : (a:ℤ)*(n:ℤ)^2+b∣k^7+1)
    (hLinear : (a:ℤ)*(k-n)=(b:ℤ)*((n:ℤ)^3-2*n-1)-g*t)
    (hRat : (a:ℤ)= -2*g*t) : False := by
  have hUNZ : (u:ℤ)∣(n:ℤ)+1 := by exact_mod_cast hUN
  have hSZ : (a:ℤ)*(n:ℤ)^2+b=(u:ℤ)*T := by exact_mod_cast hS
  have hUSZ : (u:ℤ)∣(a:ℤ)*(n:ℤ)^2+b := ⟨T,hSZ⟩
  obtain ⟨hRootPower,hShift⟩ :=
    fixed_phase_powers hAB.isCoprime hUNZ hUSZ hRoot hLinear (p:= -1) (q:=2)
      (by linear_combination -hRat)
  have hU127 : u∣127 := by
    have hz : (u:ℤ)∣(-127:ℤ) := by norm_num at hShift ⊢; exact hShift
    exact_mod_cast (dvd_neg.mp hz : (u:ℤ)∣127)
  have hUEq : u=127 := ((Nat.dvd_prime (by decide : Nat.Prime 127)).mp hU127).resolve_left (by omega)
  subst u
  have hT : (T:ℤ)∣(a:ℤ)*(n:ℤ)^2+b :=
    ⟨((127:ℕ):ℤ),by simpa only [mul_comm] using hSZ⟩
  have hPower : (T:ℤ)∣(2*phase (n:ℤ)+1)^7+2^7 := by
    exact hT.trans (by simpa only [sub_neg_eq_add] using hRootPower)
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hPower (hF.mul_right ((-127328)*(n:ℤ)^0 + (339432)*(n:ℤ)^1 + (731136)*(n:ℤ)^2 + (929068)*(n:ℤ)^3 + (956060)*(n:ℤ)^4 + (836080)*(n:ℤ)^5 + (560168)*(n:ℤ)^6 + (178752)*(n:ℤ)^7 + (-230328)*(n:ℤ)^8 + (-527800)*(n:ℤ)^9 + (-596288)*(n:ℤ)^10 + (-481376)*(n:ℤ)^11 + (-257376)*(n:ℤ)^12 + (18032)*(n:ℤ)^13 + (241488)*(n:ℤ)^14 + (337024)*(n:ℤ)^15 + (254688)*(n:ℤ)^16 + (30016)*(n:ℤ)^17 + (-149856)*(n:ℤ)^18 + (-161952)*(n:ℤ)^19 + (-59136)*(n:ℤ)^20 + (46720)*(n:ℤ)^21 + (65536)*(n:ℤ)^22 + (12096)*(n:ℤ)^23 + (-20160)*(n:ℤ)^24 + (-8960)*(n:ℤ)^25 + (2688)*(n:ℤ)^26 + (1792)*(n:ℤ)^27 + (-128)*(n:ℤ)^28 + (-128)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have haEven : 2∣a := by
    have hz : (2:ℤ)∣(a:ℤ) := ⟨-g*t,by linear_combination hRat⟩
    exact_mod_cast hz
  have ha2 := Nat.le_of_dvd ha haEven
  have hCut : 2*n^2<127*T := by
    have h := Nat.mul_le_mul_right (n^2) ha2
    omega
  have hBelow : n<127*T := by
    have hN := Nat.mul_le_mul_left n (show 1≤n by omega)
    nlinarith only [hN,hCut]
  have hFive : n^5<(127*T)^2 := by
    have hL := Nat.mul_lt_mul_of_pos_right hSquare (show 0<n^4 by positivity)
    have hRight : (a*n^2)^2≤(127*T)^2 :=
      Nat.pow_le_pow_left (show a*n^2≤127*T by omega) 2
    apply lt_of_lt_of_le _ hRight
    nlinarith only [hL]
  exact verified_table hF hR hUN hn hBelow hCut hFive

end A066023.NegativePhaseKernel.Half

namespace A066023.NegativePhaseKernel

open A066023.FractionalFixedPhase

/-- Evaluate coefficients in ascending degree order by Horner's rule. -/
private def coeffEval (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::as => a + x * coeffEval x as

private def coeffAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => (a+b) :: coeffAdd as bs

private def coeffScale (c : ℤ) (as : List ℤ) : List ℤ := as.map (c * ·)

private def coeffMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, bs => coeffAdd (coeffScale a bs) (0 :: coeffMul as bs)

private def coeffRoots : List ℕ → List ℤ
  | [] => [1]
  | r::rs => coeffMul [-(r:ℤ),1] (coeffRoots rs)

private theorem eval_add (x : ℤ) (as bs : List ℤ) :
    coeffEval x (coeffAdd as bs) = coeffEval x as + coeffEval x bs := by
  induction as generalizing bs with
  | nil => simp [coeffAdd, coeffEval]
  | cons a as ih =>
    cases bs with
    | nil => simp [coeffAdd, coeffEval]
    | cons b bs => simp [coeffAdd, coeffEval, ih]; ring

private theorem eval_scale (x c : ℤ) (as : List ℤ) :
    coeffEval x (coeffScale c as) = c * coeffEval x as := by
  induction as with
  | nil => simp [coeffScale, coeffEval]
  | cons a as ih =>
    change c*a+x*coeffEval x (coeffScale c as)=c*(a+x*coeffEval x as)
    rw [ih]
    ring

private theorem eval_mul (x : ℤ) (as bs : List ℤ) :
    coeffEval x (coeffMul as bs) = coeffEval x as * coeffEval x bs := by
  induction as with
  | nil => simp [coeffMul, coeffEval]
  | cons a as ih => simp [coeffMul, coeffEval, eval_add, eval_scale, ih]; ring

private theorem eval_roots (x : ℤ) (rs : List ℕ) :
    coeffEval x (coeffRoots rs) = (rs.map fun r : ℕ => x-(r:ℤ)).prod := by
  induction rs with
  | nil => simp [coeffRoots, coeffEval]
  | cons r rs ih => simp [coeffRoots, coeffEval, eval_mul, ih, sub_eq_add_neg, add_comm]

private theorem eval_zero (x : ℤ) (as : List ℤ)
    (h : as.all (fun a => a == 0) = true) : coeffEval x as = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [coeffEval,h.1,ih h.2]

private def phiCoeffs : List ℤ := [1,-1,1,-1,1,-1,1]

private theorem eval_phi (x : ℤ) : coeffEval x phiCoeffs = cyclotomic x := by
  unfold phiCoeffs cyclotomic
  simp only [coeffEval]
  ring

/-- Check a concrete modular Bézout certificate by integer coefficient arithmetic. -/
private def rootCertificate (p : ℕ) (rs : List ℕ) (rem left right carry : List ℤ) : Bool :=
  (coeffAdd (coeffAdd (coeffMul phiCoeffs left) (coeffMul rem right))
    (coeffAdd (coeffScale (-(p:ℤ)) carry) (coeffScale (-1) (coeffRoots rs)))).all (fun a => a == 0)

private theorem roots_of_certificate {p n : ℕ} {rem : List ℤ} (rs : List ℕ) (left right carry : List ℤ)
    (hp : p.Prime) (hLt : ∀ r∈rs, r<p) (hCert : rootCertificate p rs rem left right carry = true)
    (hF : (p:ℤ)∣cyclotomic n) (hR : (p:ℤ)∣coeffEval n rem) :
    ∃ r∈rs, Nat.ModEq p n r ∧ r < p := by
  have h := eval_zero (n:ℤ) _ hCert
  rw [eval_add,eval_add,eval_mul,eval_mul,eval_add,eval_scale,eval_scale,eval_phi,eval_roots] at h
  apply roots_from_product hp rs hLt
  have hEq : (rs.map fun r : ℕ => (n:ℤ)-(r:ℤ)).prod =
      cyclotomic n * coeffEval n left + coeffEval n rem * coeffEval n right - (p:ℤ)*coeffEval n carry := by
    linear_combination -h
  rw [hEq]
  exact dvd_sub (dvd_add (hF.mul_right _) (hR.mul_right _)) (dvd_mul_right _ _)

private def primeRows (p : ℕ) (rs : List ℕ) : List Row :=
  (1,0)::rs.map (fun r => (p,r))

private theorem prime_covered_by_coeffs {p n : ℕ} {R : ℤ} {rem : List ℤ}
    (rs : List ℕ) (left right carry : List ℤ) (hp : p.Prime)
    (hLt : ∀ r∈rs, r<p) (hCert : rootCertificate p rs rem left right carry = true)
    (hEval : R=coeffEval n rem) : Certified n (cyclotomic n) R p (primeRows p rs) :=
  prime_certified hp (fun hF hR =>
    roots_of_certificate rs left right carry hp hLt hCert hF (hEval ▸ hR))

end A066023.NegativePhaseKernel

namespace A066023.NegativePhaseKernel.Phase1q3

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (4347379)*n^0 + (-6710991)*n^1 + (-1508955)*n^2 + (-9885414)*n^3 + (-2628423)*n^4 + (-9604056)*n^5

private def remCoeffs : List ℤ := [4347379,-6710991,-1508955,-9885414,-2628423,-9604056]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (3*phase n+1)^7+3^7=cyclotomic n*((-4345191)*n^0 + (2365821)*n^1 + (8220177)*n^2 + (11395944)*n^3 + (12521817)*n^4 + (12264777)*n^5 + (9712710)*n^6 + (4656204)*n^7 + (-1597050)*n^8 + (-6566238)*n^9 + (-8292942)*n^10 + (-7463988)*n^11 + (-5192019)*n^12 + (-1471932)*n^13 + (2796363)*n^14 + (5625693)*n^15 + (5062176)*n^16 + (1204308)*n^17 + (-2490264)*n^18 + (-3051594)*n^19 + (-1132866)*n^20 + (844182)*n^21 + (1150362)*n^22 + (204120)*n^23 + (-347004)*n^24 + (-153090)*n^25 + (45927)*n^26 + (30618)*n^27 + (-2187)*n^28 + (-2187)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣22050649988915307753527615751936167386 := by
  let U := (-48671087500878393552158547010728572283)*n^0 + (135289114438388289301698977923720997292)*n^1 + (51497314817675914985039111062202525712)*n^2 + (17866331478466024979838962597797796229)*n^3 + (246817532677309618853366521676273911176)*n^4
  let V := (16267672427408261691857591151511)*n^0 + (-17203008683618724135658855010106)*n^1 + (9559975406009804133517236543018)*n^2 + (11197965740512173097714555443330)*n^3 + (-30872356103319304291412292469305)*n^4 + (25699301698918625511280496664771)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=22050649988915307753527615751936167386 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (4347379)*x^0 + (-6710991)*x^1 + (-1508955)*x^2 + (-9885414)*x^3 + (-2628423)*x^4 + (-9604056)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [4]) :=
  prime_covered_by_coeffs [4] [1,5,22,26] [11,10,12,1,20] [1649006,-1046452,-1087581,-6897021,-2263368,-13320089,-5780902,-10882254,-2143880,-6623486]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [41]) :=
  prime_covered_by_coeffs [41] [39,9,29,26] [23,47,53,2,6] [1408307,703859,-1686076,-9088355,-8343387,-12840000,-8725656,-8078652,-492657,-811610]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_239 (n : ℕ) : Certified n (cyclotomic n) (rem n) 239 (primeRows 239 [38]) :=
  prime_covered_by_coeffs [38] [96,157,231,199] [66,53,42,67,119] [1200532,-889181,-1140935,-3025101,-2899905,-8736692,-6114214,-7346606,-4001063,-4781935]
    prime_239 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_449 (n : ℕ) : Certified n (cyclotomic n) (rem n) 449 (primeRows 449 [5]) :=
  prime_covered_by_coeffs [5] [91,437,151,208] [150,135,248,88,362] [1452354,-934860,-120662,-6610862,-2494057,-15165244,-7493441,-13789814,-4001439,-7743136]
    prime_449 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_617 (n : ℕ) : Certified n (cyclotomic n) (rem n) 617 (primeRows 617 [62]) :=
  prime_covered_by_coeffs [62] [392,246,119,156] [357,419,392,519,118] [2515421,-930749,-2668443,-7351319,-14006255,-16175177,-16795831,-10203274,-8581295,-1836756]
    prime_617 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_2423 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2423 (primeRows 2423 [1572]) :=
  prime_covered_by_coeffs [1572] [2146,1252,1562,1083] [663,1498,2289,351,2100] [1189565,851418,-454952,-9347905,-5460608,-19626622,-11160512,-18021308,-3669299,-8323779]
    prime_2423 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_4481 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4481 (primeRows 4481 [1398]) :=
  prime_covered_by_coeffs [1398] [223,4067,843,1926] [3626,2738,1176,2573,790] [3517875,-2774141,-4180685,-8186196,-11650170,-14021512,-12500375,-5772545,-5978061,-1693194]
    prime_4481 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_7043 (n : ℕ) : Certified n (cyclotomic n) (rem n) 7043 (primeRows 7043 [2808]) :=
  prime_covered_by_coeffs [2808] [3463,3130,996,4289] [473,944,6346,2697,5031] [291966,131993,2916308,-5248235,-2325541,-15276080,-8518915,-16721526,-5555266,-6860429]
    prime_7043 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_27791 (n : ℕ) : Certified n (cyclotomic n) (rem n) 27791 (primeRows 27791 [22580]) :=
  prime_covered_by_coeffs [22580] [24488,606,21638,25001] [2415,16728,21344,23593,13836] [377783,2033604,-831747,-3230786,-10870427,-14631010,-16942973,-14529018,-9461889,-4781465]
    prime_27791 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_36037 (n : ℕ) : Certified n (cyclotomic n) (rem n) 36037 (primeRows 36037 [16357]) :=
  prime_covered_by_coeffs [16357] [33555,30809,8017,3315] [10690,20485,30174,9851,26653] [1289606,480494,-622348,-8220924,-6281628,-17996111,-11478439,-16071296,-4569329,-7103169]
    prime_36037 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1056007 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1056007 (primeRows 1056007 [265606]) :=
  prime_covered_by_coeffs [265606] [478598,663581,671491,51316] [458769,374892,312608,416430,732456] [1888665,-1372147,-1751061,-5102568,-4729047,-13281690,-9132492,-10736188,-5610399,-6661460]
    prime_1056007 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 240 239 rows_2 (primeRows 239 [38])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 478 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 2 239 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_239 n)

private def merge_1 : List Row := combineWeighted 14818 199805 merge_0 (primeRows 449 [5])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 214622 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 478 449 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_449 n)

private def merge_2 : List Row := combineWeighted 77478542 54943233 merge_1 (primeRows 617 [62])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 132421774 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 214622 617 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_617 n)

private def merge_3 : List Row := combineWeighted 218760770648 102097187755 merge_2 (primeRows 2423 [1572])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 320857958402 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 132421774 2423 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_2423 n)

private def merge_4 : List Row := combineWeighted 738615020241404 699149491357959 merge_3 (primeRows 4481 [1398])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1437764511599362 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 320857958402 4481 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_4481 n)

private def merge_5 : List Row := combineWeighted 4730245243161900980 5395930212032405587 merge_4 (primeRows 7043 [2808])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 10126175455194306566 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 1437764511599362 7043 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_7043 n)

private def merge_6 : List Row := combineWeighted 103135097011154012374710 178281445064150961400997 merge_5 (primeRows 27791 [22580])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 281416542075304973775706 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 10126175455194306566 27791 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_27791 n)

private def merge_7 : List Row := combineWeighted 3504198781921697533455091112 6637209144846067806500026011 merge_6 (primeRows 36037 [16357])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 10141407926767765339955117122 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 281416542075304973775706 36037 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_36037 n)

private def merge_8 : List Row := combineWeighted 2506266423757971383993788004594104 8203131336764276189356195362057751 merge_7 (primeRows 1056007 [265606])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 10709397760522247573349983366651854 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 10141407926767765339955117122 1056007 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_1056007 n)

private def left_29 : List Row := combineWeighted 1421 639 [( 29, 28 )] ((primeRows 71 [41]))

private def chunk_29_0 : List Row := [(29,28),(2059,2029)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_29_0 :
    (combineWeighted 396247717139323160213949384566118599 21654402271775984593313666367370048788 chunk_29_0 (merge_8)).all (safe 3)=true := by
  decide +kernel

private theorem left_value_29 : left_29=chunk_29_0 := by decide +kernel

private theorem table_29 :
    (combineWeighted 396247717139323160213949384566118599 21654402271775984593313666367370048788 left_29 (merge_8)).all (safe 3)=true := by
  rw [left_value_29]
  exact table_29_0

private theorem no_u_29 {n T : ℕ} (hUN : 29∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣22050649988915307753527615751936167386) (hCop : Nat.Coprime 29 T)
    (hn : 1<n) (hBelow : n<29*T) (hCut : 3*n^2<29*T) (hFifth : n^5<(29*T)^2) : False := by
  have hDiscard : T.Coprime 29 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 29∣29^1)
  have hSmall : T∣760367240997079577707848819032281634 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 29 71 by decide)
    (show Nat.Coprime 29 10709397760522247573349983366651854 by decide) (show Nat.Coprime 71 10709397760522247573349983366651854 by decide)
    (show CRTWeights 29 71 1421 639 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 2059 10709397760522247573349983366651854 396247717139323160213949384566118599 21654402271775984593313666367370048788 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_71 n) (cover_merge_8 n) (show 0<29 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_29 hn hBelow hCut hFifth

private def left_71 : List Row := combineWeighted 639 1421 [( 71, 70 )] ((primeRows 29 [4]))

private def chunk_71_0 : List Row := [(71,70),(2059,1135)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_0 :
    (combineWeighted 396247717139323160213949384566118599 21654402271775984593313666367370048788 chunk_71_0 (merge_8)).all (safe 3)=true := by
  decide +kernel

private theorem left_value_71 : left_71=chunk_71_0 := by decide +kernel

private theorem table_71 :
    (combineWeighted 396247717139323160213949384566118599 21654402271775984593313666367370048788 left_71 (merge_8)).all (safe 3)=true := by
  rw [left_value_71]
  exact table_71_0

private theorem no_u_71 {n T : ℕ} (hUN : 71∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣22050649988915307753527615751936167386) (hCop : Nat.Coprime 71 T)
    (hn : 1<n) (hBelow : n<71*T) (hCut : 3*n^2<71*T) (hFifth : n^5<(71*T)^2) : False := by
  have hDiscard : T.Coprime 71 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 71∣71^1)
  have hSmall : T∣310572535055145179627149517632903766 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 71 29 by decide)
    (show Nat.Coprime 71 10709397760522247573349983366651854 by decide) (show Nat.Coprime 29 10709397760522247573349983366651854 by decide)
    (show CRTWeights 71 29 639 1421 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 2059 10709397760522247573349983366651854 396247717139323160213949384566118599 21654402271775984593313666367370048788 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_29 n) (cover_merge_8 n) (show 0<71 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_71 hn hBelow hCut hFifth

private def left_2059 : List Row := combineWeighted 0 1 [( 2059, 2058 )] ([(1,0)])

private def chunk_2059_0 : List Row := [(2059,2058)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2059_0 :
    (combineWeighted 396247717139323160213949384566118599 21654402271775984593313666367370048788 chunk_2059_0 (merge_8)).all (safe 3)=true := by
  decide +kernel

private theorem left_value_2059 : left_2059=chunk_2059_0 := by decide +kernel

private theorem table_2059 :
    (combineWeighted 396247717139323160213949384566118599 21654402271775984593313666367370048788 left_2059 (merge_8)).all (safe 3)=true := by
  rw [left_value_2059]
  exact table_2059_0

private theorem no_u_2059 {n T : ℕ} (hUN : 2059∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣22050649988915307753527615751936167386) (hCop : Nat.Coprime 2059 T)
    (hn : 1<n) (hBelow : n<2059*T) (hCut : 3*n^2<2059*T) (hFifth : n^5<(2059*T)^2) : False := by
  have hDiscard : T.Coprime 2059 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 2059∣2059^1)
  have hSmall : T∣10709397760522247573349983366651854 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 2059 1 by decide)
    (show Nat.Coprime 2059 10709397760522247573349983366651854 by decide) (show Nat.Coprime 1 10709397760522247573349983366651854 by decide)
    (show CRTWeights 2059 1 0 1 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 2059 10709397760522247573349983366651854 396247717139323160213949384566118599 21654402271775984593313666367370048788 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_one_block n) (cover_merge_8 n) (show 0<2059 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_2059 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣2059)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(3*phase (n:ℤ)+1)^7+3^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 3*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-4345191)*(n:ℤ)^0 + (2365821)*(n:ℤ)^1 + (8220177)*(n:ℤ)^2 + (11395944)*(n:ℤ)^3 + (12521817)*(n:ℤ)^4 + (12264777)*(n:ℤ)^5 + (9712710)*(n:ℤ)^6 + (4656204)*(n:ℤ)^7 + (-1597050)*(n:ℤ)^8 + (-6566238)*(n:ℤ)^9 + (-8292942)*(n:ℤ)^10 + (-7463988)*(n:ℤ)^11 + (-5192019)*(n:ℤ)^12 + (-1471932)*(n:ℤ)^13 + (2796363)*(n:ℤ)^14 + (5625693)*(n:ℤ)^15 + (5062176)*(n:ℤ)^16 + (1204308)*(n:ℤ)^17 + (-2490264)*(n:ℤ)^18 + (-3051594)*(n:ℤ)^19 + (-1132866)*(n:ℤ)^20 + (844182)*(n:ℤ)^21 + (1150362)*(n:ℤ)^22 + (204120)*(n:ℤ)^23 + (-347004)*(n:ℤ)^24 + (-153090)*(n:ℤ)^25 + (45927)*(n:ℤ)^26 + (30618)*(n:ℤ)^27 + (-2187)*(n:ℤ)^28 + (-2187)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣22050649988915307753527615751936167386 := by exact_mod_cast bezout hF hR
  have hUC : u∣2059 := hU
  rcases two_prime_options prime_29 prime_71 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_29 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth
  · subst u
    exact no_u_71 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth
  · subst u
    exact no_u_2059 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase1q3

namespace A066023.NegativePhaseKernel.Phase2q3

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (-1148992)*n^0 + (-9467556)*n^1 + (-8462076)*n^2 + (-12526122)*n^3 + (-7667352)*n^4 + (-8011542)*n^5

private def remCoeffs : List ℤ := [-1148992,-9467556,-8462076,-12526122,-7667352,-8011542]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (3*phase n+2)^7+3^7=cyclotomic n*((1151307)*n^0 + (10620207)*n^1 + (17938368)*n^2 + (21025494)*n^3 + (20321658)*n^4 + (16047234)*n^5 + (8920044)*n^6 + (808542)*n^7 + (-6900201)*n^8 + (-11713464)*n^9 + (-11853702)*n^10 + (-8574741)*n^11 + (-3319785)*n^12 + (2068983)*n^13 + (5270751)*n^14 + (5814504)*n^15 + (3679263)*n^16 + (-153090)*n^17 + (-2633148)*n^18 + (-2485161)*n^19 + (-887922)*n^20 + (752328)*n^21 + (1089126)*n^22 + (209223)*n^23 + (-341901)*n^24 + (-153090)*n^25 + (45927)*n^26 + (30618)*n^27 + (-2187)*n^28 + (-2187)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣4144542207441573987547773666987131258 := by
  let U := (3403785055357277473781551608542257146)*n^0 + (2367447266243954749893481180631837538)*n^1 + (30337818869160952661907014161274703684)*n^2 + (24829442341764452319996137335489234704)*n^3 + (39465417940700723195394807286412052906)*n^4
  let V := (-644701749084672925282527692486)*n^0 + (4410311058426661750393454717049)*n^1 + (-4286535560484306157249048881123)*n^2 + (4171940754128733562256840431704)*n^3 + (-6541298722896506201778679563939)*n^4 + (4926070154871649327357306157343)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=4144542207441573987547773666987131258 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (-1148992)*x^0 + (-9467556)*x^1 + (-8462076)*x^2 + (-12526122)*x^3 + (-7667352)*x^4 + (-8011542)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [27]) :=
  prime_covered_by_coeffs [27] [14,34,0,11] [8,13,10,15,25] [-213765,-2108775,-4703832,-7491311,-11152031,-15177887,-13494589,-11820435,-7252487,-4657873]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_113 (n : ℕ) : Certified n (cyclotomic n) (rem n) 113 (primeRows 113 [97]) :=
  prime_covered_by_coeffs [97] [61,32,33,9] [48,71,99,83,45] [-488066,-4743550,-10549790,-19776245,-25952609,-29180659,-24321671,-17639012,-8937954,-3190437]
    prime_113 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_2801 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2801 (primeRows 2801 [568]) :=
  prime_covered_by_coeffs [568] [2258,117,2117,432] [438,66,912,527,2432] [-179670,-1507542,-1920430,-5456934,-7028270,-15324362,-12389296,-14927080,-8164613,-6956112]
    prime_2801 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_4229 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4229 (primeRows 4229 [753]) :=
  prime_covered_by_coeffs [753] [1882,1451,3817,1124] [1561,370,2280,388,1668] [-424113,-3595172,-4571292,-10573678,-9810088,-14891858,-9321520,-9963306,-3759191,-3159908]
    prime_4229 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6763 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6763 (primeRows 6763 [416]) :=
  prime_covered_by_coeffs [416] [1169,3670,3329,3196] [3530,6664,896,3960,1399] [-599725,-6073836,-13898036,-16803404,-23247200,-20309672,-17995084,-8142111,-6277145,-1657274]
    prime_6763 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_31151 (n : ℕ) : Certified n (cyclotomic n) (rem n) 31151 (primeRows 31151 [23466]) :=
  prime_covered_by_coeffs [23466] [22126,2524,13758,1691] [14562,28517,6908,1255,2928] [-537112,-5477589,-12877540,-15747883,-17417143,-14772731,-10334449,-3262905,-1043449,-753035]
    prime_31151 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_268759 (n : ℕ) : Certified n (cyclotomic n) (rem n) 268759 (primeRows 268759 [135365]) :=
  prime_covered_by_coeffs [135365] [211799,259500,48994,95015] [114506,56897,56429,253881,27725] [-489532,-4276940,-5850857,-10201462,-16757212,-16636852,-16011554,-10217201,-8358997,-826465]
    prime_268759 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_573679 (n : ℕ) : Certified n (cyclotomic n) (rem n) 573679 (primeRows 573679 [462643]) :=
  prime_covered_by_coeffs [462643] [276612,251725,469402,533626] [465645,430370,272146,287576,388652] [-932615,-8546612,-14516077,-21582679,-25159107,-28852967,-21659467,-16130201,-9210480,-5427602]
    prime_573679 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1108423 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1108423 (primeRows 1108423 [51424]) :=
  prime_covered_by_coeffs [51424] [78866,133844,838919,232136] [333276,185730,1047325,530188,513486] [-345474,-3039193,-5216405,-14679511,-17460789,-23962857,-18498849,-17040259,-7384095,-3711412]
    prime_1108423 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 44 43 rows_2 (primeRows 43 [27])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 86 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 2 43 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_43 n)

private def merge_1 : List Row := combineWeighted 3956 5763 merge_0 (primeRows 113 [97])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 9718 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 86 113 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_113 n)

private def merge_2 : List Row := combineWeighted 15918084 11302035 merge_1 (primeRows 2801 [568])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 27220118 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 9718 2801 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_2801 n)

private def merge_3 : List Row := combineWeighted 25260269504 89853609519 merge_2 (primeRows 4229 [753])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 115113879022 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 27220118 4229 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_4229 n)

private def merge_4 : List Row := combineWeighted 337744121050548 440771042775239 merge_3 (primeRows 6763 [416])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 778515163825786 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 115113879022 6763 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_6763 n)

private def merge_5 : List Row := combineWeighted 20456264444686352936 3795261423650706751 merge_4 (primeRows 31151 [23466])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 24251525868337059686 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 778515163825786 31151 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_31151 n)

private def merge_6 : List Row := combineWeighted 998508074577041758451678 5519307766271358065697997 merge_5 (primeRows 268759 [135365])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6517815840848399824149674 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 24251525868337059686 268759 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_268759 n)

private def merge_7 : List Row := combineWeighted 2957719650418595356200880564460 781414423343473806517480266187 merge_6 (primeRows 573679 [462643])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3739134073762069162718360830646 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 6517815840848399824149674 573679 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_573679 n)

private def merge_8 : List Row := combineWeighted 3915157549418492330622490385109491096 229384658023081656925283281877640163 merge_7 (primeRows 1108423 [51424])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4144542207441573987547773666987131258 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 3739134073762069162718360830646 1108423 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_1108423 n)

private def left_1093 : List Row := combineWeighted 0 1 [( 1093, 1092 )] ([(1,0)])

private def chunk_1093_0 : List Row := [(1093,1092)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1093_0 :
    (combineWeighted 4244011220420171763248920234994822408193 285973412313468605140796383022112056802 chunk_1093_0 (merge_8)).all (safe 3)=true := by
  decide +kernel

private theorem left_value_1093 : left_1093=chunk_1093_0 := by decide +kernel

private theorem table_1093 :
    (combineWeighted 4244011220420171763248920234994822408193 285973412313468605140796383022112056802 left_1093 (merge_8)).all (safe 3)=true := by
  rw [left_value_1093]
  exact table_1093_0

private theorem no_u_1093 {n T : ℕ} (hUN : 1093∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣4144542207441573987547773666987131258) 
    (hn : 1<n) (hBelow : n<1093*T) (hCut : 3*n^2<1093*T) (hFifth : n^5<(1093*T)^2) : False := by
  have hSmall : T∣4144542207441573987547773666987131258 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 1093 1 by decide)
    (show Nat.Coprime 1093 4144542207441573987547773666987131258 by decide) (show Nat.Coprime 1 4144542207441573987547773666987131258 by decide)
    (show CRTWeights 1093 1 0 1 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 1093 4144542207441573987547773666987131258 4244011220420171763248920234994822408193 285973412313468605140796383022112056802 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_one_block n) (cover_merge_8 n) (show 0<1093 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_1093 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣1093)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(3*phase (n:ℤ)+2)^7+3^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 3*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((1151307)*(n:ℤ)^0 + (10620207)*(n:ℤ)^1 + (17938368)*(n:ℤ)^2 + (21025494)*(n:ℤ)^3 + (20321658)*(n:ℤ)^4 + (16047234)*(n:ℤ)^5 + (8920044)*(n:ℤ)^6 + (808542)*(n:ℤ)^7 + (-6900201)*(n:ℤ)^8 + (-11713464)*(n:ℤ)^9 + (-11853702)*(n:ℤ)^10 + (-8574741)*(n:ℤ)^11 + (-3319785)*(n:ℤ)^12 + (2068983)*(n:ℤ)^13 + (5270751)*(n:ℤ)^14 + (5814504)*(n:ℤ)^15 + (3679263)*(n:ℤ)^16 + (-153090)*(n:ℤ)^17 + (-2633148)*(n:ℤ)^18 + (-2485161)*(n:ℤ)^19 + (-887922)*(n:ℤ)^20 + (752328)*(n:ℤ)^21 + (1089126)*(n:ℤ)^22 + (209223)*(n:ℤ)^23 + (-341901)*(n:ℤ)^24 + (-153090)*(n:ℤ)^25 + (45927)*(n:ℤ)^26 + (30618)*(n:ℤ)^27 + (-2187)*(n:ℤ)^28 + (-2187)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣4144542207441573987547773666987131258 := by exact_mod_cast bezout hF hR
  have hUC : u∣1093 := hU
  have hOnly : u=1093 := ((Nat.dvd_prime prime_1093).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_1093 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase2q3

namespace A066023.NegativePhaseKernel.Phase1q4

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (38039681)*n^0 + (-46371332)*n^1 + (-2306612)*n^2 + (-68102104)*n^3 + (-12004944)*n^4 + (-71847804)*n^5

private def remCoeffs : List ℤ := [38039681,-46371332,-2306612,-68102104,-12004944,-71847804]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (4*phase n+1)^7+4^7=cyclotomic n*((-38023296)*n^0 + (8348064)*n^1 + (48678336)*n^2 + (70412048)*n^3 + (80127376)*n^4 + (83948928)*n^5 + (72218048)*n^6 + (39217024)*n^7 + (-5066432)*n^8 + (-40902848)*n^9 + (-54462464)*n^10 + (-51853312)*n^11 + (-41036800)*n^12 + (-17753344)*n^13 + (15443712)*n^14 + (41433088)*n^15 + (40692736)*n^16 + (11683840)*n^17 + (-18400256)*n^18 + (-23933952)*n^19 + (-8945664)*n^20 + (6496256)*n^21 + (8732672)*n^22 + (1519616)*n^23 + (-2609152)*n^24 + (-1146880)*n^25 + (344064)*n^26 + (229376)*n^27 + (-16384)*n^28 + (-16384)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣475842923960208560473008403792626945024881 := by
  let U := (-1959683741146153163917652021496381655854208)*n^0 + (4412332181190967640204044156125115982535456)*n^1 + (-457947661622149569073380051150415422720192)*n^2 + (939570533196258692763289154105097152900688)*n^3 + (5016278589407672530960009700376382957183632)*n^4
  let V := (64025948721976972530097201006733169)*n^0 + (-89460460973249247662557393093478876)*n^1 + (74376172316723243279721403278545892)*n^2 + (-4381232639969612902832687910036856)*n^3 + (-68406693056220570801483407848434624)*n^4 + (69818119832969042880698339790265308)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=475842923960208560473008403792626945024881 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [6,9]) :=
  prime_covered_by_coeffs [6,9] [25,4,6] [0,16,2,17] [-1,20987410,-22960756,17828486,-64915845,-12672267,-80390017,-11992402,-42117678]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_197 (n : ℕ) : Certified n (cyclotomic n) (rem n) 197 (primeRows 197 [33]) :=
  prime_covered_by_coeffs [33] [44,61,65,39] [66,156,6,18,80] [12744259,14587220,-36334650,-22579107,-46810171,-54693221,-64419563,-30940833,-11439878,-29176773]
    prime_197 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_379 (n : ℕ) : Certified n (cyclotomic n) (rem n) 379 (primeRows 379 [184]) :=
  prime_covered_by_coeffs [184] [271,350,212,38] [103,372,203,85,334] [10337962,24734866,-25766916,-37078058,-48219113,-109168805,-94257187,-101191628,-26693178,-63317062]
    prime_379 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_547 (n : ℕ) : Certified n (cyclotomic n) (rem n) 547 (primeRows 547 [538]) :=
  prime_covered_by_coeffs [538] [70,129,274,180] [478,422,246,275,396] [33241258,-11175048,-20682817,-63021264,-59841463,-137403693,-96735807,-87649639,-44811890,-52014132]
    prime_547 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1877 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1877 (primeRows 1877 [1702]) :=
  prime_covered_by_coeffs [1702] [753,1473,90,1471] [1598,591,635,93,203] [32385409,-27501298,-3695379,-72508510,-30627290,-93116911,-30307369,-32266670,-4858205,-7770433]
    prime_1877 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_5741 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5741 (primeRows 5741 [5527]) :=
  prime_covered_by_coeffs [5527] [3566,1761,2014,4740] [1818,3939,2763,153,5183] [12046011,11415297,-14239062,-44452062,-18531178,-105690371,-58971077,-96381369,-12752890,-64864512]
    prime_5741 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1063441 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1063441 (primeRows 1063441 [544014]) :=
  prime_covered_by_coeffs [544014] [480377,653043,898905,918065] [943442,76285,408623,792250,291624] [33747273,-38410034,9243858,-50061828,-40536406,-105204262,-61134526,-55226185,-56817776,-19702591]
    prime_1063441 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1839601 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1839601 (primeRows 1839601 [1022626]) :=
  prime_covered_by_coeffs [1022626] [1106093,1017555,559299,657207] [1371705,981275,326249,626545,1701377] [28364424,-14285924,-19708954,-47278973,-26299481,-115727650,-65781930,-79815821,-35573376,-66449301]
    prime_1839601 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_3252481 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3252481 (primeRows 3252481 [94829]) :=
  prime_covered_by_coeffs [94829] [3021216,2345493,8360,1125022] [2121776,1630069,1726731,3069821,748218] [24815421,-11186007,-4549846,-34297864,-78203545,-101886713,-107189959,-65141065,-70574498,-16528250]
    prime_3252481 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_5859617 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5859617 (primeRows 5859617 [1832713]) :=
  prime_covered_by_coeffs [1832713] [4046737,756991,3932804,2526916] [5758730,2688957,2105379,2927365,43792] [37384740,-28116670,-9878755,-65645453,-66760870,-102088006,-71324002,-32321573,-35983660,-536956]
    prime_5859617 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 34869 39795 (primeRows 197 [33]) (primeRows 379 [184])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 74663 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 197 379 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_197 n) (cover_379 n)

private def merge_1 : List Row := combineWeighted 8138267 32702395 merge_0 (primeRows 547 [538])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 40840661 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 74663 547 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_547 n)

private def merge_2 : List Row := combineWeighted 6166939811 70490980887 merge_1 (primeRows 1877 [1702])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 76657920697 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 40840661 1877 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_1877 n)

private def merge_3 : List Row := combineWeighted 246531872961552 193561249759926 merge_2 (primeRows 5741 [5527])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 440093122721477 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 76657920697 5741 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_5741 n)

private def merge_4 : List Row := combineWeighted 315511561541481290840 152501508978568931518 merge_3 (primeRows 1063441 [544014])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 468013070520050222357 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 440093122721477 1063441 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_1063441 n)

private def merge_5 : List Row := combineWeighted 647511995508887164338469638 213445317032867744759689920 merge_4 (primeRows 1839601 [1022626])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 860957312541754909098159557 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 468013070520050222357 1839601 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_1839601 n)

private def merge_6 : List Row := combineWeighted 2601009725328581877964449598387319 199237575524537670534041495723599 merge_5 (primeRows 3252481 [94829])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2800247300853119548498491094110917 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 860957312541754909098159557 3252481 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_3252481 n)

private def merge_7 : List Row := combineWeighted 13870162528607264922666338099421441197064 2538214159675788886747744789979487941726 merge_6 (primeRows 5859617 [1832713])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 16408376688283053809414082889400929138789 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 2800247300853119548498491094110917 5859617 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_5859617 n)

private def left_14197 : List Row := combineWeighted 283940 127774 [( 14197, 14196 )] ((primeRows 29 [6,9]))

private def chunk_14197_0 : List Row := [(14197,14196),(411713,340727),(411713,369121)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_14197_0 :
    (combineWeighted 6645458192261389925027941226538933904926100157 110083799201691008007359082104990833592135401 chunk_14197_0 (merge_7)).all (safe 4)=true := by
  decide +kernel

private theorem left_value_14197 : left_14197=chunk_14197_0 := by decide +kernel

private theorem table_14197 :
    (combineWeighted 6645458192261389925027941226538933904926100157 110083799201691008007359082104990833592135401 left_14197 (merge_7)).all (safe 4)=true := by
  rw [left_value_14197]
  exact table_14197_0

private theorem no_u_14197 {n T : ℕ} (hUN : 14197∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣475842923960208560473008403792626945024881) 
    (hn : 1<n) (hBelow : n<14197*T) (hCut : 4*n^2<14197*T) (hFifth : n^5<(14197*T)^2) : False := by
  have hSmall : T∣475842923960208560473008403792626945024881 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 14197 29 by decide)
    (show Nat.Coprime 14197 16408376688283053809414082889400929138789 by decide) (show Nat.Coprime 29 16408376688283053809414082889400929138789 by decide)
    (show CRTWeights 14197 29 283940 127774 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 411713 16408376688283053809414082889400929138789 6645458192261389925027941226538933904926100157 110083799201691008007359082104990833592135401 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_29 n) (cover_merge_7 n) (show 0<14197 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_14197 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣14197)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(4*phase (n:ℤ)+1)^7+4^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 4*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-38023296)*(n:ℤ)^0 + (8348064)*(n:ℤ)^1 + (48678336)*(n:ℤ)^2 + (70412048)*(n:ℤ)^3 + (80127376)*(n:ℤ)^4 + (83948928)*(n:ℤ)^5 + (72218048)*(n:ℤ)^6 + (39217024)*(n:ℤ)^7 + (-5066432)*(n:ℤ)^8 + (-40902848)*(n:ℤ)^9 + (-54462464)*(n:ℤ)^10 + (-51853312)*(n:ℤ)^11 + (-41036800)*(n:ℤ)^12 + (-17753344)*(n:ℤ)^13 + (15443712)*(n:ℤ)^14 + (41433088)*(n:ℤ)^15 + (40692736)*(n:ℤ)^16 + (11683840)*(n:ℤ)^17 + (-18400256)*(n:ℤ)^18 + (-23933952)*(n:ℤ)^19 + (-8945664)*(n:ℤ)^20 + (6496256)*(n:ℤ)^21 + (8732672)*(n:ℤ)^22 + (1519616)*(n:ℤ)^23 + (-2609152)*(n:ℤ)^24 + (-1146880)*(n:ℤ)^25 + (344064)*(n:ℤ)^26 + (229376)*(n:ℤ)^27 + (-16384)*(n:ℤ)^28 + (-16384)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣475842923960208560473008403792626945024881 := by exact_mod_cast bezout hF hR
  have hUC : u∣14197 := hU
  have hOnly : u=14197 := ((Nat.dvd_prime prime_14197).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_14197 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase1q4

namespace A066023.NegativePhaseKernel.Phase3q4

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (-24968437)*n^0 + (-76950692)*n^1 + (-81197620)*n^2 + (-97052088)*n^3 + (-68861296)*n^4 + (-52560732)*n^5

private def remCoeffs : List ℤ := [-24968437,-76950692,-81197620,-97052088,-68861296,-52560732]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (4*phase n+3)^7+4^7=cyclotomic n*((24987008)*n^0 + (101958112)*n^1 + (158270784)*n^2 + (178737328)*n^3 + (167493424)*n^4 + (125716864)*n^5 + (62623680)*n^6 + (-4289152)*n^7 + (-64460480)*n^8 + (-98325696)*n^9 + (-94316544)*n^10 + (-64454656)*n^11 + (-20077568)*n^12 + (22046976)*n^13 + (43259136)*n^14 + (43554816)*n^15 + (25152512)*n^16 + (-3569664)*n^17 + (-20005888)*n^18 + (-17568768)*n^19 + (-6193152)*n^20 + (5464064)*n^21 + (8044544)*n^22 + (1576960)*n^23 + (-2551808)*n^24 + (-1146880)*n^25 + (344064)*n^26 + (229376)*n^27 + (-16384)*n^28 + (-16384)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣354387803658974622756984878945431233926251 := by
  let U := (31461807890873171436433996827604578608512)*n^0 + (692534700659213748161315264253606159543392)*n^1 + (3324493221148995015116228339864736910653632)*n^2 + (3527863497209044672221574830623487787239024)*n^3 + (3198592845040985988995698453668198258642096)*n^4
  let V := (-12933368467081117305041996906647647)*n^0 + (66335932289282335673676250477929292)*n^1 + (-55711009368937687327568899764775156)*n^2 + (40864972205482189920415755736364760)*n^3 + (-73463511905743817183155641367890880)*n^4 + (60855180727714864948907074841883828)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=354387803658974622756984878945431233926251 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [5]) :=
  prime_covered_by_coeffs [5] [14,11,7,23] [25,28,14,4,23] [-21524514,-90444260,-156348896,-202655827,-222683944,-230880007,-161776285,-111844601,-61863888,-41686097]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [23,39]) :=
  prime_covered_by_coeffs [23,39] [16,38] [52,7,26,16] [-18286755,-58819929,-76198739,-112891618,-107077482,-99122582,-52269750,-34765630,-11844672]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_113 (n : ℕ) : Certified n (cyclotomic n) (rem n) 113 (primeRows 113 [64]) :=
  prime_covered_by_coeffs [64] [79,56,101,21] [65,41,79,71,37] [-14362374,-53323017,-92082567,-154773026,-188115602,-199283915,-154779137,-111790948,-55572388,-17210151]
    prime_113 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_197 (n : ℕ) : Certified n (cyclotomic n) (rem n) 197 (primeRows 197 [83]) :=
  prime_covered_by_coeffs [83] [78,123,59,122] [89,37,177,173,100] [-11280156,-39454029,-73569427,-150161217,-202542512,-234244924,-198187664,-156961738,-81112367,-26680574]
    prime_197 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_239 (n : ℕ) : Certified n (cyclotomic n) (rem n) 239 (primeRows 239 [139]) :=
  prime_covered_by_coeffs [139] [179,96,14,168] [204,135,235,164,57] [-21311970,-79785273,-137323182,-221500171,-252193688,-253257339,-183359457,-122079470,-52489766,-12535404]
    prime_239 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_281 (n : ℕ) : Certified n (cyclotomic n) (rem n) 281 (primeRows 281 [116]) :=
  prime_covered_by_coeffs [116] [59,143,134,277] [55,108,1,64,152] [-4887060,-24657933,-45556983,-56164193,-82100503,-97217313,-86472571,-68368686,-49219943,-28431427]
    prime_281 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_953 (n : ℕ) : Certified n (cyclotomic n) (rem n) 953 (primeRows 953 [522]) :=
  prime_covered_by_coeffs [522] [445,221,442,36] [111,629,697,235,705] [-2908180,-25442470,-78507787,-127332949,-168908991,-199501554,-169054130,-127218213,-63902398,-38882808]
    prime_953 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_3361 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3361 (primeRows 3361 [735]) :=
  prime_covered_by_coeffs [735] [1016,2978,2568,2405] [2789,1858,1606,2414,3270] [-20719122,-77657493,-121848812,-180124983,-229153845,-261244165,-210666183,-168998521,-104748005,-51137635]
    prime_3361 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_22639 (n : ℕ) : Certified n (cyclotomic n) (rem n) 22639 (primeRows 22639 [6033]) :=
  prime_covered_by_coeffs [6033] [17493,9662,16557,10446] [16294,3543,10635,22608,12217] [-17970568,-59291389,-82212537,-143641810,-193213429,-216810438,-181311342,-145831747,-89649343,-28364082]
    prime_22639 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_187433 (n : ℕ) : Certified n (cyclotomic n) (rem n) 187433 (primeRows 187433 [129465]) :=
  prime_covered_by_coeffs [129465] [158296,83335,109667,132094] [36729,25382,77695,14791,148572] [-4892764,-18460308,-36681867,-63881901,-86158894,-127258886,-107683626,-104151650,-58731847,-41663170]
    prime_187433 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1345037 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1345037 (primeRows 1345037 [544801]) :=
  prime_covered_by_coeffs [544801] [359082,343423,692513,62785] [519014,765250,416360,377528,373349] [-9634655,-43898854,-82841644,-114475175,-135453158,-133653059,-100999541,-62537725,-33867056,-14589559]
    prime_1345037 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6297593 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6297593 (primeRows 6297593 [1196961]) :=
  prime_covered_by_coeffs [1196961] [1196739,2411164,6047175,1968287] [4769543,2964908,4596777,380919,387487] [-18910087,-70034496,-115949315,-169409758,-163303932,-152714219,-85875629,-48502176,-7416204,-3234029]
    prime_6297593 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 1421 639 (primeRows 29 [5]) (primeRows 71 [23,39])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2059 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 29 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_71 n)

private def merge_1 : List Row := combineWeighted 214136 18532 merge_0 (primeRows 113 [64])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 232667 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 2059 113 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_113 n)

private def merge_2 : List Row := combineWeighted 32505 14579 (primeRows 197 [83]) (primeRows 239 [139])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 47083 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 197 239 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_197 n) (cover_239 n)

private def merge_3 : List Row := combineWeighted 12806576 423748 merge_2 (primeRows 281 [116])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 13230323 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 47083 281 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_281 n)

private def merge_4 : List Row := combineWeighted 2937131706 9671366114 merge_3 (primeRows 953 [522])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 12608497819 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 13230323 953 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_953 n)

private def merge_5 : List Row := combineWeighted 18660576772120 23716584397540 merge_4 (primeRows 3361 [735])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 42377161169659 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 12608497819 3361 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_3361 n)

private def merge_6 : List Row := combineWeighted 28265566500162553 931110985219747549 merge_5 (primeRows 22639 [6033])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 959376551719910101 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 42377161169659 22639 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_22639 n)

private def merge_7 : List Row := combineWeighted 121990484810496888802756 57828340408021021157978 merge_6 (primeRows 187433 [129465])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 179818825218517909960733 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 959376551719910101 187433 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_187433 n)

private def merge_8 : List Row := combineWeighted 207813019928536778183419913440 34049953286902895876434518682 merge_7 (primeRows 1345037 [544801])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 241862973215439674059854432121 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 179818825218517909960733 1345037 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_1345037 n)

private def merge_9 : List Row := combineWeighted 94483528623638293231808074053636529 1428671038457102090049812778690548225 merge_8 (primeRows 6297593 [1196961])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1523154567080740383281620852744184753 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 241862973215439674059854432121 6297593 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_6297593 n)

private def left_43 : List Row := combineWeighted 8376013 1628669 [( 43, 42 )] (merge_1)

private def chunk_43_0 : List Row := [(43,42),(4859,4471),(3053,2579)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_43_0 :
    (combineWeighted 14566170829723853203783465274129077862499481 672504727612055574766884520524465196329313 chunk_43_0 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_43_3 : List Row := [(344989,130805),(3053,1246),(344989,266857)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_43_3 :
    (combineWeighted 14566170829723853203783465274129077862499481 672504727612055574766884520524465196329313 chunk_43_3 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_43_6 : List Row := [(1247,730),(140911,4471),(88537,60586)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_43_6 :
    (combineWeighted 14566170829723853203783465274129077862499481 672504727612055574766884520524465196329313 chunk_43_6 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_43_9 : List Row := [(10004681,9445508),(88537,25670),(10004681,2681780)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_43_9 :
    (combineWeighted 14566170829723853203783465274129077862499481 672504727612055574766884520524465196329313 chunk_43_9 (merge_9)).all (safe 4)=true := by
  decide +kernel

private theorem left_value_43 : left_43=chunk_43_0 ++ chunk_43_3 ++ chunk_43_6 ++ chunk_43_9 := by decide +kernel

private theorem table_43 :
    (combineWeighted 14566170829723853203783465274129077862499481 672504727612055574766884520524465196329313 left_43 (merge_9)).all (safe 4)=true := by
  rw [left_value_43]
  simp only [weighted_append,List.all_append,table_43_0,table_43_3,table_43_6,table_43_9,Bool.true_and]

private theorem no_u_43 {n T : ℕ} (hUN : 43∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣354387803658974622756984878945431233926251) 
    (hn : 1<n) (hBelow : n<43*T) (hCut : 4*n^2<43*T) (hFifth : n^5<(43*T)^2) : False := by
  have hSmall : T∣354387803658974622756984878945431233926251 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 43 232667 by decide)
    (show Nat.Coprime 43 1523154567080740383281620852744184753 by decide) (show Nat.Coprime 232667 1523154567080740383281620852744184753 by decide)
    (show CRTWeights 43 232667 8376013 1628669 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 10004681 1523154567080740383281620852744184753 14566170829723853203783465274129077862499481 672504727612055574766884520524465196329313 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_1 n) (cover_merge_9 n) (show 0<43 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_43 hn hBelow hCut hFifth

private def left_127 : List Row := combineWeighted 9772015 19776695 [( 127, 126 )] (merge_1)

private def chunk_127_0 : List Row := [(127,126),(14351,5714),(9017,5206)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_127_0 :
    (combineWeighted 37601378067557203682987482405582108067705796 7405872997132573407149597220487658640928082 chunk_127_0 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_127_3 : List Row := [(1018921,780668),(9017,2666),(1018921,579754)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_127_3 :
    (combineWeighted 37601378067557203682987482405582108067705796 7405872997132573407149597220487658640928082 chunk_127_3 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_127_6 : List Row := [(3683,2412),(416179,407542),(261493,50291)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_127_6 :
    (combineWeighted 37601378067557203682987482405582108067705796 7405872997132573407149597220487658640928082 chunk_127_6 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_127_9 : List Row := [(29548709,28291535),(261493,101853),(29548709,8731122)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_127_9 :
    (combineWeighted 37601378067557203682987482405582108067705796 7405872997132573407149597220487658640928082 chunk_127_9 (merge_9)).all (safe 4)=true := by
  decide +kernel

private theorem left_value_127 : left_127=chunk_127_0 ++ chunk_127_3 ++ chunk_127_6 ++ chunk_127_9 := by decide +kernel

private theorem table_127 :
    (combineWeighted 37601378067557203682987482405582108067705796 7405872997132573407149597220487658640928082 left_127 (merge_9)).all (safe 4)=true := by
  rw [left_value_127]
  simp only [weighted_append,List.all_append,table_127_0,table_127_3,table_127_6,table_127_9,Bool.true_and]

private theorem no_u_127 {n T : ℕ} (hUN : 127∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣354387803658974622756984878945431233926251) 
    (hn : 1<n) (hBelow : n<127*T) (hCut : 4*n^2<127*T) (hFifth : n^5<(127*T)^2) : False := by
  have hSmall : T∣354387803658974622756984878945431233926251 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 127 232667 by decide)
    (show Nat.Coprime 127 1523154567080740383281620852744184753 by decide) (show Nat.Coprime 232667 1523154567080740383281620852744184753 by decide)
    (show CRTWeights 127 232667 9772015 19776695 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 29548709 1523154567080740383281620852744184753 37601378067557203682987482405582108067705796 7405872997132573407149597220487658640928082 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_1 n) (cover_merge_9 n) (show 0<127 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_127 hn hBelow hCut hFifth

private def left_5461 : List Row := combineWeighted 98418142 1172176346 [( 5461, 5460 )] (merge_1)

private def chunk_5461_0 : List Row := [(5461,5460),(617093,393191),(387731,365886)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_5461_0 :
    (combineWeighted 532681139779144751674495358292349541862678443 1402630656002515663201399065628650426608578269 chunk_5461_0 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_5461_3 : List Row := [(43813603,20140167),(387731,92836),(43813603,42355515)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_5461_3 :
    (combineWeighted 532681139779144751674495358292349541862678443 1402630656002515663201399065628650426608578269 chunk_5461_3 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_5461_6 : List Row := [(158369,109219),(17895697,17054702),(11244199,5018658)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_5461_6 :
    (combineWeighted 532681139779144751674495358292349541862678443 1402630656002515663201399065628650426608578269 chunk_5461_6 (merge_9)).all (safe 4)=true := by
  decide +kernel

private def chunk_5461_9 : List Row := [(1270594487,589717006),(11244199,10561573),(1270594487,392864339)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_5461_9 :
    (combineWeighted 532681139779144751674495358292349541862678443 1402630656002515663201399065628650426608578269 chunk_5461_9 (merge_9)).all (safe 4)=true := by
  decide +kernel

private theorem left_value_5461 : left_5461=chunk_5461_0 ++ chunk_5461_3 ++ chunk_5461_6 ++ chunk_5461_9 := by decide +kernel

private theorem table_5461 :
    (combineWeighted 532681139779144751674495358292349541862678443 1402630656002515663201399065628650426608578269 left_5461 (merge_9)).all (safe 4)=true := by
  rw [left_value_5461]
  simp only [weighted_append,List.all_append,table_5461_0,table_5461_3,table_5461_6,table_5461_9,Bool.true_and]

private theorem no_u_5461 {n T : ℕ} (hUN : 5461∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣354387803658974622756984878945431233926251) 
    (hn : 1<n) (hBelow : n<5461*T) (hCut : 4*n^2<5461*T) (hFifth : n^5<(5461*T)^2) : False := by
  have hSmall : T∣354387803658974622756984878945431233926251 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 5461 232667 by decide)
    (show Nat.Coprime 5461 1523154567080740383281620852744184753 by decide) (show Nat.Coprime 232667 1523154567080740383281620852744184753 by decide)
    (show CRTWeights 5461 232667 98418142 1172176346 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 1270594487 1523154567080740383281620852744184753 532681139779144751674495358292349541862678443 1402630656002515663201399065628650426608578269 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_1 n) (cover_merge_9 n) (show 0<5461 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_5461 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣5461)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(4*phase (n:ℤ)+3)^7+4^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 4*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((24987008)*(n:ℤ)^0 + (101958112)*(n:ℤ)^1 + (158270784)*(n:ℤ)^2 + (178737328)*(n:ℤ)^3 + (167493424)*(n:ℤ)^4 + (125716864)*(n:ℤ)^5 + (62623680)*(n:ℤ)^6 + (-4289152)*(n:ℤ)^7 + (-64460480)*(n:ℤ)^8 + (-98325696)*(n:ℤ)^9 + (-94316544)*(n:ℤ)^10 + (-64454656)*(n:ℤ)^11 + (-20077568)*(n:ℤ)^12 + (22046976)*(n:ℤ)^13 + (43259136)*(n:ℤ)^14 + (43554816)*(n:ℤ)^15 + (25152512)*(n:ℤ)^16 + (-3569664)*(n:ℤ)^17 + (-20005888)*(n:ℤ)^18 + (-17568768)*(n:ℤ)^19 + (-6193152)*(n:ℤ)^20 + (5464064)*(n:ℤ)^21 + (8044544)*(n:ℤ)^22 + (1576960)*(n:ℤ)^23 + (-2551808)*(n:ℤ)^24 + (-1146880)*(n:ℤ)^25 + (344064)*(n:ℤ)^26 + (229376)*(n:ℤ)^27 + (-16384)*(n:ℤ)^28 + (-16384)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣354387803658974622756984878945431233926251 := by exact_mod_cast bezout hF hR
  have hUC : u∣5461 := hU
  rcases two_prime_options prime_43 prime_127 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_43 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_127 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_5461 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase3q4

namespace A066023.NegativePhaseKernel.Phase1q5

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (193585001)*n^0 + (-211396815)*n^1 + (11702635)*n^2 + (-307276480)*n^3 + (-36617175)*n^4 + (-340577510)*n^5

private def remCoeffs : List ℤ := [193585001,-211396815,11702635,-307276480,-36617175,-340577510]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (5*phase n+1)^7+5^7=cyclotomic n*((-193506875)*n^0 + (17889975)*n^1 + (199694775)*n^2 + (295579900)*n^3 + (343936775)*n^4 + (377426875)*n^5 + (341573750)*n^6 + (197032500)*n^7 + (-7376250)*n^8 + (-172926250)*n^9 + (-236993750)*n^10 + (-233712500)*n^11 + (-200484375)*n^12 + (-103993750)*n^13 + (57084375)*n^14 + (195203125)*n^15 + (202125000)*n^16 + (63437500)*n^17 + (-87018750)*n^18 + (-117206250)*n^19 + (-43968750)*n^20 + (31468750)*n^21 + (41968750)*n^22 + (7218750)*n^23 + (-12468750)*n^24 + (-5468750)*n^25 + (1640625)*n^26 + (1093750)*n^27 + (-78125)*n^28 + (-78125)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣67301177816349265370825629335435741906014026 := by
  let U := (-353908292419516783514629574368533525905303500)*n^0 + (761752530114462657612427419341404220725679775)*n^1 + (-240873747022050537296963196957916630379845400)*n^2 + (216065212430780715209865042260144369929105725)*n^3 + (650553104251290192533714088844412040854004850)*n^4
  let V := (2175837322416657935629296009890607526)*n^0 + (-3387120589042793922813001388092328585)*n^1 + (3177131657053533701712111002462690890)*n^2 + (-995647381847795243773300023302734095)*n^3 + (-1481108010582746583761842533815419775)*n^4 + (1910146986074594862513717035644579235)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=67301177816349265370825629335435741906014026 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (193585001)*x^0 + (-211396815)*x^1 + (11702635)*x^2 + (-307276480)*x^3 + (-36617175)*x^4 + (-340577510)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem roots_13 {n : ℕ} (hF : (13:ℤ)∣cyclotomic n)
    (hR : (13:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 13 n r ∧ r < 13 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 13, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (193585001)*x^0 + (-211396815)*x^1 + (11702635)*x^2 + (-307276480)*x^3 + (-36617175)*x^4 + (-340577510)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 13)))=true := by decide
  have hh := hTable (n:ZMod 13) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 13).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 13 by decide) r hr⟩

private def rows_13 : List Row := (1,0)::([]:List ℕ).map (fun r => (13,r))

private theorem cover_13 (n : ℕ) : Certified n (cyclotomic n) (rem n) 13 rows_13 :=
  prime_certified prime_13 roots_13

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [8,32]) :=
  prime_covered_by_coeffs [8,32] [25,22,41] [7,8,22,38] [31513832,1602380,61618930,15074088,-243957047,-209124708,-353644282,-206608323,-300975473]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [39]) :=
  prime_covered_by_coeffs [39] [49,62,29,42] [67,52,50,49,55] [182678805,-57706571,-7455039,-296664265,-247293871,-720281774,-478222421,-503145400,-263411868,-263827648]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_211 (n : ℕ) : Certified n (cyclotomic n) (rem n) 211 (primeRows 211 [63]) :=
  prime_covered_by_coeffs [63] [173,194,144,95] [65,25,142,9,39] [59635191,-42185630,108838015,-227281934,-13047443,-354622653,-75939157,-287560870,-21295106,-62950345]
    prime_211 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_379 (n : ℕ) : Certified n (cyclotomic n) (rem n) 379 (primeRows 379 [184]) :=
  prime_covered_by_coeffs [184] [173,128,323,163] [281,185,243,168,360] [143528722,-62240844,29607349,-271838653,-79461475,-663011750,-314813490,-526468478,-185749880,-323503703]
    prime_379 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_617 (n : ℕ) : Certified n (cyclotomic n) (rem n) 617 (primeRows 617 [166]) :=
  prime_covered_by_coeffs [166] [193,569,440,132] [487,343,433,0,69] [152797238,-59239211,27572741,-384383246,-169860277,-528457106,-213720974,-273374617,-4094951,-38087274]
    prime_617 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1303 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1303 (primeRows 1303 [1251]) :=
  prime_covered_by_coeffs [1251] [250,167,689,811] [39,462,179,874,1068] [5794180,62311431,-48010138,95760626,-91563367,-230810317,-322304308,-323206497,-258458854,-279153323]
    prime_1303 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_18341 (n : ℕ) : Certified n (cyclotomic n) (rem n) 18341 (primeRows 18341 [14080]) :=
  prime_covered_by_coeffs [14080] [13424,7179,12238,2494] [7198,10099,15520,1548,7472] [75973222,23629063,52002528,-276691576,-112638669,-498972034,-239682281,-416466725,-43662696,-138748986]
    prime_18341 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_32719 (n : ℕ) : Certified n (cyclotomic n) (rem n) 32719 (primeRows 32719 [3595]) :=
  prime_covered_by_coeffs [3595] [19602,5806,31958,30094] [22349,23795,7015,1731,29055] [132229934,-3611123,-104240539,-236459271,-85247800,-512249585,-261401230,-347824007,-50534909,-302438324]
    prime_32719 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_507347 (n : ℕ) : Certified n (cyclotomic n) (rem n) 507347 (primeRows 507347 [347330]) :=
  prime_covered_by_coeffs [347330] [170541,105950,251438,1739] [9611,195105,426777,245734,2295] [3667206,70440284,81769528,-85383128,-210530065,-274300310,-310551090,-305617127,-165124678,-1540613]
    prime_507347 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6059761 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6059761 (primeRows 6059761 [2485677]) :=
  prime_covered_by_coeffs [2485677] [4863913,1197497,956659,1581796] [1109917,624410,2688364,5185095,5922921] [35457387,-18772442,66243144,16782986,-24847760,-399084269,-302824526,-482763951,-327208842,-332886674]
    prime_6059761 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_7148051 (n : ℕ) : Certified n (cyclotomic n) (rem n) 7148051 (primeRows 7148051 [384850]) :=
  prime_covered_by_coeffs [384850] [6204725,2251405,276796,673080] [533723,1085314,1711262,4233448,173694] [14454398,13608348,15121423,42875632,-167083515,-102758306,-242178104,-110688401,-202597514,-8275860]
    prime_7148051 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 1634 1420 (primeRows 43 [8,32]) (primeRows 71 [39])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3053 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 43 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_43 n) (cover_71 n)

private def merge_1 : List Row := combineWeighted 14 13 rows_2 rows_13

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 26 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 2 13 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_13 n)

private def merge_2 : List Row := combineWeighted 3588 1899 merge_1 (primeRows 211 [63])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5486 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 26 211 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_211 n)

private def merge_3 : List Row := combineWeighted 1859754 219441 merge_2 (primeRows 379 [184])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2079194 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 5486 379 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_379 n)

private def merge_4 : List Row := combineWeighted 1189298968 93563731 merge_3 (primeRows 617 [166])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1282862698 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 2079194 617 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_617 n)

private def merge_5 : List Row := combineWeighted 783829108478 887740987017 merge_4 (primeRows 1303 [1251])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1671570095494 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 1282862698 1303 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_1303 n)

private def merge_6 : List Row := combineWeighted 10577695564286032 20080571557169423 merge_5 (primeRows 18341 [14080])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 30658267121455454 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 1671570095494 18341 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_18341 n)

private def merge_7 : List Row := combineWeighted 692999470013379082216 310108371933521917211 merge_6 (primeRows 32719 [3595])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1003107841946900999426 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 30658267121455454 32719 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_32719 n)

private def merge_8 : List Row := combineWeighted 451910113875498369251407260 57013640412736012104375563 merge_7 (primeRows 507347 [347330])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 508923754288234381355782822 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 1003107841946900999426 507347 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_507347 n)

private def merge_9 : List Row := combineWeighted 1361182740931940323405617409205860 1722773577277485139593282460019683 merge_8 (primeRows 6059761 [2485677])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3083956318209425462998899869225542 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 508923754288234381355782822 6059761 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_6059761 n)

private def merge_10 : List Row := combineWeighted 13312033141628986225755123237106297966848 8732243902704215664459625972011206751795 merge_9 (primeRows 7148051 [384850])

private theorem cover_merge_10 (n : ℕ) : Certified n (cyclotomic n) (rem n) 22044277044333201890214749209117504718642 merge_10 :=
  combine_certified_weighted (show Nat.Coprime 3083956318209425462998899869225542 7148051 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_9 n) (cover_7148051 n)

private def left_29 : List Row := combineWeighted 54955 33583 [( 29, 28 )] (merge_0)

private def chunk_29_0 : List Row := [(29,28),(2059,1246),(1247,782)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_29_0 :
    (combineWeighted 774062744134716051173000703728952060690395189 1177671412539412644580942546998684454584011566 chunk_29_0 (merge_10)).all (safe 5)=true := by
  decide +kernel

private def chunk_29_3 : List Row := [(88537,50662),(1247,376),(88537,5364)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_29_3 :
    (combineWeighted 774062744134716051173000703728952060690395189 1177671412539412644580942546998684454584011566 chunk_29_3 (merge_10)).all (safe 5)=true := by
  decide +kernel

private theorem left_value_29 : left_29=chunk_29_0 ++ chunk_29_3 := by decide +kernel

private theorem table_29 :
    (combineWeighted 774062744134716051173000703728952060690395189 1177671412539412644580942546998684454584011566 left_29 (merge_10)).all (safe 5)=true := by
  rw [left_value_29]
  simp only [weighted_append,List.all_append,table_29_0,table_29_3,Bool.true_and]

private theorem no_u_29 {n T : ℕ} (hUN : 29∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣67301177816349265370825629335435741906014026) 
    (hn : 1<n) (hBelow : n<29*T) (hCut : 5*n^2<29*T) (hFifth : n^5<(29*T)^2) : False := by
  have hSmall : T∣67301177816349265370825629335435741906014026 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 29 3053 by decide)
    (show Nat.Coprime 29 22044277044333201890214749209117504718642 by decide) (show Nat.Coprime 3053 22044277044333201890214749209117504718642 by decide)
    (show CRTWeights 29 3053 54955 33583 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 88537 22044277044333201890214749209117504718642 774062744134716051173000703728952060690395189 1177671412539412644580942546998684454584011566 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_10 n) (show 0<29 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_29 hn hBelow hCut hFifth

private def left_2129 : List Row := combineWeighted 2567574 3932264 [( 2129, 2128 )] (merge_0)

private def chunk_2129_0 : List Row := [(2129,2128),(151159,65998),(91547,38321)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2129_0 :
    (combineWeighted 31665303361839028856381964568693957595550833123 111618904209168557118105800286448736922353028232 chunk_2129_0 (merge_10)).all (safe 5)=true := by
  decide +kernel

private def chunk_2129_3 : List Row := [(6499837,6263517),(91547,48966),(6499837,1879906)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2129_3 :
    (combineWeighted 31665303361839028856381964568693957595550833123 111618904209168557118105800286448736922353028232 chunk_2129_3 (merge_10)).all (safe 5)=true := by
  decide +kernel

private theorem left_value_2129 : left_2129=chunk_2129_0 ++ chunk_2129_3 := by decide +kernel

private theorem table_2129 :
    (combineWeighted 31665303361839028856381964568693957595550833123 111618904209168557118105800286448736922353028232 left_2129 (merge_10)).all (safe 5)=true := by
  rw [left_value_2129]
  simp only [weighted_append,List.all_append,table_2129_0,table_2129_3,Bool.true_and]

private theorem no_u_2129 {n T : ℕ} (hUN : 2129∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣67301177816349265370825629335435741906014026) 
    (hn : 1<n) (hBelow : n<2129*T) (hCut : 5*n^2<2129*T) (hFifth : n^5<(2129*T)^2) : False := by
  have hSmall : T∣67301177816349265370825629335435741906014026 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 2129 3053 by decide)
    (show Nat.Coprime 2129 22044277044333201890214749209117504718642 by decide) (show Nat.Coprime 3053 22044277044333201890214749209117504718642 by decide)
    (show CRTWeights 2129 3053 2567574 3932264 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 6499837 22044277044333201890214749209117504718642 31665303361839028856381964568693957595550833123 111618904209168557118105800286448736922353028232 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_10 n) (show 0<2129 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_2129 hn hBelow hCut hFifth

private def left_61741 : List Row := combineWeighted 106564966 81930308 [( 61741, 61740 )] (merge_0)

private def chunk_61741_0 : List Row := [(61741,61740),(4383611,1728747),(2654863,679150)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_61741_0 :
    (combineWeighted 3900338907779043850167551615657546709578955089681 254903111780176143092593565141591431440256889586 chunk_61741_0 (merge_10)).all (safe 5)=true := by
  decide +kernel

private def chunk_61741_3 : List Row := [(188495273,19263191),(2654863,1605265),(188495273,14879580)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_61741_3 :
    (combineWeighted 3900338907779043850167551615657546709578955089681 254903111780176143092593565141591431440256889586 chunk_61741_3 (merge_10)).all (safe 5)=true := by
  decide +kernel

private theorem left_value_61741 : left_61741=chunk_61741_0 ++ chunk_61741_3 := by decide +kernel

private theorem table_61741 :
    (combineWeighted 3900338907779043850167551615657546709578955089681 254903111780176143092593565141591431440256889586 left_61741 (merge_10)).all (safe 5)=true := by
  rw [left_value_61741]
  simp only [weighted_append,List.all_append,table_61741_0,table_61741_3,Bool.true_and]

private theorem no_u_61741 {n T : ℕ} (hUN : 61741∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣67301177816349265370825629335435741906014026) 
    (hn : 1<n) (hBelow : n<61741*T) (hCut : 5*n^2<61741*T) (hFifth : n^5<(61741*T)^2) : False := by
  have hSmall : T∣67301177816349265370825629335435741906014026 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 61741 3053 by decide)
    (show Nat.Coprime 61741 22044277044333201890214749209117504718642 by decide) (show Nat.Coprime 3053 22044277044333201890214749209117504718642 by decide)
    (show CRTWeights 61741 3053 106564966 81930308 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 188495273 22044277044333201890214749209117504718642 3900338907779043850167551615657546709578955089681 254903111780176143092593565141591431440256889586 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_10 n) (show 0<61741 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_61741 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣61741)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(5*phase (n:ℤ)+1)^7+5^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 5*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-193506875)*(n:ℤ)^0 + (17889975)*(n:ℤ)^1 + (199694775)*(n:ℤ)^2 + (295579900)*(n:ℤ)^3 + (343936775)*(n:ℤ)^4 + (377426875)*(n:ℤ)^5 + (341573750)*(n:ℤ)^6 + (197032500)*(n:ℤ)^7 + (-7376250)*(n:ℤ)^8 + (-172926250)*(n:ℤ)^9 + (-236993750)*(n:ℤ)^10 + (-233712500)*(n:ℤ)^11 + (-200484375)*(n:ℤ)^12 + (-103993750)*(n:ℤ)^13 + (57084375)*(n:ℤ)^14 + (195203125)*(n:ℤ)^15 + (202125000)*(n:ℤ)^16 + (63437500)*(n:ℤ)^17 + (-87018750)*(n:ℤ)^18 + (-117206250)*(n:ℤ)^19 + (-43968750)*(n:ℤ)^20 + (31468750)*(n:ℤ)^21 + (41968750)*(n:ℤ)^22 + (7218750)*(n:ℤ)^23 + (-12468750)*(n:ℤ)^24 + (-5468750)*(n:ℤ)^25 + (1640625)*(n:ℤ)^26 + (1093750)*(n:ℤ)^27 + (-78125)*(n:ℤ)^28 + (-78125)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣67301177816349265370825629335435741906014026 := by exact_mod_cast bezout hF hR
  have hUC : u∣61741 := hU
  rcases two_prime_options prime_29 prime_2129 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_29 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_2129 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_61741 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase1q5

namespace A066023.NegativePhaseKernel.Phase2q5

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (128660128)*n^0 + (-256621960)*n^1 + (-93202060)*n^2 + (-374926370)*n^3 + (-125424600)*n^4 + (-340197690)*n^5

private def remCoeffs : List ℤ := [128660128,-256621960,-93202060,-374926370,-125424600,-340197690]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (5*phase n+2)^7+5^7=cyclotomic n*((-128581875)*n^0 + (128042325)*n^1 + (349845300)*n^2 + (468255550)*n^3 + (500928050)*n^4 + (467748750)*n^5 + (346780000)*n^6 + (146063750)*n^7 + (-87679375)*n^8 + (-268345000)*n^9 + (-324231250)*n^10 + (-279321875)*n^11 + (-175371875)*n^12 + (-27059375)*n^13 + (119690625)*n^14 + (203187500)*n^15 + (170515625)*n^16 + (33031250)*n^17 + (-89950000)*n^18 + (-104934375)*n^19 + (-38718750)*n^20 + (29500000)*n^21 + (40656250)*n^22 + (7328125)*n^23 + (-12359375)*n^24 + (-5468750)*n^25 + (1640625)*n^26 + (1093750)*n^27 + (-78125)*n^28 + (-78125)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣2102714631552548808984017694655729616686 := by
  let U := (-1834211672506955379831973545191609503250)*n^0 + (8443484266798483253011874749637315704350)*n^1 + (8569267300833116859591409486640178422400)*n^2 + (1318662907957661930737302729162501014400)*n^3 + (23504023859310565524027930003827118397650)*n^4
  let V := (30599427851179381609320264626562)*n^0 + (-18849746436263435185391139348485)*n^1 + (-2152186005545744870087762349435)*n^2 + (47693932595220729777765030727880)*n^3 + (-90685095756416774349524975886825)*n^4 + (69089310569129865414512162042685)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=2102714631552548808984017694655729616686 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (128660128)*x^0 + (-256621960)*x^1 + (-93202060)*x^2 + (-374926370)*x^3 + (-125424600)*x^4 + (-340197690)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [4,5,22]) :=
  prime_covered_by_coeffs [4,5,22] [2,19] [20,0,2] [88731138,-176980669,-55404170,-276267976,-92927453,-260476087,-8649973,-23461909]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [2]) :=
  prime_covered_by_coeffs [2] [41,23,0,19] [1,37,21,11,40] [2992097,104739599,-160147718,-181330287,-317008837,-561499133,-536593107,-546997136,-203701363,-316462967]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_113 (n : ℕ) : Certified n (cyclotomic n) (rem n) 113 (primeRows 113 [7]) :=
  prime_covered_by_coeffs [7] [97,70,43,26] [79,104,32,87,84] [89948232,-60995412,-264907278,-321510346,-561079748,-721966758,-706563842,-471611339,-355158101,-252890318]
    prime_113 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_197 (n : ℕ) : Certified n (cyclotomic n) (rem n) 197 (primeRows 197 [93]) :=
  prime_covered_by_coeffs [93] [81,17,49,44] [136,85,119,69,103] [88821206,-121647085,-97349195,-408998101,-327271341,-682270147,-402599303,-445458064,-184732865,-177869858]
    prime_197 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1877 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1877 (primeRows 1877 [747]) :=
  prime_covered_by_coeffs [747] [1558,1634,702,35] [274,271,1716,1578,1240] [18781501,-18885201,66967962,-194632491,-288394787,-658424063,-540557567,-664149149,-368864389,-224744345]
    prime_1877 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_3557 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3557 (primeRows 3557 [2247,2532]) :=
  prime_covered_by_coeffs [2247,2532] [2773,1995,1782] [2609,512,1937,2351] [94368453,-169708379,-35237545,-343125986,-366332780,-533354960,-365077470,-268157481,-224853744]
    prime_3557 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6427 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6427 (primeRows 6427 [3593]) :=
  prime_covered_by_coeffs [3593] [2517,2111,6325,2723] [6252,1211,603,4736,3780] [125156858,-225391797,-126946695,-311547540,-314830806,-609354554,-406965226,-344853243,-324456394,-200085151]
    prime_6427 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_17011 (n : ℕ) : Certified n (cyclotomic n) (rem n) 17011 (primeRows 17011 [1728]) :=
  prime_covered_by_coeffs [1728] [9419,16004,913,12780] [9706,8195,3092,4614,8036] [73409865,-84439656,-153419496,-270569836,-277950414,-469186648,-332409322,-272970939,-151524557,-160709460]
    prime_17011 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_62987 (n : ℕ) : Certified n (cyclotomic n) (rem n) 62987 (primeRows 62987 [60665]) :=
  prime_covered_by_coeffs [60665] [25258,39136,43115,55045] [34316,42005,30312,4026,61007] [70095433,-54009089,-159997801,-381692492,-255004766,-703929696,-401468654,-534874892,-143226610,-329503555]
    prime_62987 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_160091 (n : ℕ) : Certified n (cyclotomic n) (rem n) 160091 (primeRows 160091 [138306]) :=
  prime_covered_by_coeffs [138306] [93636,143758,133189,95187] [159546,147229,88335,155047,58382] [128222130,-137424997,-257897183,-476356464,-722845514,-845114610,-779174840,-445915274,-375218908,-124063323]
    prime_160091 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_5145589 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5145589 (primeRows 5145589 [2837052]) :=
  prime_covered_by_coeffs [2837052] [1066641,3376723,289213,4298994] [266886,234935,2528650,2795394,2393952] [6673209,-7435891,46675439,-79915125,-148979273,-377642933,-324213117,-409750524,-243168869,-158274774]
    prime_5145589 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 114 113 rows_2 (primeRows 113 [7])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 226 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 2 113 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_113 n)

private def merge_1 : List Row := combineWeighted 7684 36839 merge_0 (primeRows 197 [93])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 44522 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 226 197 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_197 n)

private def merge_2 : List Row := combineWeighted 15092958 68474837 merge_1 (primeRows 1877 [747])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 83567794 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 44522 1877 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_1877 n)

private def merge_3 : List Row := combineWeighted 46547261258 250703382001 merge_2 (primeRows 3557 [2247,2532])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 297250643258 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 83567794 3557 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_3557 n)

private def merge_4 : List Row := combineWeighted 224424235659790 1686005648559377 merge_3 (primeRows 6427 [3593])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1910429884219166 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 297250643258 6427 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_6427 n)

private def merge_5 : List Row := combineWeighted 4862044055337777470 27636278705114455357 merge_4 (primeRows 17011 [1728])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 32498322760452232826 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 1910429884219166 17011 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_17011 n)

private def merge_6 : List Row := combineWeighted 361056365868624306696860 1685915489843980482314403 merge_5 (primeRows 62987 [60665])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2046971855712604789011262 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 32498322760452232826 62987 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_62987 n)

private def merge_7 : List Row := combineWeighted 77664159177591938299876291542 250037612175294674977725653301 merge_6 (primeRows 160091 [138306])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 327701771352886613277601944842 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 2046971855712604789011262 160091 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_160091 n)

private def merge_8 : List Row := combineWeighted 1591670442584964982752242078233732940 94548187368963492776240435523868999 merge_7 (primeRows 5145589 [2837052])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1686218629953928475528482513757601938 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 327701771352886613277601944842 5145589 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_5145589 n)

private def left_43 : List Row := combineWeighted 1161 87 [( 43, 42 )] ((primeRows 29 [4,5,22]))

private def chunk_43_0 : List Row := [(43,42),(1247,816)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_43_0 :
    (combineWeighted 794208974708300311973915263979830512799 1308505656844248497010102430675899103888 chunk_43_0 (merge_8)).all (safe 5)=true := by
  decide +kernel

private def chunk_43_2 : List Row := [(1247,730),(1247,515)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_43_2 :
    (combineWeighted 794208974708300311973915263979830512799 1308505656844248497010102430675899103888 chunk_43_2 (merge_8)).all (safe 5)=true := by
  decide +kernel

private theorem left_value_43 : left_43=chunk_43_0 ++ chunk_43_2 := by decide +kernel

private theorem table_43 :
    (combineWeighted 794208974708300311973915263979830512799 1308505656844248497010102430675899103888 left_43 (merge_8)).all (safe 5)=true := by
  rw [left_value_43]
  simp only [weighted_append,List.all_append,table_43_0,table_43_2,Bool.true_and]

private theorem no_u_43 {n T : ℕ} (hUN : 43∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣2102714631552548808984017694655729616686) (hCop : Nat.Coprime 43 T)
    (hn : 1<n) (hBelow : n<43*T) (hCut : 5*n^2<43*T) (hFifth : n^5<(43*T)^2) : False := by
  have hDiscard : T.Coprime 43 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 43∣43^1)
  have hSmall : T∣48900340268663925790325992898970456202 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 43 29 by decide)
    (show Nat.Coprime 43 1686218629953928475528482513757601938 by decide) (show Nat.Coprime 29 1686218629953928475528482513757601938 by decide)
    (show CRTWeights 43 29 1161 87 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 1247 1686218629953928475528482513757601938 794208974708300311973915263979830512799 1308505656844248497010102430675899103888 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_29 n) (cover_merge_8 n) (show 0<43 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_43 hn hBelow hCut hFifth

private def merge_9 : List Row := combineWeighted 87 1161 (primeRows 29 [4,5,22]) (primeRows 43 [2])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1247 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 29 43 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_43 n)

private def left_883 : List Row := combineWeighted 468873 632229 [( 883, 882 )] (merge_9)

private def chunk_883_0 : List Row := [(883,882),(37969,1765)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_883_0 :
    (combineWeighted 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 chunk_883_0 (merge_8)).all (safe 5)=true := by
  decide +kernel

private def chunk_883_2 : List Row := [(25607,14127),(1101101,39734)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_883_2 :
    (combineWeighted 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 chunk_883_2 (merge_8)).all (safe 5)=true := by
  decide +kernel

private def chunk_883_4 : List Row := [(25607,22074),(1101101,457393)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_883_4 :
    (combineWeighted 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 chunk_883_4 (merge_8)).all (safe 5)=true := by
  decide +kernel

private def chunk_883_6 : List Row := [(25607,3531),(1101101,950990)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_883_6 :
    (combineWeighted 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 chunk_883_6 (merge_8)).all (safe 5)=true := by
  decide +kernel

private theorem left_value_883 : left_883=chunk_883_0 ++ chunk_883_2 ++ chunk_883_4 ++ chunk_883_6 := by decide +kernel

private theorem table_883 :
    (combineWeighted 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 left_883 (merge_8)).all (safe 5)=true := by
  rw [left_value_883]
  simp only [weighted_append,List.all_append,table_883_0,table_883_2,table_883_4,table_883_6,Bool.true_and]

private theorem no_u_883 {n T : ℕ} (hUN : 883∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣2102714631552548808984017694655729616686) 
    (hn : 1<n) (hBelow : n<883*T) (hCut : 5*n^2<883*T) (hFifth : n^5<(883*T)^2) : False := by
  have hSmall : T∣2102714631552548808984017694655729616686 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 883 1247 by decide)
    (show Nat.Coprime 883 1686218629953928475528482513757601938 by decide) (show Nat.Coprime 1247 1686218629953928475528482513757601938 by decide)
    (show CRTWeights 883 1247 468873 632229 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 1101101 1686218629953928475528482513757601938 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_9 n) (cover_merge_8 n) (show 0<883 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_883 hn hBelow hCut hFifth

private def left_37969 : List Row := combineWeighted 417659 683443 [( 37969, 37968 )] ((primeRows 29 [4,5,22]))

private def chunk_37969_0 : List Row := [(37969,37968),(1101101,987193)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_37969_0 :
    (combineWeighted 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 chunk_37969_0 (merge_8)).all (safe 5)=true := by
  decide +kernel

private def chunk_37969_2 : List Row := [(1101101,303751),(1101101,797348)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_37969_2 :
    (combineWeighted 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 chunk_37969_2 (merge_8)).all (safe 5)=true := by
  decide +kernel

private theorem left_value_37969 : left_37969=chunk_37969_0 ++ chunk_37969_2 := by decide +kernel

private theorem table_37969 :
    (combineWeighted 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 left_37969 (merge_8)).all (safe 5)=true := by
  rw [left_value_37969]
  simp only [weighted_append,List.all_append,table_37969_0,table_37969_2,Bool.true_and]

private theorem no_u_37969 {n T : ℕ} (hUN : 37969∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣2102714631552548808984017694655729616686) (hCop : Nat.Coprime 37969 T)
    (hn : 1<n) (hBelow : n<37969*T) (hCut : 5*n^2<37969*T) (hFifth : n^5<(37969*T)^2) : False := by
  have hDiscard : T.Coprime 43 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 43∣37969^1)
  have hSmall : T∣48900340268663925790325992898970456202 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 37969 29 by decide)
    (show Nat.Coprime 37969 1686218629953928475528482513757601938 by decide) (show Nat.Coprime 29 1686218629953928475528482513757601938 by decide)
    (show CRTWeights 37969 29 417659 683443 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 1101101 1686218629953928475528482513757601938 213168386761515730019359702424208521798085 1643528632899384868313527921956800729735654 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_29 n) (cover_merge_8 n) (show 0<37969 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_37969 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣37969)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(5*phase (n:ℤ)+2)^7+5^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 5*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-128581875)*(n:ℤ)^0 + (128042325)*(n:ℤ)^1 + (349845300)*(n:ℤ)^2 + (468255550)*(n:ℤ)^3 + (500928050)*(n:ℤ)^4 + (467748750)*(n:ℤ)^5 + (346780000)*(n:ℤ)^6 + (146063750)*(n:ℤ)^7 + (-87679375)*(n:ℤ)^8 + (-268345000)*(n:ℤ)^9 + (-324231250)*(n:ℤ)^10 + (-279321875)*(n:ℤ)^11 + (-175371875)*(n:ℤ)^12 + (-27059375)*(n:ℤ)^13 + (119690625)*(n:ℤ)^14 + (203187500)*(n:ℤ)^15 + (170515625)*(n:ℤ)^16 + (33031250)*(n:ℤ)^17 + (-89950000)*(n:ℤ)^18 + (-104934375)*(n:ℤ)^19 + (-38718750)*(n:ℤ)^20 + (29500000)*(n:ℤ)^21 + (40656250)*(n:ℤ)^22 + (7328125)*(n:ℤ)^23 + (-12359375)*(n:ℤ)^24 + (-5468750)*(n:ℤ)^25 + (1640625)*(n:ℤ)^26 + (1093750)*(n:ℤ)^27 + (-78125)*(n:ℤ)^28 + (-78125)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣2102714631552548808984017694655729616686 := by exact_mod_cast bezout hF hR
  have hUC : u∣37969 := hU
  rcases two_prime_options prime_43 prime_883 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_43 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth
  · subst u
    exact no_u_883 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_37969 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase2q5

namespace A066023.NegativePhaseKernel.Phase3q5

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (12068437)*n^0 + (-316090285)*n^1 + (-241492685)*n^2 + (-432231870)*n^3 + (-233198525)*n^4 + (-307421940)*n^5

private def remCoeffs : List ℤ := [12068437,-316090285,-241492685,-432231870,-233198525,-307421940]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (5*phase n+3)^7+5^7=cyclotomic n*((-11988125)*n^0 + (304127675)*n^1 + (557761575)*n^2 + (674538200)*n^3 + (668382575)*n^4 + (549539375)*n^5 + (330461250)*n^6 + (63857500)*n^7 + (-201538750)*n^8 + (-379076250)*n^9 + (-400706250)*n^10 + (-303012500)*n^11 + (-135165625)*n^12 + (48825000)*n^13 + (172715625)*n^14 + (207234375)*n^15 + (140875000)*n^16 + (3937500)*n^17 + (-93012500)*n^18 + (-92793750)*n^19 + (-33468750)*n^20 + (27531250)*n^21 + (39343750)*n^22 + (7437500)*n^23 + (-12250000)*n^24 + (-5468750)*n^25 + (1640625)*n^26 + (1093750)*n^27 + (-78125)*n^28 + (-78125)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣2221411960894011505200567466480227252741636454 := by
  let U := (2241360993099204494924358560141547085803033625)*n^0 + (1137447732370660023717719297710557989616398900)*n^1 + (14388688690546274690100425158557498138581163350)*n^2 + (8230267862865685107582663578199324144970199475)*n^3 + (22111941557992027404314990890885890281997617100)*n^4
  let V := (-1652992198177194753868383591124503783)*n^0 + (48176784259961625598731388383029320610)*n^1 + (-54984254247828256767662151990490459340)*n^2 + (66471786644034453174387606061018166820)*n^3 + (-99716197204448984941506539706270744575)*n^4 + (71927011969256414829452285971801135215)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=2221411960894011505200567466480227252741636454 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (12068437)*x^0 + (-316090285)*x^1 + (-241492685)*x^2 + (-432231870)*x^3 + (-233198525)*x^4 + (-307421940)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [13,22]) :=
  prime_covered_by_coeffs [13,22] [25,19,8] [16,10,3,15] [6658439,-170233109,-240985534,-348202796,-466183704,-419649041,-353699759,-152422196,-159011348]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_463 (n : ℕ) : Certified n (cyclotomic n) (rem n) 463 (primeRows 463 [429]) :=
  prime_covered_by_coeffs [429] [103,243,0,71] [410,461,94,272,357] [10686954,-267890858,-526123519,-680287400,-862286664,-977770093,-793568322,-532687772,-360411752,-237040243]
    prime_463 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_617 (n : ℕ) : Certified n (cyclotomic n) (rem n) 617 (primeRows 617 [209]) :=
  prime_covered_by_coeffs [209] [458,82,456,346] [573,304,37,588,63] [11207804,-287602802,-379287232,-527847225,-744014989,-688734343,-602027542,-284807054,-316783805,-31389922]
    prime_617 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_631 (n : ℕ) : Certified n (cyclotomic n) (rem n) 631 (primeRows 631 [498]) :=
  prime_covered_by_coeffs [498] [325,303,254,520] [332,248,522,418,260] [6349797,-161567357,-241309410,-575825180,-696771064,-901188226,-699574154,-586896231,-299736906,-126671480]
    prime_631 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1289 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1289 (primeRows 1289 [648]) :=
  prime_covered_by_coeffs [648] [1257,358,436,575] [484,930,1086,443,626] [4531517,-109979870,-308564857,-598693681,-705646187,-884347895,-684103290,-549064642,-218906281,-149298785]
    prime_1289 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1583 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1583 (primeRows 1583 [908]) :=
  prime_covered_by_coeffs [908] [660,1308,1444,1527] [1360,1235,1405,360,309] [10368336,-262146726,-443364118,-837549603,-821425731,-946297573,-592251887,-410258333,-115432876,-60008451]
    prime_1583 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_19559 (n : ℕ) : Certified n (cyclotomic n) (rem n) 19559 (primeRows 19559 [10755]) :=
  prime_covered_by_coeffs [10755] [19449,11265,2047,7177] [8734,9651,16468,10427,15961] [5389118,-135194032,-253644942,-571874650,-679399576,-1002954031,-775529879,-735878030,-354188365,-250869757]
    prime_19559 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_189421 (n : ℕ) : Certified n (cyclotomic n) (rem n) 189421 (primeRows 189421 [39486]) :=
  prime_covered_by_coeffs [39486] [157159,138015,527,146608] [183072,15236,22945,5019,25343] [11663929,-304524873,-257361064,-475137685,-296161786,-416921303,-96737647,-101246809,-39345696,-41130572]
    prime_189421 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_811651 (n : ℕ) : Certified n (cyclotomic n) (rem n) 811651 (primeRows 811651 [808610]) :=
  prime_covered_by_coeffs [808610] [74899,390920,703080,632835] [477138,149609,649496,450929,88140] [7094565,-183592627,-190570684,-544841436,-584306251,-738076354,-509634866,-422499590,-196118265,-33384015]
    prime_811651 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_5473679 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5473679 (primeRows 5473679 [3909441]) :=
  prime_covered_by_coeffs [3909441] [4909266,2515412,3650510,1420769] [4833413,3308402,4107977,1840366,5161951] [10656772,-271822234,-395238878,-760802982,-743305022,-1116084400,-733891735,-716741451,-323279506,-289914149]
    prime_5473679 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6326279 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6326279 (primeRows 6326279 [5342007]) :=
  prime_covered_by_coeffs [5342007] [2346658,3225969,5342054,1462304] [2199391,5472770,5016844,5264880,2519592] [4195708,-99451565,-347831766,-599802441,-904750068,-978248251,-906770339,-610010739,-348720750,-122438144]
    prime_6326279 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 464 12964 (primeRows 29 [13,22]) (primeRows 463 [429])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 13427 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 29 463 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_463 n)

private def merge_1 : List Row := combineWeighted 618 617 rows_2 (primeRows 617 [209])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1234 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 2 617 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_617 n)

private def merge_2 : List Row := combineWeighted 417092 361563 merge_1 (primeRows 631 [498])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 778654 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 1234 631 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_631 n)

private def merge_3 : List Row := combineWeighted 133149834 870535173 merge_2 (primeRows 1289 [648])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1003685006 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 778654 1289 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_1289 n)

private def merge_4 : List Row := combineWeighted 733693739386 855139625113 merge_3 (primeRows 1583 [908])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1588833364498 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 1003685006 1583 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_1583 n)

private def merge_5 : List Row := combineWeighted 15883567144886506 15192424631329877 merge_4 (primeRows 19559 [10755])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 31075991776216382 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 1588833364498 19559 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_19559 n)

private def merge_6 : List Row := combineWeighted 5637868580024728455204 248576858217954839619 merge_5 (primeRows 189421 [39486])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5886445438242683294822 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 31075991776216382 189421 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_189421 n)

private def merge_7 : List Row := combineWeighted 3824817993070633596426606474 952921333324478542498964649 merge_6 (primeRows 811651 [808610])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4777739326395112138925571122 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 5886445438242683294822 811651 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_811651 n)

private def merge_8 : List Row := combineWeighted 14432126738720368028276750539367644 11719684679642702989205230674130195 merge_7 (primeRows 5473679 [3909441])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 26151811418363071017481981213497838 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 4777739326395112138925571122 5473679 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_5473679 n)

private def merge_9 : List Row := combineWeighted 7242770324127070881362652179059439731938 158200885063823439672042238450286449352865 merge_8 (primeRows 6326279 [5342007])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 165443655387950510553404890629345889084802 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 26151811418363071017481981213497838 6326279 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_6326279 n)

private def left_25999 : List Row := combineWeighted 40012461 309076113 [( 25999, 25998 )] (merge_0)

private def chunk_25999_0 : List Row := [(25999,25998),(12037537,3717856),(753971,727971)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_25999_0 :
    (combineWeighted 18652581612447248373022459116865780221293571264809 39101907958836156750687094444153648122736234902738 chunk_25999_0 (merge_9)).all (safe 5)=true := by
  decide +kernel

private def chunk_25999_3 : List Row := [(349088573,340768892),(753971,441982),(349088573,124093226)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_25999_3 :
    (combineWeighted 18652581612447248373022459116865780221293571264809 39101907958836156750687094444153648122736234902738 chunk_25999_3 (merge_9)).all (safe 5)=true := by
  decide +kernel

private theorem left_value_25999 : left_25999=chunk_25999_0 ++ chunk_25999_3 := by decide +kernel

private theorem table_25999 :
    (combineWeighted 18652581612447248373022459116865780221293571264809 39101907958836156750687094444153648122736234902738 left_25999 (merge_9)).all (safe 5)=true := by
  rw [left_value_25999]
  simp only [weighted_append,List.all_append,table_25999_0,table_25999_3,Bool.true_and]

private theorem no_u_25999 {n T : ℕ} (hUN : 25999∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣2221411960894011505200567466480227252741636454) 
    (hn : 1<n) (hBelow : n<25999*T) (hCut : 5*n^2<25999*T) (hFifth : n^5<(25999*T)^2) : False := by
  have hSmall : T∣2221411960894011505200567466480227252741636454 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 25999 13427 by decide)
    (show Nat.Coprime 25999 165443655387950510553404890629345889084802 by decide) (show Nat.Coprime 13427 165443655387950510553404890629345889084802 by decide)
    (show CRTWeights 25999 13427 40012461 309076113 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 349088573 165443655387950510553404890629345889084802 18652581612447248373022459116865780221293571264809 39101907958836156750687094444153648122736234902738 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_9 n) (show 0<25999 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_25999 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣25999)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(5*phase (n:ℤ)+3)^7+5^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 5*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-11988125)*(n:ℤ)^0 + (304127675)*(n:ℤ)^1 + (557761575)*(n:ℤ)^2 + (674538200)*(n:ℤ)^3 + (668382575)*(n:ℤ)^4 + (549539375)*(n:ℤ)^5 + (330461250)*(n:ℤ)^6 + (63857500)*(n:ℤ)^7 + (-201538750)*(n:ℤ)^8 + (-379076250)*(n:ℤ)^9 + (-400706250)*(n:ℤ)^10 + (-303012500)*(n:ℤ)^11 + (-135165625)*(n:ℤ)^12 + (48825000)*(n:ℤ)^13 + (172715625)*(n:ℤ)^14 + (207234375)*(n:ℤ)^15 + (140875000)*(n:ℤ)^16 + (3937500)*(n:ℤ)^17 + (-93012500)*(n:ℤ)^18 + (-92793750)*(n:ℤ)^19 + (-33468750)*(n:ℤ)^20 + (27531250)*(n:ℤ)^21 + (39343750)*(n:ℤ)^22 + (7437500)*(n:ℤ)^23 + (-12250000)*(n:ℤ)^24 + (-5468750)*(n:ℤ)^25 + (1640625)*(n:ℤ)^26 + (1093750)*(n:ℤ)^27 + (-78125)*(n:ℤ)^28 + (-78125)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣2221411960894011505200567466480227252741636454 := by exact_mod_cast bezout hF hR
  have hUC : u∣25999 := hU
  have hOnly : u=25999 := ((Nat.dvd_prime prime_25999).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_25999 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase3q5

namespace A066023.NegativePhaseKernel.Phase4q5

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (-172586116)*n^0 + (-384562290)*n^1 + (-443144240)*n^2 + (-469637980)*n^3 + (-362999700)*n^4 + (-223901510)*n^5

private def remCoeffs : List ℤ := [-172586116,-384562290,-443144240,-469637980,-362999700,-223901510]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (5*phase n+4)^7+5^7=cyclotomic n*((172680625)*n^0 + (557386275)*n^1 + (828530850)*n^2 + (915945100)*n^3 + (842567600)*n^4 + (613086250)*n^5 + (283561250)*n^6 + (-53130000)*n^7 + (-346329375)*n^8 + (-499607500)*n^9 + (-464318750)*n^10 + (-306359375)*n^11 + (-80915625)*n^12 + (123790625)*n^13 + (216290625)*n^14 + (207343750)*n^15 + (113203125)*n^16 + (-23843750)*n^17 + (-96206250)*n^18 + (-80784375)*n^19 + (-28218750)*n^20 + (25562500)*n^21 + (38031250)*n^22 + (7546875)*n^23 + (-12140625)*n^24 + (-5468750)*n^25 + (1640625)*n^26 + (1093750)*n^27 + (-78125)*n^28 + (-78125)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣1751894615133573623456906307706923408451778 := by
  let U := (-947511738539860714334148030844044125300750)*n^0 + (6609812649098614344230314269665470926270450)*n^1 + (20242106393711489077168430428031117422127300)*n^2 + (22863842256875713890369891724211041162453800)*n^3 + (15205982871471543870025639403251194509044550)*n^4
  let V := (-15640924173028115064545831360797108)*n^0 + (78640358331805341874486039297456970)*n^1 + (-61570125518511903576128698175175580)*n^2 + (36811529633517120765802202097632715)*n^3 + (-75903007660749917609793815846446675)*n^4 + (67913712915431181638862727648648705)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=1751894615133573623456906307706923408451778 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (-172586116)*x^0 + (-384562290)*x^1 + (-443144240)*x^2 + (-469637980)*x^3 + (-362999700)*x^4 + (-223901510)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [22]) :=
  prime_covered_by_coeffs [22] [10,21,27,26] [24,17,14,4,4] [-142829888,-419429618,-675490562,-857895866,-866498326,-738978930,-432394840,-222936960,-80951891,-30882966]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [2,27]) :=
  prime_covered_by_coeffs [2,27] [15,19,41] [20,37,12,29] [-80272613,-327370513,-585179602,-823461427,-955968291,-846415299,-610694271,-307297894,-151003343]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [34]) :=
  prime_covered_by_coeffs [34] [14,17,26,38] [51,10,27,40,47] [-123970308,-300542788,-438109919,-643233885,-826314057,-894780235,-727511345,-600539631,-366437272,-148216492]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_127 (n : ℕ) : Certified n (cyclotomic n) (rem n) 127 (primeRows 127 [111,125]) :=
  prime_covered_by_coeffs [111,125] [106,74,111] [46,13,98,119] [-62511615,-156956572,-333050268,-673929721,-881845101,-895883089,-743083541,-512907971,-209797477]
    prime_127 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1499 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1499 (primeRows 1499 [1348]) :=
  prime_covered_by_coeffs [1348] [401,93,307,357] [1,629,1341,1225,1158] [-115133,-72675937,-316057909,-671329812,-1041337720,-1231827932,-1144819348,-859751393,-463397600,-172967277]
    prime_1499 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_14519 (n : ℕ) : Certified n (cyclotomic n) (rem n) 14519 (primeRows 14519 [3495]) :=
  prime_covered_by_coeffs [3495] [12657,1144,11711,2944] [5926,5499,5425,10751,5206] [-70441856,-222327102,-391009054,-631010994,-838256454,-870379280,-727088270,-520849287,-295952997,-80283164]
    prime_14519 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6078521 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6078521 (primeRows 6078521 [5644496]) :=
  prime_covered_by_coeffs [5644496] [5118494,3668994,5337978,2064245] [3654259,2540393,861413,4719146,4232000] [-103754574,-303318319,-451585360,-656025599,-896020627,-964648843,-818154137,-640522289,-426557487,-155885155]
    prime_6078521 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6344171 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6344171 (primeRows 6344171 [3523250]) :=
  prime_covered_by_coeffs [3523250] [1768971,258741,5317689,6224919] [1783696,367097,4421431,356748,5124544] [-48523465,-118108113,-267124557,-435400258,-599106244,-746811120,-650301870,-555808629,-305805810,-180857851]
    prime_6344171 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_7632871 (n : ℕ) : Certified n (cyclotomic n) (rem n) 7632871 (primeRows 7632871 [5887093]) :=
  prime_covered_by_coeffs [5887093] [5630450,4833207,5254376,3028443] [6197819,1838135,909975,3040993,1749991] [-140138291,-353822834,-473013921,-602665154,-653461850,-589932856,-385902774,-278988936,-172429107,-51333977]
    prime_7632871 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_12160471 (n : ℕ) : Certified n (cyclotomic n) (rem n) 12160471 (primeRows 12160471 [1774335]) :=
  prime_covered_by_coeffs [1774335] [10266466,3290289,10059893,5302420] [3632056,2579219,5917478,12107946,786019] [-51547545,-151465282,-297905368,-593235226,-817727054,-838486500,-720383680,-500741904,-246397697,-14472370]
    prime_12160471 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 30 29 rows_2 (primeRows 29 [22])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 58 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 2 29 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_29 n)

private def merge_1 : List Row := combineWeighted 3480 639 merge_0 (primeRows 71 [34])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4118 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 58 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_71 n)

private def merge_2 : List Row := combineWeighted 164720 358267 merge_1 (primeRows 127 [111,125])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 522986 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 4118 127 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_127 n)

private def merge_3 : List Row := combineWeighted 280320496 503635519 merge_2 (primeRows 1499 [1348])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 783956014 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 522986 1499 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_1499 n)

private def merge_4 : List Row := combineWeighted 6077227020528 5305030346739 merge_3 (primeRows 14519 [3495])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 11382257367266 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 783956014 14519 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_14519 n)

private def merge_5 : List Row := combineWeighted 8142946596343667262 61044343837987426325 merge_4 (primeRows 6078521 [5644496])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 69187290434331093586 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 11382257367266 6078521 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_6078521 n)

private def merge_6 : List Row := combineWeighted 345787976246383393403164444 93148025295677334923422763 merge_5 (primeRows 6344171 [3523250])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 438936001542060728326587206 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 69187290434331093586 6344171 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_6344171 n)

private def merge_7 : List Row := combineWeighted 924798651008983169118569850193460 2425543226017367444364316163454967 merge_6 (primeRows 7632871 [5887093])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3350341877026350613482886013648426 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 438936001542060728326587206 7632871 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_7632871 n)

private def merge_8 : List Row := combineWeighted 31324185546009839351938303446020627659874 9417549689654663519152540919256660908773 merge_7 (primeRows 12160471 [1774335])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 40741735235664502871090844365277288568646 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 3350341877026350613482886013648426 12160471 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_12160471 n)

private def left_19531 : List Row := combineWeighted 468744 371090 [( 19531, 19530 )] ((primeRows 43 [2,27]))

private def chunk_19531_0 : List Row := [(19531,19530),(839833,566398)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_19531_0 :
    (combineWeighted 6981585233453940540995869272122646723700315853 27234668494719885898740967823701274366771360266 chunk_19531_0 (merge_8)).all (safe 5)=true := by
  decide +kernel

private def chunk_19531_2 : List Row := [(839833,527336)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_19531_2 :
    (combineWeighted 6981585233453940540995869272122646723700315853 27234668494719885898740967823701274366771360266 chunk_19531_2 (merge_8)).all (safe 5)=true := by
  decide +kernel

private theorem left_value_19531 : left_19531=chunk_19531_0 ++ chunk_19531_2 := by decide +kernel

private theorem table_19531 :
    (combineWeighted 6981585233453940540995869272122646723700315853 27234668494719885898740967823701274366771360266 left_19531 (merge_8)).all (safe 5)=true := by
  rw [left_value_19531]
  simp only [weighted_append,List.all_append,table_19531_0,table_19531_2,Bool.true_and]

private theorem no_u_19531 {n T : ℕ} (hUN : 19531∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣1751894615133573623456906307706923408451778) 
    (hn : 1<n) (hBelow : n<19531*T) (hCut : 5*n^2<19531*T) (hFifth : n^5<(19531*T)^2) : False := by
  have hSmall : T∣1751894615133573623456906307706923408451778 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 19531 43 by decide)
    (show Nat.Coprime 19531 40741735235664502871090844365277288568646 by decide) (show Nat.Coprime 43 40741735235664502871090844365277288568646 by decide)
    (show CRTWeights 19531 43 468744 371090 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 839833 40741735235664502871090844365277288568646 6981585233453940540995869272122646723700315853 27234668494719885898740967823701274366771360266 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_43 n) (cover_merge_8 n) (show 0<19531 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_19531 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣19531)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(5*phase (n:ℤ)+4)^7+5^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 5*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((172680625)*(n:ℤ)^0 + (557386275)*(n:ℤ)^1 + (828530850)*(n:ℤ)^2 + (915945100)*(n:ℤ)^3 + (842567600)*(n:ℤ)^4 + (613086250)*(n:ℤ)^5 + (283561250)*(n:ℤ)^6 + (-53130000)*(n:ℤ)^7 + (-346329375)*(n:ℤ)^8 + (-499607500)*(n:ℤ)^9 + (-464318750)*(n:ℤ)^10 + (-306359375)*(n:ℤ)^11 + (-80915625)*(n:ℤ)^12 + (123790625)*(n:ℤ)^13 + (216290625)*(n:ℤ)^14 + (207343750)*(n:ℤ)^15 + (113203125)*(n:ℤ)^16 + (-23843750)*(n:ℤ)^17 + (-96206250)*(n:ℤ)^18 + (-80784375)*(n:ℤ)^19 + (-28218750)*(n:ℤ)^20 + (25562500)*(n:ℤ)^21 + (38031250)*(n:ℤ)^22 + (7546875)*(n:ℤ)^23 + (-12140625)*(n:ℤ)^24 + (-5468750)*(n:ℤ)^25 + (1640625)*(n:ℤ)^26 + (1093750)*(n:ℤ)^27 + (-78125)*(n:ℤ)^28 + (-78125)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣1751894615133573623456906307706923408451778 := by exact_mod_cast bezout hF hR
  have hUC : u∣19531 := hU
  have hOnly : u=19531 := ((Nat.dvd_prime prime_19531).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_19531 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase4q5

namespace A066023.NegativePhaseKernel.Phase1q6

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (718091137)*n^0 + (-736569246)*n^1 + (91962150)*n^2 + (-1058902656)*n^3 + (-83821500)*n^4 + (-1213485882)*n^5

private def remCoeffs : List ℤ := [718091137,-736569246,91962150,-1058902656,-83821500,-1213485882]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (6*phase n+1)^7+6^7=cyclotomic n*((-717811200)*n^0 + (18758088)*n^1 + (644607936)*n^2 + (966950460)*n^3 + (1142805132)*n^4 + (1297794960)*n^5 + (1215779544)*n^6 + (726576480)*n^7 + (9155160)*n^8 + (-569384424)*n^9 + (-793872576)*n^10 + (-802164384)*n^11 + (-727846560)*n^12 + (-418972176)*n^13 + (163784592)*n^14 + (693308160)*n^15 + (743813280)*n^16 + (245923776)*n^17 + (-310099104)*n^18 + (-427345632)*n^19 + (-160683264)*n^20 + (113933952)*n^21 + (151165440)*n^22 + (25800768)*n^23 + (-44743104)*n^24 + (-19595520)*n^25 + (5878656)*n^26 + (3919104)*n^27 + (-279936)*n^28 + (-279936)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣10442849285290287838608775329733695307830294476627 := by
  let U := (-62216306999107226155645972568222073909193935923616)*n^0 + (132642293723771196719834557492185730418409303767064)*n^1 + (-58218082782328488070122488092194733466201500007184)*n^2 + (44575470699525932988922120559781726001613008894260)*n^3 + (92330473478330227302463786343796973204187700796044)*n^4
  let V := (101183753065034019483037774769187506650739)*n^0 + (-167568925196630196231638055308778359871678)*n^1 + (167590832057804645083136978071237672464498)*n^2 + (-71935378726891456577068917674578662150636)*n^3 + (-44609276629672691364758514795973470248112)*n^4 + (76086977893930064942002997562518797564542)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=10442849285290287838608775329733695307830294476627 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [4,13]) :=
  prime_covered_by_coeffs [4,13] [21,7,11] [6,0,10,15] [148570579,-152393637,266644286,-101646254,-366615385,-568638263,-576612235,-461799356,-627665111]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_127 (n : ℕ) : Certified n (cyclotomic n) (rem n) 127 (primeRows 127 [123]) :=
  prime_covered_by_coeffs [123] [57,18,44,54] [18,32,28,116,83] [101776698,76540708,-14238939,366591921,-461883464,-823952333,-1231325983,-1036140308,-1163161786,-793065576]
    prime_127 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_757 (n : ℕ) : Certified n (cyclotomic n) (rem n) 757 (primeRows 757 [680]) :=
  prime_covered_by_coeffs [680] [213,697,244,432] [117,197,730,269,280] [110986346,73032170,515009194,-594853501,-195971174,-1470265776,-738892770,-1591658415,-462216278,-448845504]
    prime_757 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_827 (n : ℕ) : Certified n (cyclotomic n) (rem n) 827 (primeRows 827 [557]) :=
  prime_covered_by_coeffs [557] [412,486,490,358] [367,612,278,7,287] [318669224,204535505,-262879000,-643380957,-546927771,-1211335736,-903234484,-776107482,-39360546,-421125088]
    prime_827 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_83777 (n : ℕ) : Certified n (cyclotomic n) (rem n) 83777 (primeRows 83777 [11366]) :=
  prime_covered_by_coeffs [11366] [54511,41476,53995,55505] [828,44736,63656,42635,58851] [7097169,376173004,153213798,-155579562,-366804482,-1331954389,-1185963881,-1708546106,-676438040,-852439901]
    prime_83777 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_170227 (n : ℕ) : Certified n (cyclotomic n) (rem n) 170227 (primeRows 170227 [105832]) :=
  prime_covered_by_coeffs [105832] [65939,71367,63862,50573] [15638,74938,51230,21061,148689] [65967851,248455555,-99696952,-189619656,89925460,-1099052563,-610115723,-1300495358,-223352119,-1059949375]
    prime_170227 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_11191573 (n : ℕ) : Certified n (cyclotomic n) (rem n) 11191573 (primeRows 11191573 [5321593]) :=
  prime_covered_by_coeffs [5321593] [5088765,9925228,10361993,10623635] [9639183,3796365,9769212,5731183,7339654] [618484273,-390810987,456177058,-1156050538,-257374605,-2433883559,-966754171,-1796635406,-676395576,-795827941]
    prime_11191573 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_11631313 (n : ℕ) : Certified n (cyclotomic n) (rem n) 11631313 (primeRows 11631313 [5462788]) :=
  prime_covered_by_coeffs [5462788] [4739786,1637352,866921,9949998] [4890501,6371305,7183364,11461632,6185797] [301928547,83652208,78679311,-142133071,-902412562,-1511206945,-1711028015,-1395182027,-1240361377,-645359412]
    prime_11631313 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_37010737 (n : ℕ) : Certified n (cyclotomic n) (rem n) 37010737 (primeRows 37010737 [15275348]) :=
  prime_covered_by_coeffs [15275348] [7545762,27982766,5805261,17829431] [11568953,25186870,18725696,31694474,33972811] [224463583,258442115,-109190253,-26138556,-671905443,-1569471242,-1690608784,-1657733696,-1116120674,-1113880183]
    prime_37010737 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_65919673 (n : ℕ) : Certified n (cyclotomic n) (rem n) 65919673 (primeRows 65919673 [50305290]) :=
  prime_covered_by_coeffs [50305290] [60772120,8660507,53650346,4152170] [9650253,3713124,57431975,57533127,65349443] [105124327,-67380768,597604260,-164834096,77223628,-1754864231,-974400517,-2180139799,-1142198106,-1202988772]
    prime_65919673 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 38608 57532 (primeRows 127 [123]) (primeRows 757 [680])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 96139 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 127 757 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_127 n) (cover_757 n)

private def merge_1 : List Row := combineWeighted 384556 79122398 merge_0 (primeRows 827 [557])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 79506953 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 96139 827 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_827 n)

private def merge_2 : List Row := combineWeighted 6524022535368 136831466114 merge_1 (primeRows 83777 [11366])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6660854001481 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 79506953 83777 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_83777 n)

private def merge_3 : List Row := combineWeighted 1145666888254732 1132711527221851456 merge_2 (primeRows 170227 [105832])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1133857194110106187 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 6660854001481 170227 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_170227 n)

private def merge_4 : List Row := combineWeighted 11432793206217223473927326 1256852353241199955634826 merge_3 (primeRows 11191573 [5321593])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 12689645559458423429562151 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 1133857194110106187 11191573 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_11191573 n)

private def merge_5 : List Row := combineWeighted 128884060157853326074240688835432 18713179203267707321530142398832 merge_4 (primeRows 11631313 [5462788])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 147597239361121033395770831234263 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 12689645559458423429562151 11631313 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_11631313 n)

private def merge_6 : List Row := combineWeighted 4481412914656633153701221700183761218772 981269693263865438477869446898932063060 merge_5 (primeRows 37010737 [15275348])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5462682607920498592179091147082693281831 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 147597239361121033395770831234263 37010737 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_37010737 n)

private def merge_7 : List Row := combineWeighted 178090368774389881456256070124288007677385398046 182007882442516595737149975728598037420210963218 merge_6 (primeRows 65919673 [50305290])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 360098251216906477193406045852886045097596361263 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 5462682607920498592179091147082693281831 65919673 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_65919673 n)

private def left_29 : List Row := combineWeighted 0 1 [( 29, 28 )] ([(1,0)])

private def chunk_29_0 : List Row := [(29,28)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_29_0 :
    (combineWeighted 1800491256084532385967030229264430225487981806316 8642358029205755452641745100469265082342312670312 chunk_29_0 (merge_7)).all (safe 6)=true := by
  decide +kernel

private theorem left_value_29 : left_29=chunk_29_0 := by decide +kernel

private theorem table_29 :
    (combineWeighted 1800491256084532385967030229264430225487981806316 8642358029205755452641745100469265082342312670312 left_29 (merge_7)).all (safe 6)=true := by
  rw [left_value_29]
  exact table_29_0

private theorem no_u_29 {n T : ℕ} (hUN : 29∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣10442849285290287838608775329733695307830294476627) (hCop : Nat.Coprime 29 T)
    (hn : 1<n) (hBelow : n<29*T) (hCut : 6*n^2<29*T) (hFifth : n^5<(29*T)^2) : False := by
  have hDiscard : T.Coprime 29 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 29∣29^1)
  have hSmall : T∣360098251216906477193406045852886045097596361263 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 29 1 by decide)
    (show Nat.Coprime 29 360098251216906477193406045852886045097596361263 by decide) (show Nat.Coprime 1 360098251216906477193406045852886045097596361263 by decide)
    (show CRTWeights 29 1 0 1 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 29 360098251216906477193406045852886045097596361263 1800491256084532385967030229264430225487981806316 8642358029205755452641745100469265082342312670312 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_one_block n) (cover_merge_7 n) (show 0<29 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_29 hn hBelow hCut hFifth

private def left_6959 : List Row := combineWeighted 194852 6960 [( 6959, 6958 )] ((primeRows 29 [4,13]))

private def chunk_6959_0 : List Row := [(6959,6958),(201811,167015),(201811,104384)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_6959_0 :
    (combineWeighted 71420446753356363060631381510278006640476871907458369 1251341422978750008247086009338779006714147355388925 chunk_6959_0 (merge_7)).all (safe 6)=true := by
  decide +kernel

private theorem left_value_6959 : left_6959=chunk_6959_0 := by decide +kernel

private theorem table_6959 :
    (combineWeighted 71420446753356363060631381510278006640476871907458369 1251341422978750008247086009338779006714147355388925 left_6959 (merge_7)).all (safe 6)=true := by
  rw [left_value_6959]
  exact table_6959_0

private theorem no_u_6959 {n T : ℕ} (hUN : 6959∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣10442849285290287838608775329733695307830294476627) 
    (hn : 1<n) (hBelow : n<6959*T) (hCut : 6*n^2<6959*T) (hFifth : n^5<(6959*T)^2) : False := by
  have hSmall : T∣10442849285290287838608775329733695307830294476627 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 6959 29 by decide)
    (show Nat.Coprime 6959 360098251216906477193406045852886045097596361263 by decide) (show Nat.Coprime 29 360098251216906477193406045852886045097596361263 by decide)
    (show CRTWeights 6959 29 194852 6960 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 201811 360098251216906477193406045852886045097596361263 71420446753356363060631381510278006640476871907458369 1251341422978750008247086009338779006714147355388925 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_29 n) (cover_merge_7 n) (show 0<6959 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_6959 hn hBelow hCut hFifth

private def left_201811 : List Row := combineWeighted 0 1 [( 201811, 201810 )] ([(1,0)])

private def chunk_201811_0 : List Row := [(201811,201810)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_201811_0 :
    (combineWeighted 71420446753356363060631381510278006640476871907458369 1251341422978750008247086009338779006714147355388925 chunk_201811_0 (merge_7)).all (safe 6)=true := by
  decide +kernel

private theorem left_value_201811 : left_201811=chunk_201811_0 := by decide +kernel

private theorem table_201811 :
    (combineWeighted 71420446753356363060631381510278006640476871907458369 1251341422978750008247086009338779006714147355388925 left_201811 (merge_7)).all (safe 6)=true := by
  rw [left_value_201811]
  exact table_201811_0

private theorem no_u_201811 {n T : ℕ} (hUN : 201811∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣10442849285290287838608775329733695307830294476627) (hCop : Nat.Coprime 201811 T)
    (hn : 1<n) (hBelow : n<201811*T) (hCut : 6*n^2<201811*T) (hFifth : n^5<(201811*T)^2) : False := by
  have hDiscard : T.Coprime 29 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 29∣201811^1)
  have hSmall : T∣360098251216906477193406045852886045097596361263 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 201811 1 by decide)
    (show Nat.Coprime 201811 360098251216906477193406045852886045097596361263 by decide) (show Nat.Coprime 1 360098251216906477193406045852886045097596361263 by decide)
    (show CRTWeights 201811 1 0 1 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 201811 360098251216906477193406045852886045097596361263 71420446753356363060631381510278006640476871907458369 1251341422978750008247086009338779006714147355388925 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_one_block n) (cover_merge_7 n) (show 0<201811 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_201811 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣201811)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(6*phase (n:ℤ)+1)^7+6^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 6*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-717811200)*(n:ℤ)^0 + (18758088)*(n:ℤ)^1 + (644607936)*(n:ℤ)^2 + (966950460)*(n:ℤ)^3 + (1142805132)*(n:ℤ)^4 + (1297794960)*(n:ℤ)^5 + (1215779544)*(n:ℤ)^6 + (726576480)*(n:ℤ)^7 + (9155160)*(n:ℤ)^8 + (-569384424)*(n:ℤ)^9 + (-793872576)*(n:ℤ)^10 + (-802164384)*(n:ℤ)^11 + (-727846560)*(n:ℤ)^12 + (-418972176)*(n:ℤ)^13 + (163784592)*(n:ℤ)^14 + (693308160)*(n:ℤ)^15 + (743813280)*(n:ℤ)^16 + (245923776)*(n:ℤ)^17 + (-310099104)*(n:ℤ)^18 + (-427345632)*(n:ℤ)^19 + (-160683264)*(n:ℤ)^20 + (113933952)*(n:ℤ)^21 + (151165440)*(n:ℤ)^22 + (25800768)*(n:ℤ)^23 + (-44743104)*(n:ℤ)^24 + (-19595520)*(n:ℤ)^25 + (5878656)*(n:ℤ)^26 + (3919104)*(n:ℤ)^27 + (-279936)*(n:ℤ)^28 + (-279936)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣10442849285290287838608775329733695307830294476627 := by exact_mod_cast bezout hF hR
  have hUC : u∣201811 := hU
  rcases two_prime_options prime_29 prime_6959 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_29 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth
  · subst u
    exact no_u_6959 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_201811 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase1q6

namespace A066023.NegativePhaseKernel.Phase5q6

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (-756974227)*n^0 + (-1420431726)*n^1 + (-1729405146)*n^2 + (-1695233904)*n^3 + (-1386442764)*n^4 + (-729642858)*n^5

private def remCoeffs : List ℤ := [-756974227,-1420431726,-1729405146,-1695233904,-1386442764,-729642858]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (6*phase n+5)^7+6^7=cyclotomic n*((757332288)*n^0 + (2178420264)*n^1 + (3153511872)*n^2 + (3438420300)*n^3 + (3124096668)*n^4 + (2225824272)*n^5 + (975298968)*n^6 + (-273121632)*n^7 + (-1337565096)*n^8 + (-1864212840)*n^9 + (-1696718016)*n^10 + (-1093048992)*n^11 + (-252909216)*n^12 + (488046384)*n^13 + (797772240)*n^14 + (741643776)*n^15 + (389787552)*n^16 + (-101570112)*n^17 + (-346677408)*n^18 + (-282338784)*n^19 + (-97977600)*n^20 + (90419328)*n^21 + (135489024)*n^22 + (27107136)*n^23 + (-43436736)*n^24 + (-19595520)*n^25 + (5878656)*n^26 + (3919104)*n^27 + (-279936)*n^28 + (-279936)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣18268890260074370446842146985723568525644957613 := by
  let U := (-18201704144644037416853310103898042676487110432)*n^0 + (101437308369789404765710733564148430353545594472)*n^1 + (247800499085911408962051984621375485597476295376)*n^2 + (282601991320181449281208795306160078086563690444)*n^3 + (153083197150753116215083185001880275714849964628)*n^4
  let V := (-48179440070577736940171223411575426335)*n^0 + (248455774349101767875203250842095267582)*n^1 + (-186837545041579655334516372315044622450)*n^2 + (94884613428648937056228919859594287020)*n^3 + (-221155782126887405984629388754434015376)*n^4 + (209805654194114124002133637004475792066)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=18268890260074370446842146985723568525644957613 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [5,13,22]) :=
  prime_covered_by_coeffs [5,13,22] [24,8] [22,9,15] [-574256260,-1312491948,-2144324555,-2557457521,-2472411142,-1860642632,-943566454,-377401478]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [8,27]) :=
  prime_covered_by_coeffs [8,27] [38,12,24] [15,10,30,1] [-264060781,-671539957,-1461735377,-2002150839,-2117478292,-1799895182,-1176394078,-541296012,-16968438]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_197 (n : ℕ) : Certified n (cyclotomic n) (rem n) 197 (primeRows 197 [161]) :=
  prime_covered_by_coeffs [161] [184,141,122,69] [91,91,106,185,18] [-349668296,-1005806811,-1862306717,-3057097201,-3757131612,-3643483800,-2833035522,-1849483576,-811877657,-66667875]
    prime_197 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_239 (n : ℕ) : Certified n (cyclotomic n) (rem n) 239 (primeRows 239 [195]) :=
  prime_covered_by_coeffs [195] [27,234,7,130] [133,187,202,111,116] [-421245071,-1382726359,-2713558206,-3848603427,-4586704600,-4416228438,-3369400056,-2083389693,-1011789615,-354136282]
    prime_239 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_281 (n : ℕ) : Certified n (cyclotomic n) (rem n) 281 (primeRows 281 [116]) :=
  prime_covered_by_coeffs [116] [21,272,189,30] [208,217,198,43,150] [-560322559,-1635990057,-2910430078,-3707063851,-4175419108,-3828146930,-2722967962,-1631214983,-851747535,-389489070]
    prime_281 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_617 (n : ℕ) : Certified n (cyclotomic n) (rem n) 617 (primeRows 617 [166]) :=
  prime_covered_by_coeffs [166] [260,255,79,301] [64,594,47,559,367] [-78519206,-876094524,-1604531869,-2634798234,-3644755582,-3951306415,-3372606335,-2320041429,-1485729096,-434001505]
    prime_617 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1009 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1009 (primeRows 1009 [615]) :=
  prime_covered_by_coeffs [615] [980,188,814,649] [897,236,818,481,408] [-672949336,-1439814843,-2483353042,-3423966484,-4014312105,-3746056977,-2802091875,-1937940793,-908450805,-295038935]
    prime_1009 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_4271 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4271 (primeRows 4271 [2528]) :=
  prime_covered_by_coeffs [2528] [3610,3801,1546,560] [2628,3265,1601,266,2902] [-465775758,-1452684483,-2433739650,-2944755055,-3400108163,-3217143801,-2358146745,-1511711725,-987483470,-495767636]
    prime_4271 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_10459 (n : ℕ) : Certified n (cyclotomic n) (rem n) 10459 (primeRows 10459 [5609]) :=
  prime_covered_by_coeffs [5609] [6316,8003,876,463] [546,4086,1187,8729,6689] [-39516963,-369877848,-731108868,-1557092229,-2600523619,-3123900766,-2963258060,-2324100252,-1495646635,-466639361]
    prime_10459 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_48847 (n : ℕ) : Certified n (cyclotomic n) (rem n) 48847 (primeRows 48847 [38733]) :=
  prime_covered_by_coeffs [38733] [23023,25979,7357,8788] [47247,14603,41173,23121,5688] [-732179279,-1600205384,-2735452930,-3712298732,-4066023121,-3533124191,-2390552995,-1468667860,-506810223,-84963428]
    prime_48847 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_52067 (n : ℕ) : Certified n (cyclotomic n) (rem n) 52067 (primeRows 52067 [9535]) :=
  prime_covered_by_coeffs [9535] [22910,13932,37918,44307] [42142,4564,41692,25760,46186] [-612679967,-1216022897,-2130393752,-3035585839,-4029784907,-4185137655,-3546914421,-2773947197,-1590831919,-647229243]
    prime_52067 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_668417 (n : ℕ) : Certified n (cyclotomic n) (rem n) 668417 (primeRows 668417 [453249]) :=
  prime_covered_by_coeffs [453249] [604819,142744,207726,535370] [552017,15167,414920,220161,290789] [-625152623,-1190250231,-1930364539,-2570325944,-3054171002,-2873929565,-2187924169,-1647084696,-843487234,-317424776]
    prime_668417 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_23422393 (n : ℕ) : Certified n (cyclotomic n) (rem n) 23422393 (primeRows 23422393 [804466]) :=
  prime_covered_by_coeffs [804466] [14175305,11305484,2854336,9257802] [488318,11433967,17935459,12853711,7611070] [-15781655,-399141143,-1309104042,-2382668480,-3206211735,-3400759093,-2910115547,-1870430492,-850934888,-237096306]
    prime_23422393 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 87 1161 (primeRows 29 [5,13,22]) (primeRows 43 [8,27])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1247 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 29 43 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_43 n)

private def merge_1 : List Row := combineWeighted 120959 124701 merge_0 (primeRows 197 [161])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 245659 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 1247 197 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_197 n)

private def merge_2 : List Row := combineWeighted 51588390 7124112 merge_1 (primeRows 239 [195])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 58712501 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 245659 239 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_239 n)

private def merge_3 : List Row := combineWeighted 144996 28382 (primeRows 281 [116]) (primeRows 617 [166])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 173377 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 281 617 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_281 n) (cover_617 n)

private def merge_4 : List Row := combineWeighted 10229243 164708151 merge_3 (primeRows 1009 [615])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 174937393 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 173377 1009 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_1009 n)

private def merge_5 : List Row := combineWeighted 167415085101 579742520403 merge_4 (primeRows 4271 [2528])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 747157605503 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 174937393 4271 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_4271 n)

private def merge_6 : List Row := combineWeighted 2084569719353370 5729951676602508 merge_5 (primeRows 10459 [5609])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 7814521395955877 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 747157605503 10459 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_10459 n)

private def merge_7 : List Row := combineWeighted 351340881962176229920 30375044666080493900 merge_6 (primeRows 48847 [38733])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 381715926628256723819 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 7814521395955877 48847 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_48847 n)

private def merge_8 : List Row := combineWeighted 6912493715311101011638271 12962309436442341827445603 merge_7 (primeRows 52067 [9535])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 19874803151753442839083873 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 381715926628256723819 52067 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_52067 n)

private def merge_9 : List Row := combineWeighted 9368405836445172104501804299883 3916250461840408897670120839159 merge_8 (primeRows 668417 [453249])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 13284656298285581002171925139041 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 19874803151753442839083873 668417 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_668417 n)

private def merge_10 : List Row := combineWeighted 227633050634093870467551013274847401435 83525390054276233998653670898350543679 merge_9 (primeRows 23422393 [804466])

private theorem cover_merge_10 (n : ℕ) : Certified n (cyclotomic n) (rem n) 311158440688370104466204684173197945113 merge_10 :=
  combine_certified_weighted (show Nat.Coprime 13284656298285581002171925139041 23422393 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_9 n) (cover_23422393 n)

private def left_55987 : List Row := combineWeighted 90358539040 3196778254448 [( 55987, 55986 )] (merge_2)

private def chunk_55987_0 : List Row := [(55987,55986),(13380893,6102582),(11029439,10413581)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_0 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_0 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_3 : List Row := [(2636035921,2227330820),(2407441,503882),(575378399,46245261)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_3 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_3 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_6 : List Row := [(474265877,197914044),(113349544603,57584085161),(2407441,1567635)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_6 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_6 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_9 : List Row := [(575378399,32864368),(474265877,54531337),(113349544603,89216516213)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_9 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_9 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_12 : List Row := [(1623623,783817),(388045897,46245261),(319853731,219972922)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_12 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_12 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_15 : List Row := [(76445041709,10135438583),(69815789,46245261),(16685973571,46245261)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_15 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_15 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_18 : List Row := [(13753710433,12054560969),(3287136793487,851030897382),(69815789,68975983)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_18 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_18 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_21 : List Row := [(16685973571,15568081141),(13753710433,13333975893),(3287136793487,315915605419)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_21 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_21 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_24 : List Row := [(1623623,1287700),(388045897,340624907),(319853731,43501898)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_24 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_24 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_27 : List Row := [(76445041709,25951654109),(69815789,2911323),(16685973571,8101542847)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_27 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_27 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_30 : List Row := [(13753710433,13477358600),(3287136793487,2777973155633),(69815789,25642045)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_30 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_30 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_33 : List Row := [(16685973571,6937405156),(13753710433,1003063091),(3287136793487,2242857863670)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_33 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_33 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_36 : List Row := [(1623623,839804),(388045897,380767586),(319853731,164825727)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_36 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_36 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_39 : List Row := [(76445041709,62856157003),(69815789,41430379),(16685973571,4649272453)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_39 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_39 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_42 : List Row := [(13753710433,3043509306),(3287136793487,2891322700236),(69815789,64161101)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_42 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_42 (merge_10)).all (safe 6)=true := by
  decide +kernel

private def chunk_55987_45 : List Row := [(16685973571,3485134762),(13753710433,4322924230),(3287136793487,2356207408273)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_55987_45 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 chunk_55987_45 (merge_10)).all (safe 6)=true := by
  decide +kernel

private theorem left_value_55987 : left_55987=chunk_55987_0 ++ chunk_55987_3 ++ chunk_55987_6 ++ chunk_55987_9 ++ chunk_55987_12 ++ chunk_55987_15 ++ chunk_55987_18 ++ chunk_55987_21 ++ chunk_55987_24 ++ chunk_55987_27 ++ chunk_55987_30 ++ chunk_55987_33 ++ chunk_55987_36 ++ chunk_55987_39 ++ chunk_55987_42 ++ chunk_55987_45 := by decide +kernel

private theorem table_55987 :
    (combineWeighted 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 left_55987 (merge_10)).all (safe 6)=true := by
  rw [left_value_55987]
  simp only [weighted_append,List.all_append,table_55987_0,table_55987_3,table_55987_6,table_55987_9,table_55987_12,table_55987_15,table_55987_18,table_55987_21,table_55987_24,table_55987_27,table_55987_30,table_55987_33,table_55987_36,table_55987_39,table_55987_42,table_55987_45,Bool.true_and]

private theorem no_u_55987 {n T : ℕ} (hUN : 55987∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣18268890260074370446842146985723568525644957613) 
    (hn : 1<n) (hBelow : n<55987*T) (hCut : 6*n^2<55987*T) (hFifth : n^5<(55987*T)^2) : False := by
  have hSmall : T∣18268890260074370446842146985723568525644957613 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 55987 58712501 by decide)
    (show Nat.Coprime 55987 311158440688370104466204684173197945113 by decide) (show Nat.Coprime 58712501 311158440688370104466204684173197945113 by decide)
    (show CRTWeights 55987 58712501 90358539040 3196778254448 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 3287136793487 311158440688370104466204684173197945113 227756778387895938721342571689378560200009174017599 795063580602887839486008711600326870845275067861433 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_2 n) (cover_merge_10 n) (show 0<55987 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_55987 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣55987)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(6*phase (n:ℤ)+5)^7+6^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 6*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((757332288)*(n:ℤ)^0 + (2178420264)*(n:ℤ)^1 + (3153511872)*(n:ℤ)^2 + (3438420300)*(n:ℤ)^3 + (3124096668)*(n:ℤ)^4 + (2225824272)*(n:ℤ)^5 + (975298968)*(n:ℤ)^6 + (-273121632)*(n:ℤ)^7 + (-1337565096)*(n:ℤ)^8 + (-1864212840)*(n:ℤ)^9 + (-1696718016)*(n:ℤ)^10 + (-1093048992)*(n:ℤ)^11 + (-252909216)*(n:ℤ)^12 + (488046384)*(n:ℤ)^13 + (797772240)*(n:ℤ)^14 + (741643776)*(n:ℤ)^15 + (389787552)*(n:ℤ)^16 + (-101570112)*(n:ℤ)^17 + (-346677408)*(n:ℤ)^18 + (-282338784)*(n:ℤ)^19 + (-97977600)*(n:ℤ)^20 + (90419328)*(n:ℤ)^21 + (135489024)*(n:ℤ)^22 + (27107136)*(n:ℤ)^23 + (-43436736)*(n:ℤ)^24 + (-19595520)*(n:ℤ)^25 + (5878656)*(n:ℤ)^26 + (3919104)*(n:ℤ)^27 + (-279936)*(n:ℤ)^28 + (-279936)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣18268890260074370446842146985723568525644957613 := by exact_mod_cast bezout hF hR
  have hUC : u∣55987 := hU
  have hOnly : u=55987 := ((Nat.dvd_prime prime_55987).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_55987 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase5q6

namespace A066023.NegativePhaseKernel.Phase1q7

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (2157553007)*n^0 + (-2126449031)*n^1 + (369937897)*n^2 + (-3026243626)*n^3 + (-149603223)*n^4 + (-3553072908)*n^5

private def remCoeffs : List ℤ := [2157553007,-2126449031,369937897,-3026243626,-149603223,-3553072908]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (7*phase n+1)^7+7^7=cyclotomic n*((-2156729463)*n^0 + (-30280383)*n^1 + (1756512261)*n^2 + (2656320968)*n^3 + (3175986205)*n^4 + (3703602525)*n^5 + (3557796998)*n^6 + (2176007092)*n^7 + (95132422)*n^8 + (-1573399310)*n^9 + (-2217750878)*n^10 + (-2281516636)*n^11 + (-2158237291)*n^12 + (-1330173208)*n^13 + (394443483)*n^14 + (2026033429)*n^15 + (2229683848)*n^16 + (762836116)*n^17 + (-908720876)*n^18 + (-1272726882)*n^19 + (-479302026)*n^20 + (337652630)*n^21 + (446360306)*n^22 + (75765956)*n^23 + (-131766880)*n^24 + (-57648010)*n^25 + (17294403)*n^26 + (11529602)*n^27 + (-823543)*n^28 + (-823543)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣30445572665187931500983322522858277341816703822 := by
  let U := (-195056236185358910816303131182262827082206159011)*n^0 + (416464885094163853603388040127150332960995267700)*n^1 + (-216490737396589754190538828574893000563199795866)*n^2 + (156503323140997772622671881717696160217645974103)*n^3 + (247353583302505476204726883416931472959995745932)*n^4
  let V := (104517389894442969909052368280989865119)*n^0 + (-180422088149343585870854390855782634146)*n^1 + (188031783889546396147706453509252309044)*n^2 + (-93455467224797275870491298899453543980)*n^3 + (-28500726319480757132773814149424698137)*n^4 + (69616804863635372439345081802901037729)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=30445572665187931500983322522858277341816703822 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (2157553007)*x^0 + (-2126449031)*x^1 + (369937897)*x^2 + (-3026243626)*x^3 + (-149603223)*x^4 + (-3553072908)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [5,13,22]) :=
  prime_covered_by_coeffs [5,13,22] [24,8] [7,20,14] [520788707,974686774,-335643903,-1501904617,-1944584983,-2421758124,-2522617354,-1715276576]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [2,22,39]) :=
  prime_covered_by_coeffs [2,22,39] [23,5] [14,18,10] [702459159,210829458,-267940043,-1324953929,-1229475614,-1923216628,-1522124292,-826296025]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_127 (n : ℕ) : Certified n (cyclotomic n) (rem n) 127 (primeRows 127 [111]) :=
  prime_covered_by_coeffs [111] [40,67,16,45] [118,18,49,64,43] [2004655551,-1669960878,874777060,-2492523431,-766272184,-5023643163,-1961087660,-2470894918,-1841177990,-1203008937]
    prime_127 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_421 (n : ℕ) : Certified n (cyclotomic n) (rem n) 421 (primeRows 421 [388]) :=
  prime_covered_by_coeffs [388] [61,108,42,103] [14,141,126,190,21] [71747607,651887619,-54153216,360561345,-1759855877,-1013090264,-2582068597,-1281859655,-1610986984,-177231665]
    prime_421 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_13567 (n : ℕ) : Certified n (cyclotomic n) (rem n) 13567 (primeRows 13567 [8654]) :=
  prime_covered_by_coeffs [8654] [2496,9240,5305,5342] [9353,6057,8870,7705,11994] [1487402763,-502718303,716269075,-2086047009,-512600167,-6164596209,-3075706877,-5083306226,-2150126617,-3141118630]
    prime_13567 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_24809 (n : ℕ) : Certified n (cyclotomic n) (rem n) 24809 (primeRows 24809 [16545]) :=
  prime_covered_by_coeffs [16545] [1328,1106,6202,18703] [22331,13575,11984,14799,9310] [1942049910,-733481851,211643066,-2261714607,-2070668377,-5319181265,-3682819435,-2941204078,-2175610947,-1333351153]
    prime_24809 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_44129 (n : ℕ) : Certified n (cyclotomic n) (rem n) 44129 (primeRows 44129 [40435]) :=
  prime_covered_by_coeffs [40435] [2233,27908,39984,38182] [27877,41605,11272,35558,39463] [1362960983,690837618,-1220018937,-367612930,-2637181343,-4762103833,-5495711154,-3734380598,-2996758559,-3177387118]
    prime_44129 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_48679 (n : ℕ) : Certified n (cyclotomic n) (rem n) 48679 (primeRows 48679 [20722]) :=
  prime_covered_by_coeffs [20722] [15292,32218,43045,643] [33232,20865,22021,24826,28166] [1472910322,-526896828,317116045,-1768986568,-1068004083,-4900420843,-2919927119,-3434611354,-1898607456,-2055832115]
    prime_48679 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_950867 (n : ℕ) : Certified n (cyclotomic n) (rem n) 950867 (primeRows 950867 [118577]) :=
  prime_covered_by_coeffs [118577] [740219,291131,67529,453306] [310448,879068,780553,826490,518222] [704418196,1300375297,-73998092,-516266628,-3215338468,-4619912167,-5836374674,-4696001974,-3169851209,-1936422810]
    prime_950867 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_3559697 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3559697 (primeRows 3559697 [3088187]) :=
  prime_covered_by_coeffs [3088187] [3182229,385305,3201336,3385805] [2528070,3434015,2615227,3531501,2897508] [1532277898,571188330,-203539258,-1214128550,-3107267733,-6254868829,-6238687288,-5222068409,-3646702813,-2892116147]
    prime_3559697 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_93293257 (n : ℕ) : Certified n (cyclotomic n) (rem n) 93293257 (primeRows 93293257 [11191578]) :=
  prime_covered_by_coeffs [11191578] [54429207,73703279,54249051,76436712] [85648647,766822,34476906,92027332,77335852] [1980759402,-1934470176,1119478814,-1432788781,-334588176,-5779329509,-2763008855,-3969243728,-3628874409,-2945335272]
    prime_93293257 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 87 1161 (primeRows 29 [5,13,22]) (primeRows 43 [2,22,39])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1247 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 29 43 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_43 n)

private def merge_1 : List Row := combineWeighted 128 127 rows_2 (primeRows 127 [111])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 254 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 2 127 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_127 n)

private def merge_2 : List Row := combineWeighted 30734 76201 merge_1 (primeRows 421 [388])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 106934 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 254 421 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_421 n)

private def merge_3 : List Row := combineWeighted 739876346 710897233 merge_2 (primeRows 13567 [8654])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1450773578 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 106934 13567 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_13567 n)

private def merge_4 : List Row := combineWeighted 17708142293068 18284099403535 merge_3 (primeRows 24809 [16545])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 35992241696602 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 1450773578 24809 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_24809 n)

private def merge_5 : List Row := combineWeighted 575947851629025204 1012353782200324455 merge_4 (primeRows 44129 [40435])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1588301633829349658 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 35992241696602 44129 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_44129 n)

private def merge_6 : List Row := combineWeighted 7785854609031472023516 69531080624147439978267 merge_5 (primeRows 48679 [20722])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 77316935233178912001782 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 1588301633829349658 48679 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_48679 n)

private def merge_7 : List Row := combineWeighted 38420563406876964488661516786 35097558847490168029736928209 merge_6 (primeRows 950867 [118577])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 73518122254367132518398444994 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 77316935233178912001782 950867 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_950867 n)

private def merge_8 : List Row := combineWeighted 113258637311454303469748798029286676 148443601923049615054596591420520143 merge_7 (primeRows 3559697 [3088187])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 261702239234503918524345389449806818 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 73518122254367132518398444994 3559697 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_3559697 n)

private def merge_9 : List Row := combineWeighted 15248342671237605316739508461682444057588 24399805919708819733082075666244233627968639 merge_8 (primeRows 93293257 [11191578])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 24415054262380057338398815174705916072026226 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 261702239234503918524345389449806818 93293257 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_93293257 n)

private def left_543607 : List Row := combineWeighted 23918708 653959222 [( 543607, 543606 )] (merge_0)

private def chunk_543607_0 : List Row := [(543607,543606),(23375101,1630820),(23375101,12502960)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_543607_0 :
    (combineWeighted 2301674502034223649488995610451778547026438973351309 14248751917770592229966045396231641023926513941214646 chunk_543607_0 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_543607_3 : List Row := [(23375101,21744279),(15764603,1630820),(677877929,1630820)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_543607_3 :
    (combineWeighted 2301674502034223649488995610451778547026438973351309 14248751917770592229966045396231641023926513941214646 chunk_543607_3 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_543607_6 : List Row := [(677877929,269629071),(677877929,395745895),(15764603,3805248)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_543607_6 :
    (combineWeighted 2301674502034223649488995610451778547026438973351309 14248751917770592229966045396231641023926513941214646 chunk_543607_6 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_543607_9 : List Row := [(677877929,492507941),(677877929,82628263),(677877929,208745087)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_543607_9 :
    (combineWeighted 2301674502034223649488995610451778547026438973351309 14248751917770592229966045396231641023926513941214646 chunk_543607_9 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_543607_12 : List Row := [(15764603,14133781),(677877929,282132032),(677877929,550130283)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_543607_12 :
    (combineWeighted 2301674502034223649488995610451778547026438973351309 14248751917770592229966045396231641023926513941214646 chunk_543607_12 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_543607_15 : List Row := [(677877929,676247107)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_543607_15 :
    (combineWeighted 2301674502034223649488995610451778547026438973351309 14248751917770592229966045396231641023926513941214646 chunk_543607_15 (merge_9)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_543607 : left_543607=chunk_543607_0 ++ chunk_543607_3 ++ chunk_543607_6 ++ chunk_543607_9 ++ chunk_543607_12 ++ chunk_543607_15 := by decide +kernel

private theorem table_543607 :
    (combineWeighted 2301674502034223649488995610451778547026438973351309 14248751917770592229966045396231641023926513941214646 left_543607 (merge_9)).all (safe 7)=true := by
  rw [left_value_543607]
  simp only [weighted_append,List.all_append,table_543607_0,table_543607_3,table_543607_6,table_543607_9,table_543607_12,table_543607_15,Bool.true_and]

private theorem no_u_543607 {n T : ℕ} (hUN : 543607∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣30445572665187931500983322522858277341816703822) 
    (hn : 1<n) (hBelow : n<543607*T) (hCut : 7*n^2<543607*T) (hFifth : n^5<(543607*T)^2) : False := by
  have hSmall : T∣30445572665187931500983322522858277341816703822 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 543607 1247 by decide)
    (show Nat.Coprime 543607 24415054262380057338398815174705916072026226 by decide) (show Nat.Coprime 1247 24415054262380057338398815174705916072026226 by decide)
    (show CRTWeights 543607 1247 23918708 653959222 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 677877929 24415054262380057338398815174705916072026226 2301674502034223649488995610451778547026438973351309 14248751917770592229966045396231641023926513941214646 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_9 n) (show 0<543607 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_543607 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣543607)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(7*phase (n:ℤ)+1)^7+7^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 7*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-2156729463)*(n:ℤ)^0 + (-30280383)*(n:ℤ)^1 + (1756512261)*(n:ℤ)^2 + (2656320968)*(n:ℤ)^3 + (3175986205)*(n:ℤ)^4 + (3703602525)*(n:ℤ)^5 + (3557796998)*(n:ℤ)^6 + (2176007092)*(n:ℤ)^7 + (95132422)*(n:ℤ)^8 + (-1573399310)*(n:ℤ)^9 + (-2217750878)*(n:ℤ)^10 + (-2281516636)*(n:ℤ)^11 + (-2158237291)*(n:ℤ)^12 + (-1330173208)*(n:ℤ)^13 + (394443483)*(n:ℤ)^14 + (2026033429)*(n:ℤ)^15 + (2229683848)*(n:ℤ)^16 + (762836116)*(n:ℤ)^17 + (-908720876)*(n:ℤ)^18 + (-1272726882)*(n:ℤ)^19 + (-479302026)*(n:ℤ)^20 + (337652630)*(n:ℤ)^21 + (446360306)*(n:ℤ)^22 + (75765956)*(n:ℤ)^23 + (-131766880)*(n:ℤ)^24 + (-57648010)*(n:ℤ)^25 + (17294403)*(n:ℤ)^26 + (11529602)*(n:ℤ)^27 + (-823543)*(n:ℤ)^28 + (-823543)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣30445572665187931500983322522858277341816703822 := by exact_mod_cast bezout hF hR
  have hUC : u∣543607 := hU
  have hOnly : u=543607 := ((Nat.dvd_prime prime_543607).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_543607 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase1q7

namespace A066023.NegativePhaseKernel.Phase2q7

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (1803938656)*n^0 + (-2411200428)*n^1 + (-301278460)*n^2 + (-3552784298)*n^3 + (-765205560)*n^4 + (-3618780046)*n^5

private def remCoeffs : List ℤ := [1803938656,-2411200428,-301278460,-3552784298,-765205560,-3618780046]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (7*phase n+2)^7+7^7=cyclotomic n*((-1803114985)*n^0 + (608088579)*n^1 + (2712518088)*n^2 + (3854363030)*n^3 + (4319667226)*n^4 + (4391356970)*n^5 + (3645419092)*n^6 + (1884376830)*n^7 + (-395408685)*n^8 + (-2230413752)*n^9 + (-2904821038)*n^10 + (-2699052937)*n^11 + (-2020117365)*n^12 + (-747222413)*n^13 + (897040011)*n^14 + (2098858160)*n^15 + (1985326875)*n^16 + (529655798)*n^17 + (-930368292)*n^18 + (-1179901821)*n^19 + (-439771962)*n^20 + (322828856)*n^21 + (436477790)*n^22 + (76589499)*n^23 + (-130943337)*n^24 + (-57648010)*n^25 + (17294403)*n^26 + (11529602)*n^27 + (-823543)*n^28 + (-823543)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣7333037381505849650232411336537125528188196281143746 := by
  let U := (-24083745126694254421715294248640667015062818269149438)*n^0 + (57738348969996634300340079411172743590034570556981242)*n^1 + (4497968063481279805557335809139154610288549184591468)*n^2 + (9844495463453154798316439932501521494905246419802320)*n^3 + (80159316469666677983376547117477045072854995496957962)*n^4
  let V := (17415660118877182080823321292128124640204514)*n^0 + (-22079158197357070444273605481101549964124123)*n^1 + (16260981769416258098573289809538082388173093)*n^2 + (4025621221184955169727068543864344905999544)*n^3 + (-24114433311712439209225213701446615514811847)*n^4 + (22150922534866513404936727430346023598267347)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=7333037381505849650232411336537125528188196281143746 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (1803938656)*x^0 + (-2411200428)*x^1 + (-301278460)*x^2 + (-3552784298)*x^3 + (-765205560)*x^4 + (-3618780046)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [13]) :=
  prime_covered_by_coeffs [13] [11,18,22,14] [9,12,18,15,3] [559843032,-1846206,28447743,-1790790623,-2955153943,-4050151127,-3841195189,-3009464728,-1950941978,-374356556]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [32]) :=
  prime_covered_by_coeffs [32] [39,23,42,30] [20,32,31,30,26] [839041237,220977405,-633997314,-2356410472,-3808522064,-6482047838,-5905560528,-5290947441,-2987412696,-2188099562]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_281 (n : ℕ) : Certified n (cyclotomic n) (rem n) 281 (primeRows 281 [202]) :=
  prime_covered_by_coeffs [202] [53,2,270,56] [158,123,207,126,234] [1014314263,-566139548,104041469,-3096866149,-1786296073,-7129878531,-3991663621,-5967455146,-2259873262,-3013503668]
    prime_281 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_631 (n : ℕ) : Certified n (cyclotomic n) (rem n) 631 (primeRows 631 [190]) :=
  prime_covered_by_coeffs [190] [173,85,307,3] [549,241,597,627,141] [1569512397,-1408874515,523692869,-3694934718,-4300553766,-7640281880,-5703692120,-4978031949,-3766828958,-808633893]
    prime_631 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_3011 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3011 (primeRows 3011 [157]) :=
  prime_covered_by_coeffs [157] [2781,2963,632,1860] [2512,2301,68,1823,1338] [1504979710,-633036409,-2053243390,-2156498622,-4018461784,-4937934110,-5067646370,-2123770231,-2531013306,-1608079608]
    prime_3011 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_8933 (n : ℕ) : Certified n (cyclotomic n) (rem n) 8933 (primeRows 8933 [1351]) :=
  prime_covered_by_coeffs [1351] [6383,8090,4220,5006] [6613,3411,7322,8777,4279] [1335435614,-1096164074,334879629,-2949049965,-3675010091,-7334203841,-5644067185,-5419823206,-3922125496,-1733433316]
    prime_8933 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_11467 (n : ℕ) : Certified n (cyclotomic n) (rem n) 11467 (primeRows 11467 [4738]) :=
  prime_covered_by_coeffs [4738] [1592,1389,8815,6809] [10596,2595,1073,7601,9027] [1666916718,-1819818516,-655252942,-2380971515,-1717471471,-5947358785,-3482702877,-3642649543,-3001121280,-2848759699]
    prime_11467 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_56197 (n : ℕ) : Certified n (cyclotomic n) (rem n) 56197 (primeRows 56197 [42993]) :=
  prime_covered_by_coeffs [42993] [54631,33017,47622,3763] [50434,2654,33372,31099,35078] [1618944824,-2078737819,686994628,-3636254761,-1241758339,-7065385581,-2779453829,-4790071054,-2480244875,-2258831725]
    prime_56197 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_734189 (n : ℕ) : Certified n (cyclotomic n) (rem n) 734189 (primeRows 734189 [688828]) :=
  prime_covered_by_coeffs [688828] [309261,200631,704511,430983] [730762,708784,31356,512764,427514] [1795518349,-658428267,-2550595055,-2670146122,-4837929258,-6106792930,-6182969002,-2757744065,-2972962304,-2107194649]
    prime_734189 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_736429 (n : ℕ) : Certified n (cyclotomic n) (rem n) 736429 (primeRows 736429 [584327]) :=
  prime_covered_by_coeffs [584327] [536870,259186,15743,7974] [612291,105468,169204,483078,520186] [1499853217,-1746398525,-181335797,-2367716055,-1521701751,-5835471131,-3237425611,-3842970175,-2914336951,-2556171358]
    prime_736429 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_33912817 (n : ℕ) : Certified n (cyclotomic n) (rem n) 33912817 (primeRows 33912817 [16265764]) :=
  prime_covered_by_coeffs [16265764] [25075041,27373801,13036380,21680550] [12483309,11240459,33733252,19203131,30584019] [664029877,-289644517,884290020,-2784592436,-1497405228,-7464796236,-4244074126,-7236968379,-2739228908,-3263569572]
    prime_33912817 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_52176881 (n : ℕ) : Certified n (cyclotomic n) (rem n) 52176881 (primeRows 52176881 [8573021]) :=
  prime_covered_by_coeffs [8573021] [11751241,4598887,28653711,43603398] [49020682,6765566,35745942,4574579,21467409] [1694817734,-2031436555,640158529,-4870674415,-855193229,-6951549747,-1428913491,-4008025480,-632107081,-1488893736]
    prime_52176881 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 87 1161 (primeRows 29 [13]) (primeRows 43 [32])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1247 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 29 43 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_43 n)

private def merge_1 : List Row := combineWeighted 19952 330456 merge_0 (primeRows 281 [202])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 350407 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 1247 281 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_281 n)

private def merge_2 : List Row := combineWeighted 632 631 rows_2 (primeRows 631 [190])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1262 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 2 631 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_631 n)

private def merge_3 : List Row := combineWeighted 3074232 725651 merge_2 (primeRows 3011 [157])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3799882 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 1262 3011 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_3011 n)

private def merge_4 : List Row := combineWeighted 17270463690 16673882217 merge_3 (primeRows 8933 [1351])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 33944345906 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 3799882 8933 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_8933 n)

private def merge_5 : List Row := combineWeighted 43041430608808 346198383895295 merge_4 (primeRows 11467 [4738])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 389239814504102 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 33944345906 11467 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_11467 n)

private def merge_6 : List Row := combineWeighted 3008434526302204358 18865675329384815737 merge_5 (primeRows 56197 [42993])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 21874109855687020094 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 389239814504102 56197 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_56197 n)

private def merge_7 : List Row := combineWeighted 9442921980040952452459236 6616808860796045143334531 merge_6 (primeRows 734189 [688828])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 16059730840836997595793766 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 21874109855687020094 734189 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_734189 n)

private def merge_8 : List Row := combineWeighted 116176092902614840607972103244 11710675430484134461864835198371 merge_7 (primeRows 736429 [584327])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 11826851523386749302472807301614 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 16059730840836997595793766 736429 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_736429 n)

private def merge_9 : List Row := combineWeighted 329265861949800589104970475756032821876 71815989448985460214667485739866564763 merge_8 (primeRows 33912817 [16265764])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 401081851398786049319637961495899386638 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 11826851523386749302472807301614 33912817 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_33912817 n)

private def merge_10 : List Row := combineWeighted 18428981904968375973199701228922577270931192116 2498218126725767266611179651131547013652723963 merge_9 (primeRows 52176881 [8573021])

private theorem cover_merge_10 (n : ℕ) : Certified n (cyclotomic n) (rem n) 20927200031694143239810880880054124284583916078 merge_10 :=
  combine_certified_weighted (show Nat.Coprime 401081851398786049319637961495899386638 52176881 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_9 n) (cover_52176881 n)

private def left_372709 : List Row := combineWeighted 15489040622 115110801942 [( 372709, 372708 )] (merge_1)

private def chunk_372709_0 : List Row := [(372709,372708),(104731229,34289227),(16026487,5590634)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_372709_0 :
    (combineWeighted 688589261375785906196099646768657465516743342643795026943 2044499768047877811092372150060758052968751105105009400972 chunk_372709_0 (merge_10)).all (safe 7)=true := by
  decide +kernel

private def chunk_372709_3 : List Row := [(4503442847,662676601),(10808561,5217925),(3037205641,2966763639)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_372709_3 :
    (combineWeighted 688589261375785906196099646768657465516743342643795026943 2044499768047877811092372150060758052968751105105009400972 chunk_372709_3 (merge_10)).all (safe 7)=true := by
  decide +kernel

private def chunk_372709_6 : List Row := [(464768123,37643608),(130599842563,63710876459)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_372709_6 :
    (combineWeighted 688589261375785906196099646768657465516743342643795026943 2044499768047877811092372150060758052968751105105009400972 chunk_372709_6 (merge_10)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_372709 : left_372709=chunk_372709_0 ++ chunk_372709_3 ++ chunk_372709_6 := by decide +kernel

private theorem table_372709 :
    (combineWeighted 688589261375785906196099646768657465516743342643795026943 2044499768047877811092372150060758052968751105105009400972 left_372709 (merge_10)).all (safe 7)=true := by
  rw [left_value_372709]
  simp only [weighted_append,List.all_append,table_372709_0,table_372709_3,table_372709_6,Bool.true_and]

private theorem no_u_372709 {n T : ℕ} (hUN : 372709∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣7333037381505849650232411336537125528188196281143746) 
    (hn : 1<n) (hBelow : n<372709*T) (hCut : 7*n^2<372709*T) (hFifth : n^5<(372709*T)^2) : False := by
  have hSmall : T∣7333037381505849650232411336537125528188196281143746 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 372709 350407 by decide)
    (show Nat.Coprime 372709 20927200031694143239810880880054124284583916078 by decide) (show Nat.Coprime 350407 20927200031694143239810880880054124284583916078 by decide)
    (show CRTWeights 372709 350407 15489040622 115110801942 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 130599842563 20927200031694143239810880880054124284583916078 688589261375785906196099646768657465516743342643795026943 2044499768047877811092372150060758052968751105105009400972 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_1 n) (cover_merge_10 n) (show 0<372709 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_372709 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣372709)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(7*phase (n:ℤ)+2)^7+7^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 7*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-1803114985)*(n:ℤ)^0 + (608088579)*(n:ℤ)^1 + (2712518088)*(n:ℤ)^2 + (3854363030)*(n:ℤ)^3 + (4319667226)*(n:ℤ)^4 + (4391356970)*(n:ℤ)^5 + (3645419092)*(n:ℤ)^6 + (1884376830)*(n:ℤ)^7 + (-395408685)*(n:ℤ)^8 + (-2230413752)*(n:ℤ)^9 + (-2904821038)*(n:ℤ)^10 + (-2699052937)*(n:ℤ)^11 + (-2020117365)*(n:ℤ)^12 + (-747222413)*(n:ℤ)^13 + (897040011)*(n:ℤ)^14 + (2098858160)*(n:ℤ)^15 + (1985326875)*(n:ℤ)^16 + (529655798)*(n:ℤ)^17 + (-930368292)*(n:ℤ)^18 + (-1179901821)*(n:ℤ)^19 + (-439771962)*(n:ℤ)^20 + (322828856)*(n:ℤ)^21 + (436477790)*(n:ℤ)^22 + (76589499)*(n:ℤ)^23 + (-130943337)*(n:ℤ)^24 + (-57648010)*(n:ℤ)^25 + (17294403)*(n:ℤ)^26 + (11529602)*(n:ℤ)^27 + (-823543)*(n:ℤ)^28 + (-823543)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣7333037381505849650232411336537125528188196281143746 := by exact_mod_cast bezout hF hR
  have hUC : u∣372709 := hU
  have hOnly : u=372709 := ((Nat.dvd_prime prime_372709).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_372709 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase2q7

namespace A066023.NegativePhaseKernel.Phase3q7

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (1217789387)*n^0 + (-2786678069)*n^1 + (-1175342959)*n^2 + (-4047242808)*n^3 + (-1471336573)*n^4 + (-3561953178)*n^5

private def remCoeffs : List ℤ := [1217789387,-2786678069,-1175342959,-4047242808,-1471336573,-3561953178]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (7*phase n+3)^7+7^7=cyclotomic n*((-1216963657)*n^0 + (1569750133)*n^1 + (3962342517)*n^2 + (5224415476)*n^3 + (5526559717)*n^4 + (5061694561)*n^5 + (3647181426)*n^6 + (1437017708)*n^7 + (-1074721214)*n^8 + (-2986954446)*n^9 + (-3540461778)*n^10 + (-2993864524)*n^11 + (-1797592685)*n^12 + (-170322138)*n^13 + (1347702909)*n^14 + (2150506071)*n^15 + (1751558312)*n^16 + (303534420)*n^17 + (-952721602)*n^18 + (-1087782654)*n^19 + (-400241898)*n^20 + (308005082)*n^21 + (426595274)*n^22 + (77413042)*n^23 + (-130119794)*n^24 + (-57648010)*n^25 + (17294403)*n^26 + (11529602)*n^27 + (-823543)*n^28 + (-823543)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣113739674849099955871901909466273967675566725758394 := by
  let U := (-44367254377192254748168453436426256227574553926412)*n^0 + (368114618790290074518673966619449074164220488919679)*n^1 + (524862104680229799894625852085107786251967856642572)*n^2 + (84035672437046253239239783984596959895924078831177)*n^3 + (1259410534584307298968371532826237774859605971102578)*n^4
  let V := (129831094698390741206279179786200767656338)*n^0 + (-41620011997373960654043394659968031346387)*n^1 + (-62215801823481145238855374876469409918566)*n^2 + (272222215389676364532688544648478708517383)*n^3 + (-476030899285253668082708482876091829099533)*n^4 + (353573017849564584862819758498868671782301)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=113739674849099955871901909466273967675566725758394 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (1217789387)*x^0 + (-2786678069)*x^1 + (-1175342959)*x^2 + (-4047242808)*x^3 + (-1471336573)*x^4 + (-3561953178)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [13]) :=
  prime_covered_by_coeffs [13] [12,4,22,2] [21,20,18,23,23] [881847488,-1178084542,-2017088087,-4505172673,-5830466797,-9248434566,-7511813603,-6587671827,-3991919457,-2824997348]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [23]) :=
  prime_covered_by_coeffs [23] [18,63,46,25] [63,42,4,52,28] [1080573682,-1752303719,-2622759546,-3551582610,-5326604657,-6218774328,-5617656460,-2874367790,-3188999849,-1404713929]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_127 (n : ℕ) : Certified n (cyclotomic n) (rem n) 127 (primeRows 127 [119]) :=
  prime_covered_by_coeffs [119] [2,46,72,67] [95,60,17,109,42] [910944818,-1509189396,-2032723194,-2910575813,-5159001012,-5831667208,-5742077030,-3078055814,-3543693169,-1177968767]
    prime_127 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_631 (n : ℕ) : Certified n (cyclotomic n) (rem n) 631 (primeRows 631 [30,362]) :=
  prime_covered_by_coeffs [30,362] [217,107,360] [320,547,368,84] [617579387,-357537539,-2301546998,-4534442977,-5311056554,-5598669231,-4484641272,-2273202919,-474174432]
    prime_631 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_967 (n : ℕ) : Certified n (cyclotomic n) (rem n) 967 (primeRows 967 [261]) :=
  prime_covered_by_coeffs [261] [166,36,828,565] [603,515,96,52,751] [759386764,-1089147199,-2096135706,-3360894606,-2393719083,-5633965331,-3173519530,-3575942457,-1334224748,-2766315239]
    prime_967 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1289 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1289 (primeRows 1289 [921]) :=
  prime_covered_by_coeffs [921] [267,1203,400,1184] [880,560,944,75,735] [831384532,-1373401585,-1121216712,-5243642839,-3091296794,-7692337928,-3530687193,-5001984100,-1046221001,-2031059414]
    prime_1289 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1583 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1583 (primeRows 1583 [462]) :=
  prime_covered_by_coeffs [462] [148,1266,22,300] [604,104,109,862,332] [464652426,-983261817,-547683275,-1150210853,-2170261115,-2958882462,-2785695503,-1895280880,-2248191650,-747042612]
    prime_1583 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_33937 (n : ℕ) : Certified n (cyclotomic n) (rem n) 33937 (primeRows 33937 [617]) :=
  prime_covered_by_coeffs [617] [9365,18772,25383,31877] [20968,30558,19200,23988,9025] [752412054,-625213120,-2546434374,-4274703257,-6864174798,-7387190842,-7213028792,-4131487434,-2909006259,-947244229]
    prime_33937 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_78989 (n : ℕ) : Certified n (cyclotomic n) (rem n) 78989 (primeRows 78989 [57907]) :=
  prime_covered_by_coeffs [57907] [50725,10045,63437,76083] [15253,73311,26552,73409,24467] [235158587,592135071,-2403966605,-1677364408,-6648128447,-5369360569,-7925894005,-3818382522,-3766076451,-1103322087]
    prime_78989 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_96587 (n : ℕ) : Certified n (cyclotomic n) (rem n) 96587 (primeRows 96587 [74978]) :=
  prime_covered_by_coeffs [74978] [33768,62893,33253,12313] [48135,16636,44536,73706,1157] [606896293,-1179015857,-504196647,-2575047863,-4084231861,-4825015704,-4394484236,-2813672027,-2735768347,-42668059]
    prime_96587 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_109201 (n : ℕ) : Certified n (cyclotomic n) (rem n) 109201 (primeRows 109201 [86242]) :=
  prime_covered_by_coeffs [86242] [59888,108277,60375,40041] [43953,8058,73915,105711,73590] [490155741,-1031766323,145584762,-2423081769,-3563366802,-7297413292,-5968696572,-6562713050,-4439641494,-2400382179]
    prime_109201 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_172439 (n : ℕ) : Certified n (cyclotomic n) (rem n) 172439 (primeRows 172439 [63464]) :=
  prime_covered_by_coeffs [63464] [32738,69913,14019,60525] [43022,165064,86933,85607,82564] [303827644,470454616,-2346799441,-2935126501,-5634129199,-6255214200,-6723370426,-4463981702,-2472802316,-1705467453]
    prime_172439 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_35827079 (n : ℕ) : Certified n (cyclotomic n) (rem n) 35827079 (primeRows 35827079 [2502918]) :=
  prime_covered_by_coeffs [2502918] [23276288,11641663,1221838,27928023] [27382625,10661475,21178847,12094938,22389934] [930756039,-1767465594,-1007693062,-4679269638,-3203429418,-7691037851,-4030579469,-5131629216,-2121990789,-2226022851]
    prime_35827079 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 1421 639 (primeRows 29 [13]) (primeRows 71 [23])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2059 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 29 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_71 n)

private def merge_1 : List Row := combineWeighted 164720 96774 merge_0 (primeRows 127 [119])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 261493 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 2059 127 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_127 n)

private def merge_2 : List Row := combineWeighted 35040062 129962022 merge_1 (primeRows 631 [30,362])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 165002083 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 261493 631 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_631 n)

private def merge_3 : List Row := combineWeighted 968 967 rows_2 (primeRows 967 [261])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1934 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 2 967 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_967 n)

private def merge_4 : List Row := combineWeighted 3868 2489059 merge_3 (primeRows 1289 [921])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2492926 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 1934 1289 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_1289 n)

private def merge_5 : List Row := combineWeighted 224363340 3721938519 merge_4 (primeRows 1583 [462])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3946301858 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 2492926 1583 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_1583 n)

private def merge_6 : List Row := combineWeighted 19546033102674 114379613052273 merge_5 (primeRows 33937 [617])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 133925646154946 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 3946301858 33937 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_33937 n)

private def merge_7 : List Row := combineWeighted 3029264190378723574 7549388673754306021 merge_6 (primeRows 78989 [57907])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 10578652864133029594 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 133925646154946 78989 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_78989 n)

private def merge_8 : List Row := combineWeighted 215846833039770335835976 805913511148246593559703 merge_7 (primeRows 96587 [74978])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1021760344188016929395678 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 10578652864133029594 96587 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_96587 n)

private def merge_9 : List Row := combineWeighted 86557405797543666156825466092 25019845548131970550111967187 merge_8 (primeRows 109201 [86242])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 111577251345675636706937433278 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 1021760344188016929395678 109201 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_109201 n)

private def merge_10 : List Row := combineWeighted 10301369730489503158967998527391350 8938899914307457959139585529633693 merge_9 (primeRows 172439 [63464])

private theorem cover_merge_10 (n : ℕ) : Certified n (cyclotomic n) (rem n) 19240269644796961118107584057025042 merge_10 :=
  combine_certified_weighted (show Nat.Coprime 111577251345675636706937433278 172439 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_9 n) (cover_172439 n)

private def merge_11 : List Row := combineWeighted 509262366191374566751025501821499144854814 180060294354068098187343242688677539857505 merge_10 (primeRows 35827079 [2502918])

private theorem cover_merge_11 (n : ℕ) : Certified n (cyclotomic n) (rem n) 689322660545442664938368744510176684712318 merge_11 :=
  combine_certified_weighted (show Nat.Coprime 19240269644796961118107584057025042 35827079 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_10 n) (cover_35827079 n)

private def left_113 : List Row := combineWeighted 6600083321 12045152059 [( 113, 112 )] (merge_2)

private def chunk_113_0 : List Row := [(113,112),(71303,50510),(71303,32543)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_113_0 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 chunk_113_0 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_113_3 : List Row := [(14351,7231),(9055481,4613902),(9055481,4025511)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_113_3 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 chunk_113_3 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_113_6 : List Row := [(8023,3502),(5062513,3758266),(5062513,2955966)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_113_6 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 chunk_113_6 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_113_9 : List Row := [(1018921,853940),(642939151,140446117),(642939151,13080992)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_113_9 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 chunk_113_9 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_113_12 : List Row := [(3277,564),(2067787,121813),(2067787,2029027)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_113_12 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 chunk_113_12 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_113_15 : List Row := [(416179,308602),(262608949,167612560),(262608949,76469359)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_113_15 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 chunk_113_15 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_113_18 : List Row := [(232667,220123),(146812877,29070831),(146812877,144706330)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_113_18 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 chunk_113_18 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_113_21 : List Row := [(29548709,6967466),(18645235379,17499803194),(18645235379,3227776747)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_113_21 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 chunk_113_21 (merge_11)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_113 : left_113=chunk_113_0 ++ chunk_113_3 ++ chunk_113_6 ++ chunk_113_9 ++ chunk_113_12 ++ chunk_113_15 ++ chunk_113_18 ++ chunk_113_21 := by decide +kernel

private theorem table_113 :
    (combineWeighted 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 left_113 (merge_11)).all (safe 7)=true := by
  rw [left_value_113]
  simp only [weighted_append,List.all_append,table_113_0,table_113_3,table_113_6,table_113_9,table_113_12,table_113_15,table_113_18,table_113_21,Bool.true_and]

private theorem no_u_113 {n T : ℕ} (hUN : 113∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣113739674849099955871901909466273967675566725758394) 
    (hn : 1<n) (hBelow : n<113*T) (hCut : 7*n^2<113*T) (hFifth : n^5<(113*T)^2) : False := by
  have hSmall : T∣113739674849099955871901909466273967675566725758394 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 113 165002083 by decide)
    (show Nat.Coprime 113 689322660545442664938368744510176684712318 by decide) (show Nat.Coprime 165002083 689322660545442664938368744510176684712318 by decide)
    (show CRTWeights 113 165002083 6600083321 12045152059 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 18645235379 689322660545442664938368744510176684712318 4193062740549004327228699211705947676644592744071313 8659520517399290686296216557983010670694447266627210 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_2 n) (cover_merge_11 n) (show 0<113 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_113 hn hBelow hCut hFifth

private def left_2381 : List Row := combineWeighted 200147526680 192722432944 [( 2381, 2380 )] (merge_2)

private def chunk_2381_0 : List Row := [(2381,2380),(1502411,514295),(1502411,109525)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2381_0 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 chunk_2381_0 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_2381_3 : List Row := [(302387,66667),(190806197,71127612),(190806197,102273473)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2381_3 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 chunk_2381_3 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_2381_6 : List Row := [(169051,90477),(106671181,60610735),(106671181,1611936)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2381_6 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 chunk_2381_6 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_2381_9 : List Row := [(21469477,7021568),(13547239987,11901111826),(13547239987,12695482475)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2381_9 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 chunk_2381_9 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_2381_12 : List Row := [(69049,57143),(43569919,23050460),(43569919,42177033)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2381_12 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 chunk_2381_12 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_2381_15 : List Row := [(8769223,7928729),(5533379713,1025158597),(5533379713,5444846989)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2381_15 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 chunk_2381_15 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_2381_18 : List Row := [(4902479,3302446),(3093464249,807309002),(3093464249,1174994927)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2381_18 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 chunk_2381_18 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_2381_21 : List Row := [(622614833,586697447),(392869959623,133826271709),(392869959623,93978922397)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_2381_21 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 chunk_2381_21 (merge_11)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_2381 : left_2381=chunk_2381_0 ++ chunk_2381_3 ++ chunk_2381_6 ++ chunk_2381_9 ++ chunk_2381_12 ++ chunk_2381_15 ++ chunk_2381_18 ++ chunk_2381_21 := by decide +kernel

private theorem table_2381 :
    (combineWeighted 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 left_2381 (merge_11)).all (safe 7)=true := by
  rw [left_value_2381]
  simp only [weighted_append,List.all_append,table_2381_0,table_2381_3,table_2381_6,table_2381_9,table_2381_12,table_2381_15,table_2381_18,table_2381_21,Bool.true_and]

private theorem no_u_2381 {n T : ℕ} (hUN : 2381∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣113739674849099955871901909466273967675566725758394) 
    (hn : 1<n) (hBelow : n<2381*T) (hCut : 7*n^2<2381*T) (hFifth : n^5<(2381*T)^2) : False := by
  have hSmall : T∣113739674849099955871901909466273967675566725758394 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 2381 165002083 by decide)
    (show Nat.Coprime 2381 689322660545442664938368744510176684712318 by decide) (show Nat.Coprime 165002083 689322660545442664938368744510176684712318 by decide)
    (show CRTWeights 2381 165002083 200147526680 192722432944 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 392869959623 689322660545442664938368744510176684712318 8287691035116602738617167952491810512964994871373497 262526474780590392192381278486706506522559379159362618 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_2 n) (cover_merge_11 n) (show 0<2381 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_2381 hn hBelow hCut hFifth

private def left_269053 : List Row := combineWeighted 14736336032731 29657969404669 [( 269053, 269052 )] (merge_2)

private def chunk_269053_0 : List Row := [(269053,269052),(169772443,11031172),(169772443,19640868)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_269053_0 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 chunk_269053_0 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_269053_3 : List Row := [(34169731,33631624),(21561100261,18006910130),(21561100261,19373699370)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_269053_3 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 chunk_269053_3 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_269053_6 : List Row := [(19102763,14797914),(12053843453,2727390260),(12053843453,3415089728)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_269053_6 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 chunk_269053_6 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_269053_9 : List Row := [(2426050901,1810457636),(1530838118531,147373511696),(1530838118531,256545802241)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_269053_9 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 chunk_269053_9 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_269053_12 : List Row := [(7802537,5650112),(4923400847,1199438273),(4923400847,4094179500)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_269053_12 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 chunk_269053_12 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_269053_15 : List Row := [(990922199,341159203),(625271907569,449228915350),(625271907569,127179200675)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_269053_15 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 chunk_269053_15 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_269053_18 : List Row := [(553980127,263133833),(349561460137,75050450978),(349561460137,87791993899)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_269053_18 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 chunk_269053_18 (merge_11)).all (safe 7)=true := by
  decide +kernel

private def chunk_269053_21 : List Row := [(70355476129,47905424755),(44394305437399,15455754697006),(44394305437399,6379898276365)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_269053_21 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 chunk_269053_21 (merge_11)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_269053 : left_269053=chunk_269053_0 ++ chunk_269053_3 ++ chunk_269053_6 ++ chunk_269053_9 ++ chunk_269053_12 ++ chunk_269053_15 ++ chunk_269053_18 ++ chunk_269053_21 := by decide +kernel

private theorem table_269053 :
    (combineWeighted 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 left_269053 (merge_11)).all (safe 7)=true := by
  rw [left_value_269053]
  simp only [weighted_append,List.all_append,table_269053_0,table_269053_3,table_269053_6,table_269053_9,table_269053_12,table_269053_15,table_269053_18,table_269053_21,Bool.true_and]

private theorem no_u_269053 {n T : ℕ} (hUN : 269053∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣113739674849099955871901909466273967675566725758394) 
    (hn : 1<n) (hBelow : n<269053*T) (hCut : 7*n^2<269053*T) (hFifth : n^5<(269053*T)^2) : False := by
  have hSmall : T∣113739674849099955871901909466273967675566725758394 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 269053 165002083 by decide)
    (show Nat.Coprime 269053 689322660545442664938368744510176684712318 by decide) (show Nat.Coprime 165002083 689322660545442664938368744510176684712318 by decide)
    (show CRTWeights 269053 165002083 14736336032731 29657969404669 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 44394305437399 689322660545442664938368744510176684712318 14090624313451880339150536382790804296360232444469651425 16511376423723010088052288064838605528654021821003529458 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_2 n) (cover_merge_11 n) (show 0<269053 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_269053 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣269053)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(7*phase (n:ℤ)+3)^7+7^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 7*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-1216963657)*(n:ℤ)^0 + (1569750133)*(n:ℤ)^1 + (3962342517)*(n:ℤ)^2 + (5224415476)*(n:ℤ)^3 + (5526559717)*(n:ℤ)^4 + (5061694561)*(n:ℤ)^5 + (3647181426)*(n:ℤ)^6 + (1437017708)*(n:ℤ)^7 + (-1074721214)*(n:ℤ)^8 + (-2986954446)*(n:ℤ)^9 + (-3540461778)*(n:ℤ)^10 + (-2993864524)*(n:ℤ)^11 + (-1797592685)*(n:ℤ)^12 + (-170322138)*(n:ℤ)^13 + (1347702909)*(n:ℤ)^14 + (2150506071)*(n:ℤ)^15 + (1751558312)*(n:ℤ)^16 + (303534420)*(n:ℤ)^17 + (-952721602)*(n:ℤ)^18 + (-1087782654)*(n:ℤ)^19 + (-400241898)*(n:ℤ)^20 + (308005082)*(n:ℤ)^21 + (426595274)*(n:ℤ)^22 + (77413042)*(n:ℤ)^23 + (-130119794)*(n:ℤ)^24 + (-57648010)*(n:ℤ)^25 + (17294403)*(n:ℤ)^26 + (11529602)*(n:ℤ)^27 + (-823543)*(n:ℤ)^28 + (-823543)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣113739674849099955871901909466273967675566725758394 := by exact_mod_cast bezout hF hR
  have hUC : u∣269053 := hU
  rcases two_prime_options prime_113 prime_2381 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_113 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_2381 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_269053 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase3q7

namespace A066023.NegativePhaseKernel.Phase4q7

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (342427796)*n^0 + (-3235244894)*n^1 + (-2290369760)*n^2 + (-4480189756)*n^3 + (-2282350812)*n^4 + (-3317981394)*n^5

private def remCoeffs : List ℤ := [342427796,-3235244894,-2290369760,-4480189756,-2282350812,-3317981394]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (7*phase n+4)^7+7^7=cyclotomic n*((-341587869)*n^0 + (2893857729)*n^1 + (5527069758)*n^2 + (6777395996)*n^3 + (6787989208)*n^4 + (5679032478)*n^5 + (3525700430)*n^6 + (818587336)*n^7 + (-1932432845)*n^8 + (-3821556452)*n^9 + (-4116605738)*n^10 + (-3172001917)*n^11 + (-1494696931)*n^12 + (401031827)*n^13 + (1746936387)*n^14 + (2180977162)*n^15 + (1528378159)*n^16 + (84471982)*n^17 + (-975780806)*n^18 + (-996369381)*n^19 + (-360711834)*n^20 + (293181308)*n^21 + (416712758)*n^22 + (78236585)*n^23 + (-129296251)*n^24 + (-57648010)*n^25 + (17294403)*n^26 + (11529602)*n^27 + (-823543)*n^28 + (-823543)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣823624080547383207743988562728762772927655511711194 := by
  let U := (795456272113854706751356745329240666611039376169738)*n^0 + (580884701256233840100606417600352709338803289221978)*n^1 + (5118144112153946624509230539119562448070013043937068)*n^2 + (2415168839747936471218745474844781722789481081659096)*n^3 + (8362608244777316610001562661019155642647768424602694)*n^4
  let V := (82259117871168674030865816160327435324836)*n^0 + (1403799479920910010243033418527536759238514)*n^1 + (-1760011291084522676506456644467433470418912)*n^2 + (2357389338623279310624742696983054927268985)*n^3 + (-3526196487743770486321463036705673145289865)*n^4 + (2520390337299557687031913073174742354401451)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=823624080547383207743988562728762772927655511711194 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (342427796)*x^0 + (-3235244894)*x^1 + (-2290369760)*x^2 + (-4480189756)*x^3 + (-2282350812)*x^4 + (-3317981394)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem roots_13 {n : ℕ} (hF : (13:ℤ)∣cyclotomic n)
    (hR : (13:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 13 n r ∧ r < 13 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 13, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (342427796)*x^0 + (-3235244894)*x^1 + (-2290369760)*x^2 + (-4480189756)*x^3 + (-2282350812)*x^4 + (-3317981394)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 13)))=true := by decide
  have hh := hTable (n:ZMod 13) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 13).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 13 by decide) r hr⟩

private def rows_13 : List Row := (1,0)::([]:List ℕ).map (fun r => (13,r))

private theorem cover_13 (n : ℕ) : Certified n (cyclotomic n) (rem n) 13 rows_13 :=
  prime_certified prime_13 roots_13

private theorem cover_113 (n : ℕ) : Certified n (cyclotomic n) (rem n) 113 (primeRows 113 [85]) :=
  prime_covered_by_coeffs [85] [29,69,28,72] [23,33,60,70,67] [69697694,-558500135,-1229167418,-3086471808,-4790150412,-7057786064,-6314181342,-5832001363,-3408638956,-1967298702]
    prime_113 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_547 (n : ℕ) : Certified n (cyclotomic n) (rem n) 547 (primeRows 547 [243]) :=
  prime_covered_by_coeffs [243] [293,201,194,262] [542,65,478,92,509] [339297744,-3164981583,-2354645048,-7480951708,-5020822672,-10869621738,-5273506662,-7452263193,-2681847992,-3087481772]
    prime_547 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6133 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6133 (primeRows 6133 [1477]) :=
  prime_covered_by_coeffs [1477] [881,14,608,5303] [3959,4099,2746,4751,635] [221045434,-1859566770,-3487450835,-5606131568,-7963914378,-7782451104,-6947253774,-3717519339,-2806623573,-343537939]
    prime_6133 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_170101 (n : ℕ) : Certified n (cyclotomic n) (rem n) 170101 (primeRows 170101 [168613]) :=
  prime_covered_by_coeffs [168613] [68522,44133,71277,123264] [1992,45707,140823,108402,53406] [4010067,54125134,-612659804,-3128068044,-5080972686,-6836554406,-6355303504,-5608012302,-2831065347,-1041734700]
    prime_170101 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1044443 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1044443 (primeRows 1044443 [67367]) :=
  prime_covered_by_coeffs [67367] [53588,362937,135869,1017420] [907430,648364,193808,536921,225211] [297507145,-2598265696,-3934730096,-5738572192,-6778456794,-7005922710,-5280251736,-2755039224,-2197826399,-715449198]
    prime_1044443 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_5226901 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5226901 (primeRows 5226901 [4660583]) :=
  prime_covered_by_coeffs [4660583] [2424210,2920572,959126,4433772] [156865,4490775,4967150,1653246,5208240] [10276633,197109051,-2522937686,-5068423816,-6776360372,-10266169222,-8718882934,-8339186474,-3323665450,-3306135588]
    prime_5226901 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_40298707 (n : ℕ) : Certified n (cyclotomic n) (rem n) 40298707 (primeRows 40298707 [20605187]) :=
  prime_covered_by_coeffs [20605187] [30861656,8552393,22487070,21309214] [35264617,13766185,15237947,31218272,1836283] [299651925,-2714125486,-2979949095,-5660983511,-6884385695,-7298936713,-5571489821,-3226832299,-2674346044,-151189784]
    prime_40298707 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_46559143 (n : ℕ) : Certified n (cyclotomic n) (rem n) 46559143 (primeRows 46559143 [19821976]) :=
  prime_covered_by_coeffs [19821976] [45246278,13953796,34311290,199993] [29990707,9202007,35002522,37352175,45873408] [220572182,-2016279783,-1857309058,-5496049713,-6335594993,-10981532835,-8222488561,-8739638019,-4910593643,-3269113313]
    prime_46559143 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_47960641 (n : ℕ) : Certified n (cyclotomic n) (rem n) 47960641 (primeRows 47960641 [27732705]) :=
  prime_covered_by_coeffs [27732705] [13984251,16282909,6185492,3139080] [6601100,7200960,47355425,41351033,4264264] [47130316,-393872263,-462879866,-3859700196,-6007210004,-7485384270,-6818123214,-5642266013,-3063647638,-295007496]
    prime_47960641 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 14 13 rows_2 rows_13

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 26 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 2 13 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_13 n)

private def merge_1 : List Row := combineWeighted 2600 339 merge_0 (primeRows 113 [85])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2938 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 26 113 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_113 n)

private def merge_2 : List Row := combineWeighted 1322100 284987 merge_1 (primeRows 547 [243])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1607086 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 2938 547 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_547 n)

private def merge_3 : List Row := combineWeighted 3408629406 6447629033 merge_2 (primeRows 6133 [1477])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 9856258438 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 1607086 6133 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_6133 n)

private def merge_4 : List Row := combineWeighted 1197338275048240 479221141513999 merge_3 (primeRows 170101 [168613])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1676559416562238 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 9856258438 170101 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_170101 n)

private def merge_5 : List Row := combineWeighted 551194056586084176070 1199876690126429367365 merge_4 (primeRows 1044443 [67367])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1751070746712513543434 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 1676559416562238 1044443 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_1044443 n)

private def merge_6 : List Row := combineWeighted 5662631842497140134405846974 3490041594565243618282871061 merge_5 (primeRows 5226901 [4660583])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 9152673437062383752688718034 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 1751070746712513543434 5226901 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_5226901 n)

private def merge_7 : List Row := combineWeighted 214068263713444453950054114053602570 154772641393415489621108996204179469 merge_6 (primeRows 40298707 [20605187])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 368840905106859943571163110257782038 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 9152673437062383752688718034 40298707 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_40298707 n)

private def merge_8 : List Row := combineWeighted 9813654801224704948732495514546360177300196 7359261643895017444969218412270480592773239 merge_7 (primeRows 46559143 [19821976])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 17172916445119722393701713926816840770073434 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 368840905106859943571163110257782038 46559143 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_46559143 n)

private def merge_9 : List Row := combineWeighted 12015013817911568653031010447183475827941108024666 811609066729471639090957552281579297099714403686529 merge_8 (primeRows 47960641 [27732705])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 823624080547383207743988562728762772927655511711194 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 17172916445119722393701713926816840770073434 47960641 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_47960641 n)

private def left_205339 : List Row := combineWeighted 0 1 [( 205339, 205338 )] ([(1,0)])

private def chunk_205339_0 : List Row := [(205339,205338)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_205339_0 :
    (combineWeighted 168151915908634303076220448955266936483683076926469078235 970229166884817418722418526894482546508778192795786532 chunk_205339_0 (merge_9)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_205339 : left_205339=chunk_205339_0 := by decide +kernel

private theorem table_205339 :
    (combineWeighted 168151915908634303076220448955266936483683076926469078235 970229166884817418722418526894482546508778192795786532 left_205339 (merge_9)).all (safe 7)=true := by
  rw [left_value_205339]
  exact table_205339_0

private theorem no_u_205339 {n T : ℕ} (hUN : 205339∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣823624080547383207743988562728762772927655511711194) 
    (hn : 1<n) (hBelow : n<205339*T) (hCut : 7*n^2<205339*T) (hFifth : n^5<(205339*T)^2) : False := by
  have hSmall : T∣823624080547383207743988562728762772927655511711194 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 205339 1 by decide)
    (show Nat.Coprime 205339 823624080547383207743988562728762772927655511711194 by decide) (show Nat.Coprime 1 823624080547383207743988562728762772927655511711194 by decide)
    (show CRTWeights 205339 1 0 1 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 205339 823624080547383207743988562728762772927655511711194 168151915908634303076220448955266936483683076926469078235 970229166884817418722418526894482546508778192795786532 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_one_block n) (cover_merge_9 n) (show 0<205339 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_205339 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣205339)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(7*phase (n:ℤ)+4)^7+7^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 7*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-341587869)*(n:ℤ)^0 + (2893857729)*(n:ℤ)^1 + (5527069758)*(n:ℤ)^2 + (6777395996)*(n:ℤ)^3 + (6787989208)*(n:ℤ)^4 + (5679032478)*(n:ℤ)^5 + (3525700430)*(n:ℤ)^6 + (818587336)*(n:ℤ)^7 + (-1932432845)*(n:ℤ)^8 + (-3821556452)*(n:ℤ)^9 + (-4116605738)*(n:ℤ)^10 + (-3172001917)*(n:ℤ)^11 + (-1494696931)*(n:ℤ)^12 + (401031827)*(n:ℤ)^13 + (1746936387)*(n:ℤ)^14 + (2180977162)*(n:ℤ)^15 + (1528378159)*(n:ℤ)^16 + (84471982)*(n:ℤ)^17 + (-975780806)*(n:ℤ)^18 + (-996369381)*(n:ℤ)^19 + (-360711834)*(n:ℤ)^20 + (293181308)*(n:ℤ)^21 + (416712758)*(n:ℤ)^22 + (78236585)*(n:ℤ)^23 + (-129296251)*(n:ℤ)^24 + (-57648010)*(n:ℤ)^25 + (17294403)*(n:ℤ)^26 + (11529602)*(n:ℤ)^27 + (-823543)*(n:ℤ)^28 + (-823543)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣823624080547383207743988562728762772927655511711194 := by exact_mod_cast bezout hF hR
  have hUC : u∣205339 := hU
  have hOnly : u=205339 := ((Nat.dvd_prime prime_205339).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_205339 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase4q7

namespace A066023.NegativePhaseKernel.Phase5q7

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (-885136961)*n^0 + (-3736876563)*n^1 + (-3684678823)*n^2 + (-4814992742)*n^3 + (-3210050907)*n^4 + (-2816450224)*n^5

private def remCoeffs : List ℤ := [-885136961,-3736876563,-3684678823,-4814992742,-3210050907,-2816450224]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (7*phase n+5)^7+7^7=cyclotomic n*((886038629)*n^0 + (4623680817)*n^1 + (7426302261)*n^2 + (8519118440)*n^3 + (8089601149)*n^4 + (6206059181)*n^5 + (3246185614)*n^6 + (15472044)*n^7 + (-2958459378)*n^8 + (-4713042950)*n^9 + (-4625185558)*n^10 + (-3239515636)*n^11 + (-1115463783)*n^12 + (967343692)*n^13 + (2095244655)*n^14 + (2190271433)*n^15 + (1315786416)*n^16 + (-127531516)*n^17 + (-999545904)*n^18 + (-905662002)*n^19 + (-321181770)*n^20 + (278357534)*n^21 + (406830242)*n^22 + (79060128)*n^23 + (-128472708)*n^24 + (-57648010)*n^25 + (17294403)*n^26 + (11529602)*n^27 + (-823543)*n^28 + (-823543)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣98619993294728281749490078207644489291420879527429794 := by
  let U := (45525706465131535619161844176131362494033209171952709)*n^0 + (113224934682368855830571445960354842851964049638776356)*n^1 + (819193671807813213715804806600204690889630912097628988)*n^2 + (797702986301999901875172686309588834229570426361760817)*n^3 + (911199993037481972330400756806175549304126618597352464)*n^4
  let V := (-59984261384376588167724513349649994784691485)*n^0 + (329726383139230502545111150048462579252654982)*n^1 + (-293321399476463462056846155803744349361616170)*n^2 + (244258659653777626890380875737226901452811670)*n^3 + (-409038924156904618910188871636914927469846101)*n^4 + (323527817134069816364132823675344155240475011)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=98619993294728281749490078207644489291420879527429794 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (-885136961)*x^0 + (-3736876563)*x^1 + (-3684678823)*x^2 + (-4814992742)*x^3 + (-3210050907)*x^4 + (-2816450224)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [5]) :=
  prime_covered_by_coeffs [5] [15,12,8,26] [4,22,7,18,12] [-122087856,-1186914462,-3556757186,-4910810562,-7670628186,-7819262331,-7424768156,-4664688992,-3076438446,-1165427678]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [8]) :=
  prime_covered_by_coeffs [8] [3,19,1,22] [21,8,16,25,6] [-432276190,-1989662872,-2824080446,-4942109934,-6130665303,-6427999436,-5031983903,-3586149597,-2085385141,-392993054]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [51]) :=
  prime_covered_by_coeffs [51] [59,24,39,61] [52,31,27,53,61] [-648269322,-3123335593,-4666833382,-7217078764,-9404529054,-11256468194,-9210441619,-7604104385,-4860351651,-2419767093]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_632857 (n : ℕ) : Certified n (cyclotomic n) (rem n) 632857 (primeRows 632857 [476287]) :=
  prime_covered_by_coeffs [476287] [251130,165586,490457,604830] [565774,149249,260930,549100,538691] [-791312221,-3549511828,-4540329574,-7482297328,-9520276578,-11638057519,-9301890944,-8044990519,-5176111430,-2397376322]
    prime_632857 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1080941 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1080941 (primeRows 1080941 [758744]) :=
  prime_covered_by_coeffs [758744] [1025682,166986,285533,552185] [193438,952748,823026,813877,718960] [-158398212,-1448891659,-4627032655,-7621056219,-11026265967,-12259302235,-11002701544,-7763962645,-4255683020,-1873289155]
    prime_1080941 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_3181781 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3181781 (primeRows 3181781 [336349]) :=
  prime_covered_by_coeffs [336349] [789505,1339150,2226562,3050383] [1125758,832011,1775817,2612954,359245] [-313173664,-1553614901,-2774867387,-5479648348,-7620087712,-7971112874,-6898286692,-4751734205,-2675372572,-317996637]
    prime_3181781 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_5417189 (n : ℕ) : Certified n (cyclotomic n) (rem n) 5417189 (primeRows 5417189 [2387479]) :=
  prime_covered_by_coeffs [2387479] [5247828,3975105,5323530,1695340] [3019946,2482831,578305,3790359,1251268] [-493441491,-2488894317,-3861309467,-5391263648,-7208814219,-6996648165,-5853631872,-3658882666,-2712106118,-650546628]
    prime_5417189 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6670259 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6670259 (primeRows 6670259 [2897250]) :=
  prime_covered_by_coeffs [2897250] [2211094,512311,3132877,3949880] [766330,2645439,4586804,4961300,5612062] [-101691254,-780367967,-2514041609,-5242557571,-8336383438,-10792404333,-10005891990,-8375472154,-4795654743,-2369637112]
    prime_6670259 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_39332833 (n : ℕ) : Certified n (cyclotomic n) (rem n) 39332833 (primeRows 39332833 [18455472]) :=
  prime_covered_by_coeffs [18455472] [29278749,34571516,5887257,23079327] [30283354,36690600,12288136,39046714,35559352] [-681489581,-3702793592,-6599304956,-9190493441,-12624098609,-13703387393,-11741265281,-8419655020,-5698050190,-2546247937]
    prime_39332833 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_180036431 (n : ℕ) : Certified n (cyclotomic n) (rem n) 180036431 (primeRows 180036431 [8821395]) :=
  prime_covered_by_coeffs [8821395] [90527505,28548632,74497821,36610963] [83129131,98194696,19949781,84991120,53805762] [-408698761,-2208214493,-3837578268,-5064867844,-6545290933,-6441071665,-5266094526,-3266492994,-2288939476,-841725475]
    prime_180036431 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 44 43 rows_2 (primeRows 43 [8])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 86 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 2 43 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_43 n)

private def merge_1 : List Row := combineWeighted 1634 4473 merge_0 (primeRows 71 [51])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6106 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 86 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_71 n)

private def merge_2 : List Row := combineWeighted 704369842 3159855001 merge_1 (primeRows 632857 [476287])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3864224842 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 6106 632857 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_632857 n)

private def merge_3 : List Row := combineWeighted 1038572253884972 3138426811051351 merge_2 (primeRows 1080941 [758744])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4176999064936322 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 3864224842 1080941 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_1080941 n)

private def merge_4 : List Row := combineWeighted 4971543650069444234518 8318752611762711314965 merge_3 (primeRows 3181781 [336349])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 13290296261832155549482 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 4176999064936322 3181781 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_3181781 n)

private def merge_5 : List Row := combineWeighted 41663523816181173285426780606 30332522900157099603516065493 merge_4 (primeRows 5417189 [2387479])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71996046716338272888942846098 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 13290296261832155549482 5417189 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_5417189 n)

private def merge_6 : List Row := combineWeighted 364201217808576844707647171671033544 116031060765498967074279847999765839 merge_5 (primeRows 6670259 [2897250])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 480232278574075811781927019670799382 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 71996046716338272888942846098 6670259 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_6670259 n)

private def merge_7 : List Row := combineWeighted 5291913350727406944945391628211118069557034 13596982663636195089212576254688148999152173 merge_6 (primeRows 39332833 [18455472])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 18888896014363602034157967882899267068709206 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 480232278574075811781927019670799382 39332833 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_39332833 n)

private def merge_8 : List Row := combineWeighted 1429162375790835804579861394393693841412545208151854 1971527048165311841954279233456116134153692016931933 merge_7 (primeRows 180036431 [8821395])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3400689423956147646534140627849809975566237225083786 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 18888896014363602034157967882899267068709206 180036431 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_180036431 n)

private def left_164683 : List Row := combineWeighted 2964294 1811514 [( 164683, 164682 )] ((primeRows 29 [5]))

private def chunk_164683_0 : List Row := [(164683,164682),(4775807,3458342)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_164683_0 :
    (combineWeighted 1079171381108819938003497652701230847836214154770863565455 15161864974646917685347776896768286582142850548444857199848 chunk_164683_0 (merge_8)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_164683 : left_164683=chunk_164683_0 := by decide +kernel

private theorem table_164683 :
    (combineWeighted 1079171381108819938003497652701230847836214154770863565455 15161864974646917685347776896768286582142850548444857199848 left_164683 (merge_8)).all (safe 7)=true := by
  rw [left_value_164683]
  exact table_164683_0

private theorem no_u_164683 {n T : ℕ} (hUN : 164683∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣98619993294728281749490078207644489291420879527429794) 
    (hn : 1<n) (hBelow : n<164683*T) (hCut : 7*n^2<164683*T) (hFifth : n^5<(164683*T)^2) : False := by
  have hSmall : T∣98619993294728281749490078207644489291420879527429794 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 164683 29 by decide)
    (show Nat.Coprime 164683 3400689423956147646534140627849809975566237225083786 by decide) (show Nat.Coprime 29 3400689423956147646534140627849809975566237225083786 by decide)
    (show CRTWeights 164683 29 2964294 1811514 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 4775807 3400689423956147646534140627849809975566237225083786 1079171381108819938003497652701230847836214154770863565455 15161864974646917685347776896768286582142850548444857199848 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_29 n) (cover_merge_8 n) (show 0<164683 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_164683 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣164683)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(7*phase (n:ℤ)+5)^7+7^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 7*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((886038629)*(n:ℤ)^0 + (4623680817)*(n:ℤ)^1 + (7426302261)*(n:ℤ)^2 + (8519118440)*(n:ℤ)^3 + (8089601149)*(n:ℤ)^4 + (6206059181)*(n:ℤ)^5 + (3246185614)*(n:ℤ)^6 + (15472044)*(n:ℤ)^7 + (-2958459378)*(n:ℤ)^8 + (-4713042950)*(n:ℤ)^9 + (-4625185558)*(n:ℤ)^10 + (-3239515636)*(n:ℤ)^11 + (-1115463783)*(n:ℤ)^12 + (967343692)*(n:ℤ)^13 + (2095244655)*(n:ℤ)^14 + (2190271433)*(n:ℤ)^15 + (1315786416)*(n:ℤ)^16 + (-127531516)*(n:ℤ)^17 + (-999545904)*(n:ℤ)^18 + (-905662002)*(n:ℤ)^19 + (-321181770)*(n:ℤ)^20 + (278357534)*(n:ℤ)^21 + (406830242)*(n:ℤ)^22 + (79060128)*(n:ℤ)^23 + (-128472708)*(n:ℤ)^24 + (-57648010)*(n:ℤ)^25 + (17294403)*(n:ℤ)^26 + (11529602)*(n:ℤ)^27 + (-823543)*(n:ℤ)^28 + (-823543)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣98619993294728281749490078207644489291420879527429794 := by exact_mod_cast bezout hF hR
  have hUC : u∣164683 := hU
  have hOnly : u=164683 := ((Nat.dvd_prime prime_164683).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_164683 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase5q7

namespace A066023.NegativePhaseKernel.Phase6q7

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (-2534177248)*n^0 + (-4268297096)*n^1 + (-5396795908)*n^2 + (-5007198966)*n^3 + (-4263317128)*n^4 + (-1980524238)*n^5

private def remCoeffs : List ℤ := [-2534177248,-4268297096,-5396795908,-5007198966,-4263317128,-1980524238]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (7*phase n+6)^7+7^7=cyclotomic n*((2535280727)*n^0 + (6805863967)*n^1 + (9677666796)*n^2 + (10450416298)*n^3 + (9411484390)*n^4 + (6603734410)*n^5 + (2776439568)*n^6 + (-984213118)*n^7 + (-4143004733)*n^8 + (-5640525240)*n^9 + (-5058133878)*n^10 + (-3202456201)*n^11 + (-663926921)*n^12 + (1529117667)*n^13 + (2393131923)*n^14 + (2178388884)*n^15 + (1113783083)*n^16 + (-332476074)*n^17 + (-1024016896)*n^18 + (-815660517)*n^19 + (-281651706)*n^20 + (263533760)*n^21 + (396947726)*n^22 + (79883671)*n^23 + (-127649165)*n^24 + (-57648010)*n^25 + (17294403)*n^26 + (11529602)*n^27 + (-823543)*n^28 + (-823543)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣92663510812523946443305052106891260977149470894 := by
  let U := (-122194453229980354422834804023994248753375540242)*n^0 + (664285787641036745303300748620388461299148773630)*n^1 + (1421325811540981327620970298025015438784458478288)*n^2 + (1611301971144205828361333364827156464472280580416)*n^3 + (751244818243568558491972960639777684176156341154)*n^4
  let V := (-84784110587399725903521274187876186682)*n^0 + (453150628980060278716278405887856189953)*n^1 + (-332168321153951968768666716034669774217)*n^2 + (147274201918054704312744980211167970840)*n^3 + (-382266396325899700075479061159652923499)*n^4 + (379316144599270770697820139800671141383)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=92663510812523946443305052106891260977149470894 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_2 {n : ℕ} (hF : (2:ℤ)∣cyclotomic n)
    (hR : (2:ℤ)∣rem n) : ∃ r∈([]:List ℕ), Nat.ModEq 2 n r ∧ r < 2 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 2, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (-2534177248)*x^0 + (-4268297096)*x^1 + (-5396795908)*x^2 + (-5007198966)*x^3 + (-4263317128)*x^4 + (-1980524238)*x^5=0 →
    ([]:List ℕ).any (fun r => decide (x=(r:ZMod 2)))=true := by decide
  have hh := hTable (n:ZMod 2) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 2).1 (of_decide_eq_true hEq),
    (show ∀ y∈([]:List ℕ), y < 2 by decide) r hr⟩

private def rows_2 : List Row := (1,0)::([]:List ℕ).map (fun r => (2,r))

private theorem cover_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2 rows_2 :=
  prime_certified prime_2 roots_2

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [4,13]) :=
  prime_covered_by_coeffs [4,13] [21,7,11] [23,0,19,14] [-2009864715,-3385201145,-5940540468,-7991093191,-8977640535,-7456688985,-5210476239,-3355737942,-956115149]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [32]) :=
  prime_covered_by_coeffs [32] [33,6,21,23] [24,9,21,3,36] [-1414424509,-2912714548,-5143151112,-6185597887,-8482613675,-8393085985,-7364200637,-5456747050,-3707464868,-1658113315]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [39,41,51]) :=
  prime_covered_by_coeffs [39,41,51] [9,19] [70,9,68] [-2498483462,-4529414051,-8288935777,-9708722441,-10006748048,-7288677190,-4334229336,-1896840115]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_211 (n : ℕ) : Certified n (cyclotomic n) (rem n) 211 (primeRows 211 [153]) :=
  prime_covered_by_coeffs [153] [26,144,77,136] [87,24,9,91,41] [-1044897727,-2048161617,-2818805543,-3953432299,-4890847543,-4672031369,-3615289925,-2896121963,-1682576815,-384841202]
    prime_211 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_421 (n : ℕ) : Certified n (cyclotomic n) (rem n) 421 (primeRows 421 [346]) :=
  prime_covered_by_coeffs [346] [328,78,279,292] [198,247,327,164,362] [-1191845830,-3494215215,-7010714803,-9823686945,-12976342245,-13094383063,-11064406025,-7504564039,-4437355761,-1702968584]
    prime_421 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_743 (n : ℕ) : Certified n (cyclotomic n) (rem n) 743 (primeRows 743 [632]) :=
  prime_covered_by_coeffs [632] [33,51,576,334] [271,679,651,456,253] [-924309601,-3872698337,-8089441194,-12053326482,-14341926642,-13771223452,-10456080082,-6056817265,-2667211690,-674391160]
    prime_743 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_6133 (n : ℕ) : Certified n (cyclotomic n) (rem n) 6133 (primeRows 6133 [1878]) :=
  prime_covered_by_coeffs [1878] [2288,1859,700,1232] [2308,3237,4967,3432,3361] [-953673746,-2943805878,-6336139091,-9607691433,-12395253485,-12409867087,-10257653845,-6733762269,-3444671132,-1085364742]
    prime_6133 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_18047 (n : ℕ) : Certified n (cyclotomic n) (rem n) 18047 (primeRows 18047 [3629]) :=
  prime_covered_by_coeffs [3629] [9601,10015,2734,1386] [6538,298,449,12721,2734] [-918072302,-1588148237,-2088660152,-3795591854,-5154004654,-5363192404,-4485833860,-3812965841,-2041899366,-300036198]
    prime_18047 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_22709 (n : ℕ) : Certified n (cyclotomic n) (rem n) 22709 (primeRows 22709 [16275]) :=
  prime_covered_by_coeffs [16275] [5570,2518,13535,13897] [4326,16951,1067,8600,8692] [-482753567,-2704720233,-4333189937,-6142517394,-7389710884,-7472385440,-5640569240,-3624127882,-2381842482,-758057011]
    prime_22709 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1399847 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1399847 (primeRows 1399847 [182437]) :=
  prime_covered_by_coeffs [182437] [1388508,561852,401702,107636] [543748,105457,979502,425140,169482] [-984360297,-1848862583,-4191065502,-6107788914,-7412601508,-6749921578,-5306442868,-3286833626,-1117661850,-239785640]
    prime_1399847 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_45363473 (n : ℕ) : Certified n (cyclotomic n) (rem n) 45363473 (primeRows 45363473 [29453424]) :=
  prime_covered_by_coeffs [29453424] [13888532,12737768,11502352,22410806] [18919667,42569256,42202920,27644042,26986451] [-1056925020,-4158253045,-8613835472,-12667937192,-15606284274,-15313002112,-12086672946,-7419311860,-3743132586,-1178201684]
    prime_45363473 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_49674983 (n : ℕ) : Certified n (cyclotomic n) (rem n) 49674983 (primeRows 49674983 [49529950]) :=
  prime_covered_by_coeffs [49529950] [2909773,47040967,43314685,15406005] [31764712,29669,43103310,40146613,26602674] [-1620481891,-2730879937,-5652457523,-8956796558,-12218724448,-12261208274,-10637409202,-7845594527,-3883785442,-1060639329]
    prime_49674983 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 1634 1420 (primeRows 43 [32]) (primeRows 71 [39,41,51])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3053 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 43 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_43 n) (cover_71 n)

private def merge_1 : List Row := combineWeighted 212 211 rows_2 (primeRows 211 [153])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 422 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 2 211 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_2 n) (cover_211 n)

private def merge_2 : List Row := combineWeighted 422 177241 merge_1 (primeRows 421 [346])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 177662 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 422 421 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_421 n)

private def merge_3 : List Row := combineWeighted 90074634 41928233 merge_2 (primeRows 743 [632])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 132002866 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 177662 743 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_743 n)

private def merge_4 : List Row := combineWeighted 568140335264 241433241915 merge_3 (primeRows 6133 [1878])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 809573577178 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 132002866 6133 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_6133 n)

private def merge_5 : List Row := combineWeighted 14522940400996142 87433946335225 merge_4 (primeRows 18047 [3629])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 14610374347331366 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 809573577178 18047 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_18047 n)

private def merge_6 : List Row := combineWeighted 145300172884210434870 186486818169337555625 merge_5 (primeRows 22709 [16275])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 331786991053547990494 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 14610374347331366 22709 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_22709 n)

private def merge_7 : List Row := combineWeighted 204628299584311508945212524 259822724481024484903841895 merge_6 (primeRows 1399847 [182437])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 464451024065335993849054418 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 331786991053547990494 1399847 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_1399847 n)

private def merge_8 : List Row := combineWeighted 11717043175539702550761630216393468 9352068314470517042138115950080247 merge_7 (primeRows 45363473 [29453424])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 21069111490010219592899746166473714 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 464451024065335993849054418 45363473 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_45363473 n)

private def merge_9 : List Row := combineWeighted 1029443508448464642569131732712932771154766 17164246642897685534430078810964141742097 merge_8 (primeRows 49674983 [49529950])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1046607755091362328103561811523896912896862 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 21069111490010219592899746166473714 49674983 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_49674983 n)

private def left_29 : List Row := combineWeighted 54955 33583 [( 29, 28 )] (merge_0)

private def chunk_29_0 : List Row := [(29,28),(2059,1246),(2059,2029)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_29_0 :
    (combineWeighted 1377335805700232823784287343965448337372270393 91286175006823713619520764762925812639777200502 chunk_29_0 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_29_3 : List Row := [(2059,1826),(1247,376),(88537,5364)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_29_3 :
    (combineWeighted 1377335805700232823784287343965448337372270393 91286175006823713619520764762925812639777200502 chunk_29_3 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_29_6 : List Row := [(88537,45268),(88537,67714)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_29_6 :
    (combineWeighted 1377335805700232823784287343965448337372270393 91286175006823713619520764762925812639777200502 chunk_29_6 (merge_9)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_29 : left_29=chunk_29_0 ++ chunk_29_3 ++ chunk_29_6 := by decide +kernel

private theorem table_29 :
    (combineWeighted 1377335805700232823784287343965448337372270393 91286175006823713619520764762925812639777200502 left_29 (merge_9)).all (safe 7)=true := by
  rw [left_value_29]
  simp only [weighted_append,List.all_append,table_29_0,table_29_3,table_29_6,Bool.true_and]

private theorem no_u_29 {n T : ℕ} (hUN : 29∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣92663510812523946443305052106891260977149470894) (hCop : Nat.Coprime 29 T)
    (hn : 1<n) (hBelow : n<29*T) (hCut : 7*n^2<29*T) (hFifth : n^5<(29*T)^2) : False := by
  have hDiscard : T.Coprime 29 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 29∣29^1)
  have hSmall : T∣3195293476293929187700174210582457275074119686 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 29 3053 by decide)
    (show Nat.Coprime 29 1046607755091362328103561811523896912896862 by decide) (show Nat.Coprime 3053 1046607755091362328103561811523896912896862 by decide)
    (show CRTWeights 29 3053 54955 33583 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 88537 1046607755091362328103561811523896912896862 1377335805700232823784287343965448337372270393 91286175006823713619520764762925812639777200502 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_9 n) (show 0<29 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_29 hn hBelow hCut hFifth

private def merge_10 : List Row := combineWeighted 87 1161 (primeRows 29 [4,13]) (primeRows 43 [32])

private theorem cover_merge_10 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1247 merge_10 :=
  combine_certified_weighted (show Nat.Coprime 29 43 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_43 n)

private def merge_11 : List Row := combineWeighted 19952 68586 merge_10 (primeRows 71 [39,41,51])

private theorem cover_merge_11 (n : ℕ) : Certified n (cyclotomic n) (rem n) 88537 merge_11 :=
  combine_certified_weighted (show Nat.Coprime 1247 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_10 n) (cover_71 n)

private def left_4733 : List Row := combineWeighted 287302566 131743056 [( 4733, 4732 )] (merge_11)

private def chunk_4733_0 : List Row := [(4733,4732),(336043,104125),(336043,75727)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_4733_0 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_4733_0 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_4733_3 : List Row := [(336043,269780),(203519,52062),(14449849,12873759)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_4733_3 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_4733_3 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_4733_6 : List Row := [(14449849,9820974),(14449849,9006898),(137257,118324)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_4733_6 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_4733_6 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_4733_9 : List Row := [(9745247,9177286),(9745247,7804716),(9745247,941866)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_4733_9 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_4733_9 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_4733_12 : List Row := [(5902051,255581),(419045621,330770437),(419045621,183219162)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_4733_12 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_4733_12 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_4733_15 : List Row := [(419045621,283554029),(137257,56795),(9745247,8841243)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_4733_15 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_4733_15 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_4733_18 : List Row := [(9745247,7468673),(9745247,605823),(5902051,5547075)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_4733_18 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_4733_18 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_4733_21 : List Row := [(419045621,359670135),(419045621,212118860),(419045621,312453727)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_4733_21 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_4733_21 (merge_9)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_4733 : left_4733=chunk_4733_0 ++ chunk_4733_3 ++ chunk_4733_6 ++ chunk_4733_9 ++ chunk_4733_12 ++ chunk_4733_15 ++ chunk_4733_18 ++ chunk_4733_21 := by decide +kernel

private theorem table_4733 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 left_4733 (merge_9)).all (safe 7)=true := by
  rw [left_value_4733]
  simp only [weighted_append,List.all_append,table_4733_0,table_4733_3,table_4733_6,table_4733_9,table_4733_12,table_4733_15,table_4733_18,table_4733_21,Bool.true_and]

private theorem no_u_4733 {n T : ℕ} (hUN : 4733∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣92663510812523946443305052106891260977149470894) 
    (hn : 1<n) (hBelow : n<4733*T) (hCut : 7*n^2<4733*T) (hFifth : n^5<(4733*T)^2) : False := by
  have hSmall : T∣92663510812523946443305052106891260977149470894 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 4733 88537 by decide)
    (show Nat.Coprime 4733 1046607755091362328103561811523896912896862 by decide) (show Nat.Coprime 88537 1046607755091362328103561811523896912896862 by decide)
    (show CRTWeights 4733 88537 287302566 131743056 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 419045621 1046607755091362328103561811523896912896862 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_11 n) (cover_merge_9 n) (show 0<4733 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_4733 hn hBelow hCut hFifth

private def left_137257 : List Row := combineWeighted 330652113 88393509 [( 137257, 137256 )] (merge_0)

private def chunk_137257_0 : List Row := [(137257,137256),(9745247,1784340),(9745247,411770)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_137257_0 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_137257_0 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_137257_3 : List Row := [(9745247,3294167),(5902051,4529480),(419045621,128472551)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_137257_3 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_137257_3 (merge_9)).all (safe 7)=true := by
  decide +kernel

private def chunk_137257_6 : List Row := [(419045621,399966897),(419045621,81256143)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_137257_6 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 chunk_137257_6 (merge_9)).all (safe 7)=true := by
  decide +kernel

private theorem left_value_137257 : left_137257=chunk_137257_0 ++ chunk_137257_3 ++ chunk_137257_6 := by decide +kernel

private theorem table_137257 :
    (combineWeighted 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 left_137257 (merge_9)).all (safe 7)=true := by
  rw [left_value_137257]
  simp only [weighted_append,List.all_append,table_137257_0,table_137257_3,table_137257_6,Bool.true_and]

private theorem no_u_137257 {n T : ℕ} (hUN : 137257∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣92663510812523946443305052106891260977149470894) (hCop : Nat.Coprime 137257 T)
    (hn : 1<n) (hBelow : n<137257*T) (hCut : 7*n^2<137257*T) (hFifth : n^5<(137257*T)^2) : False := by
  have hDiscard : T.Coprime 29 :=
    (hCop.symm.pow_right 1).of_dvd_right (by decide : 29∣137257^1)
  have hSmall : T∣3195293476293929187700174210582457275074119686 := hDiscard.dvd_mul_left.mp hConst
  have hCov := shifted_product_cover (show Nat.Coprime 137257 3053 by decide)
    (show Nat.Coprime 137257 1046607755091362328103561811523896912896862 by decide) (show Nat.Coprime 3053 1046607755091362328103561811523896912896862 by decide)
    (show CRTWeights 137257 3053 330652113 88393509 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 419045621 1046607755091362328103561811523896912896862 411705355875849594280428130798261837969812471452435 26871040799826244235734680823654500235035974288868 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_9 n) (show 0<137257 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_137257 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣137257)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(7*phase (n:ℤ)+6)^7+7^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 7*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((2535280727)*(n:ℤ)^0 + (6805863967)*(n:ℤ)^1 + (9677666796)*(n:ℤ)^2 + (10450416298)*(n:ℤ)^3 + (9411484390)*(n:ℤ)^4 + (6603734410)*(n:ℤ)^5 + (2776439568)*(n:ℤ)^6 + (-984213118)*(n:ℤ)^7 + (-4143004733)*(n:ℤ)^8 + (-5640525240)*(n:ℤ)^9 + (-5058133878)*(n:ℤ)^10 + (-3202456201)*(n:ℤ)^11 + (-663926921)*(n:ℤ)^12 + (1529117667)*(n:ℤ)^13 + (2393131923)*(n:ℤ)^14 + (2178388884)*(n:ℤ)^15 + (1113783083)*(n:ℤ)^16 + (-332476074)*(n:ℤ)^17 + (-1024016896)*(n:ℤ)^18 + (-815660517)*(n:ℤ)^19 + (-281651706)*(n:ℤ)^20 + (263533760)*(n:ℤ)^21 + (396947726)*(n:ℤ)^22 + (79883671)*(n:ℤ)^23 + (-127649165)*(n:ℤ)^24 + (-57648010)*(n:ℤ)^25 + (17294403)*(n:ℤ)^26 + (11529602)*(n:ℤ)^27 + (-823543)*(n:ℤ)^28 + (-823543)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣92663510812523946443305052106891260977149470894 := by exact_mod_cast bezout hF hR
  have hUC : u∣137257 := hU
  rcases two_prime_options prime_29 prime_4733 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_29 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth
  · subst u
    exact no_u_4733 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_137257 hUN hF hR hCap (coprime_shift_phi hu7 hUN hF) hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase6q7

namespace A066023.NegativePhaseKernel.Phase1q8

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (5571693569)*n^0 + (-5342675016)*n^1 + (1124199160)*n^2 + (-7536043984)*n^3 + (-199176768)*n^4 + (-9012716216)*n^5

private def remCoeffs : List ℤ := [5571693569,-5342675016,1124199160,-7536043984,-199176768,-9012716216]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (8*phase n+1)^7+8^7=cyclotomic n*((-5569596416)*n^0 + (-226921344)*n^1 + (4218477312)*n^2 + (6411866944)*n^3 + (7735445312)*n^4 + (9213524992)*n^5 + (9021662720)*n^6 + (5608264704)*n^7 + (363256320)*n^8 + (-3818096128)*n^9 + (-5420613632)*n^10 + (-5654233088)*n^11 + (-5524291584)*n^12 + (-3573993472)*n^13 + (835104768)*n^14 + (5132320768)*n^15 + (5757566976)*n^16 + (2018050048)*n^17 + (-2307293184)*n^18 + (-3270672384)*n^19 + (-1233125376)*n^20 + (864550912)*n^21 + (1139802112)*n^22 + (192675840)*n^23 + (-335806464)*n^24 + (-146800640)*n^25 + (44040192)*n^26 + (29360128)*n^27 + (-2097152)*n^28 + (-2097152)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣937345062198987047407190522929780845122522990636789 := by
  let U := (-6287229431092042965247334602673428188853886648732672)*n^0 + (13495024835011248015676554372313406666647022060477568)*n^1 + (-7794540731884532746646658709164490144969285943464192)*n^2 + (5490722208514335162703946226412486645610292662842176)*n^3 + (7043038967443491043382514843901584927743021852550464)*n^4
  let V := (1296656825042818504768801136773932485082869)*n^0 + (-2307133025789907977847217872593730024526744)*n^1 + (2475518859423870656569051717525966559586152)*n^2 + (-1341833407878085543538901136244725053338160)*n^3 + (-189506087830002420136029882788700538965760)*n^4 + (781455756361239793792983090182497423454104)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=937345062198987047407190522929780845122522990636789 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [4,13]) :=
  prime_covered_by_coeffs [4,13] [1,28,28] [24,26,10,5] [4611056745,573787326,-1938339134,-6110488268,-7454785155,-10042180317,-9448365835,-3142174000,-1553916588]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [22,27,39]) :=
  prime_covered_by_coeffs [22,27,39] [10,31] [22,40,35] [2850634458,2449509068,140340834,-7158572716,-6197132039,-10930427137,-8546042687,-7335931803]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [51]) :=
  prime_covered_by_coeffs [51] [24,34,37,69] [45,51,21,52,69] [3531355080,615999948,-1477209840,-1468393406,-3705144507,-12453146314,-10959658934,-10135369962,-6794428736,-8758836885]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_197 (n : ℕ) : Certified n (cyclotomic n) (rem n) 197 (primeRows 197 [33]) :=
  prime_covered_by_coeffs [33] [42,27,171,102] [139,25,71,86,68] [3931296478,-3062636995,2123284525,-4667865046,-1100829536,-10453943500,-4117328404,-5936462154,-4003236623,-3110988338]
    prime_197 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_631 (n : ℕ) : Certified n (cyclotomic n) (rem n) 631 (primeRows 631 [498]) :=
  prime_covered_by_coeffs [498] [122,66,87,28] [257,53,81,235,209] [2269295163,-1708031252,724349584,-1585720184,-714078132,-6005826109,-3216830411,-3727210375,-3422529723,-2985194436]
    prime_631 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1583 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1583 (primeRows 1583 [908]) :=
  prime_covered_by_coeffs [908] [1163,695,104,1025] [262,924,188,186,586] [922162803,2367949465,-2270760040,-570923183,-2863464709,-4348612613,-5753707195,-3883486608,-1132711815,-3336356097]
    prime_1583 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_21617 (n : ℕ) : Certified n (cyclotomic n) (rem n) 21617 (primeRows 21617 [3864]) :=
  prime_covered_by_coeffs [3864] [14469,4011,16146,6248] [465,14331,3964,15123,16363] [119851854,3578831320,-2496041528,3501364471,-4314335497,-4965495724,-10432673132,-7496453951,-6455957662,-6822180480]
    prime_21617 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_583367 (n : ℕ) : Certified n (cyclotomic n) (rem n) 583367 (primeRows 583367 [475360]) :=
  prime_covered_by_coeffs [475360] [330373,388003,73647,270370] [48375,508419,37707,259555,235220] [462025924,4412836120,-4202916012,2488506828,-6642228987,-3062102441,-10767373359,-3709788318,-4090299789,-3634026450]
    prime_583367 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1443331 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1443331 (primeRows 1443331 [177749]) :=
  prime_covered_by_coeffs [177749] [1221467,886642,222157,1001642] [99273,1031863,330455,654397,221556] [383223763,3615831063,-2466594321,1588325691,-6711023984,-2798107348,-9733178916,-3310601363,-4116881895,-1383481234]
    prime_1443331 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_3529037 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3529037 (primeRows 3529037 [3396507]) :=
  prime_covered_by_coeffs [3396507] [1717322,446794,1912460,3190877] [2644722,2714471,3278141,2455654,552993] [4175524531,281751214,1908581573,-5868747117,-7746167128,-13962681859,-12185173637,-9691438017,-6302641765,-1412274503]
    prime_3529037 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_13873217 (n : ℕ) : Certified n (cyclotomic n) (rem n) 13873217 (primeRows 13873217 [5825069]) :=
  prime_covered_by_coeffs [5825069] [3734775,9604541,291023,11131362] [10528909,10515151,4902479,13024082,7810199] [4228568945,168285420,-1227352904,-1524617941,-7344784826,-11606495671,-13343434873,-7614437928,-8573207299,-5073884966]
    prime_13873217 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_60375617 (n : ℕ) : Certified n (cyclotomic n) (rem n) 60375617 (primeRows 60375617 [42285664]) :=
  prime_covered_by_coeffs [42285664] [54798225,33089913,19019425,11032644] [57087687,15282772,21638084,12668824,50316238] [5268270776,-3641371261,1707441253,-7586719757,1829291171,-15489790765,-2997177371,-9552310308,-2057160611,-7511078092]
    prime_60375617 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 87 1161 (primeRows 29 [4,13]) (primeRows 43 [22,27,39])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1247 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 29 43 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_29 n) (cover_43 n)

private def merge_1 : List Row := combineWeighted 19952 68586 merge_0 (primeRows 71 [51])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 88537 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 1247 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_71 n)

private def merge_2 : List Row := combineWeighted 40385 83923 (primeRows 197 [33]) (primeRows 631 [498])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 124307 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 197 631 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_197 n) (cover_631 n)

private def merge_3 : List Row := combineWeighted 130398043 66379939 merge_2 (primeRows 1583 [908])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 196777981 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 124307 1583 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_1583 n)

private def merge_4 : List Row := combineWeighted 468725150742 3785024464536 merge_3 (primeRows 21617 [3864])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4253749615277 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 196777981 21617 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_21617 n)

private def merge_5 : List Row := combineWeighted 1635371054591703758 846126097223593902 merge_4 (primeRows 583367 [475360])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2481497151815297659 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 4253749615277 583367 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_583367 n)

private def merge_6 : List Row := combineWeighted 2983839027743027440599665 597782737883697944862465 merge_5 (primeRows 1443331 [177749])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3581621765626725385462129 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 2481497151815297659 1443331 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_1443331 n)

private def merge_7 : List Row := combineWeighted 9391348941919242872867935678126 3248326788982799201267179661648 merge_6 (primeRows 3529037 [3396507])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 12639675730902042074135115339773 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 3581621765626725385462129 3529037 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_3529037 n)

private def merge_8 : List Row := combineWeighted 118288797157594418714097775095841153463 57064167066843216723508767332858406279 merge_7 (primeRows 13873217 [5825069])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 175352964224437635437606542428699559741 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 12639675730902042074135115339773 13873217 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_13873217 n)

private def merge_9 : List Row := combineWeighted 7104897746438711434744497978524065579520557254 3482145661390637282822062023845348847470677944 merge_8 (primeRows 60375617 [42285664])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 10587043407829348717566560002369414426991235197 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 175352964224437635437606542428699559741 60375617 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_60375617 n)

private def left_1273609 : List Row := combineWeighted 94873681628 17887838406 [( 1273609, 1273608 )] (merge_1)

private def chunk_1273609_0 : List Row := [(1273609,1273608),(90426239,47123532),(54765187,30566615)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1273609_0 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 chunk_1273609_0 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_1273609_3 : List Row := [(3888328277,3754599331),(54765187,22924961),(3888328277,680107205)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1273609_3 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 chunk_1273609_3 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_1273609_6 : List Row := [(54765187,48397141),(3888328277,1855648312),(36934661,16556916)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1273609_6 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 chunk_1273609_6 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_1273609_9 : List Row := [(2622360931,1493943356),(1588190423,1235400729),(112761520033,85409493148)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1273609_9 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 chunk_1273609_9 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_1273609_12 : List Row := [(1588190423,570576831),(112761520033,43451718252),(1588190423,1198466068)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1273609_12 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 chunk_1273609_12 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_1273609_15 : List Row := [(112761520033,32962274528),(36934661,24198570),(2622360931,1132238400)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1273609_15 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 chunk_1273609_15 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_1273609_18 : List Row := [(1588190423,578218485),(112761520033,3754599331),(1588190423,1501585010)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1273609_18 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 chunk_1273609_18 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_1273609_21 : List Row := [(112761520033,74558344468),(1588190423,541283824),(112761520033,64068900744)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_1273609_21 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 chunk_1273609_21 (merge_9)).all (safe 8)=true := by
  decide +kernel

private theorem left_value_1273609 : left_1273609=chunk_1273609_0 ++ chunk_1273609_3 ++ chunk_1273609_6 ++ chunk_1273609_9 ++ chunk_1273609_12 ++ chunk_1273609_15 ++ chunk_1273609_18 ++ chunk_1273609_21 := by decide +kernel

private theorem table_1273609 :
    (combineWeighted 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 left_1273609 (merge_9)).all (safe 8)=true := by
  rw [left_value_1273609]
  simp only [weighted_append,List.all_append,table_1273609_0,table_1273609_3,table_1273609_6,table_1273609_9,table_1273609_12,table_1273609_15,table_1273609_18,table_1273609_21,Bool.true_and]

private theorem no_u_1273609 {n T : ℕ} (hUN : 1273609∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣937345062198987047407190522929780845122522990636789) 
    (hn : 1<n) (hBelow : n<1273609*T) (hCut : 8*n^2<1273609*T) (hFifth : n^5<(1273609*T)^2) : False := by
  have hSmall : T∣937345062198987047407190522929780845122522990636789 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 1273609 88537 by decide)
    (show Nat.Coprime 1273609 10587043407829348717566560002369414426991235197 by decide) (show Nat.Coprime 88537 10587043407829348717566560002369414426991235197 by decide)
    (show CRTWeights 1273609 88537 94873681628 17887838406 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 112761520033 10587043407829348717566560002369414426991235197 1146875453368081734379865093517756981790209428088791327523 46935653954107960081359421200318270585441955493138873979 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_1 n) (cover_merge_9 n) (show 0<1273609 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_1273609 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣1273609)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(8*phase (n:ℤ)+1)^7+8^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 8*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-5569596416)*(n:ℤ)^0 + (-226921344)*(n:ℤ)^1 + (4218477312)*(n:ℤ)^2 + (6411866944)*(n:ℤ)^3 + (7735445312)*(n:ℤ)^4 + (9213524992)*(n:ℤ)^5 + (9021662720)*(n:ℤ)^6 + (5608264704)*(n:ℤ)^7 + (363256320)*(n:ℤ)^8 + (-3818096128)*(n:ℤ)^9 + (-5420613632)*(n:ℤ)^10 + (-5654233088)*(n:ℤ)^11 + (-5524291584)*(n:ℤ)^12 + (-3573993472)*(n:ℤ)^13 + (835104768)*(n:ℤ)^14 + (5132320768)*(n:ℤ)^15 + (5757566976)*(n:ℤ)^16 + (2018050048)*(n:ℤ)^17 + (-2307293184)*(n:ℤ)^18 + (-3270672384)*(n:ℤ)^19 + (-1233125376)*(n:ℤ)^20 + (864550912)*(n:ℤ)^21 + (1139802112)*(n:ℤ)^22 + (192675840)*(n:ℤ)^23 + (-335806464)*(n:ℤ)^24 + (-146800640)*(n:ℤ)^25 + (44040192)*(n:ℤ)^26 + (29360128)*(n:ℤ)^27 + (-2097152)*(n:ℤ)^28 + (-2097152)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣937345062198987047407190522929780845122522990636789 := by exact_mod_cast bezout hF hR
  have hUC : u∣1273609 := hU
  have hOnly : u=1273609 := ((Nat.dvd_prime prime_1273609).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_1273609 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase1q8

namespace A066023.NegativePhaseKernel.Phase3q8

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (3739038859)*n^0 + (-6713383432)*n^1 + (-2091650120)*n^2 + (-9848071632)*n^3 + (-3042979520)*n^4 + (-9171483384)*n^5

private def remCoeffs : List ℤ := [3739038859,-6713383432,-2091650120,-9848071632,-3042979520,-9171483384]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (8*phase n+3)^7+8^7=cyclotomic n*((-3736939520)*n^0 + (2976484736)*n^1 + (8805441792)*n^2 + (11942275520)*n^3 + (12903095744)*n^4 + (12260326400)*n^5 + (9317672448)*n^6 + (4135613440)*n^7 + (-2033436160)*n^8 + (-6857614848)*n^9 + (-8425439232)*n^10 + (-7377993728)*n^11 + (-4814602240)*n^12 + (-982904832)*n^13 + (3016986624)*n^14 + (5433262080)*n^15 + (4680417280)*n^16 + (986775552)*n^17 + (-2404548608)*n^18 + (-2857795584)*n^19 + (-1056964608)*n^20 + (798490624)*n^21 + (1095761920)*n^22 + (196345856)*n^23 + (-332136448)*n^24 + (-146800640)*n^25 + (44040192)*n^26 + (29360128)*n^27 + (-2097152)*n^28 + (-2097152)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣72747085533779248804046023591992561165783815449601520017 := by
  let U := (-97625115724598222074007855823005071421477831125349856256)*n^0 + (346496951801363169101190497130417326980474089985251432064)*n^1 + (255164060385704120693863663571907443067403661303945556736)*n^2 + (45220991008004125819231288177262893676565443184206836800)*n^3 + (816713624013096007410782264829189048601714160063882908224)*n^4
  let V := (45565774436466607173620144346030620535805896147)*n^0 + (-36967134488381452243838402012000045793638448824)*n^1 + (9652511746032576807232955527994594636462822984)*n^2 + (54033863041469255240921951406800044568520277392)*n^3 + (-113664017325913039375547766173932811217250038016)*n^4 + (89049239890450420011444275744128530015959102136)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=72747085533779248804046023591992561165783815449601520017 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [32]) :=
  prime_covered_by_coeffs [32] [10,36,20,13] [29,16,14,31,9] [2521677371,-3136360413,-2691289404,-6910177736,-10454934664,-13437099951,-11940942305,-7241064585,-7248902339,-1919612801]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_211 (n : ℕ) : Certified n (cyclotomic n) (rem n) 211 (primeRows 211 [153]) :=
  prime_covered_by_coeffs [153] [192,185,40,82] [177,131,84,210,73] [3136539708,-3310212213,-4434104439,-8511094277,-14887507360,-17907793407,-17430616609,-10086917215,-10180801022,-3173072450]
    prime_211 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_379 (n : ℕ) : Certified n (cyclotomic n) (rem n) 379 (primeRows 379 [241]) :=
  prime_covered_by_coeffs [241] [93,113,202,231] [281,207,168,41,6] [2772216147,-2935302640,-3560067350,-11015376060,-9229128709,-13159888077,-7456565851,-4550553558,-1040339567,-145194987]
    prime_379 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_953 (n : ℕ) : Certified n (cyclotomic n) (rem n) 953 (primeRows 953 [425]) :=
  prime_covered_by_coeffs [425] [578,269,161,631] [571,367,191,649,900] [2240284564,-2582491793,-3089178925,-5505251324,-7075697421,-16405244695,-12823743009,-13210820045,-9119595262,-8661421873]
    prime_953 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1009 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1009 (primeRows 1009 [904]) :=
  prime_covered_by_coeffs [904] [949,715,380,500] [554,206,296,734,338] [2052950971,-2922668401,-1422176066,-5083665592,-7926134936,-12316431682,-10629841262,-8203126125,-7691175304,-3072310588]
    prime_1009 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_4019 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4019 (primeRows 4019 [2468]) :=
  prime_covered_by_coeffs [2468] [546,2325,2962,66] [632,266,2434,3513,2002] [587975258,-808229408,1491201223,-2484571278,-6402683927,-12780337623,-12100021377,-13119984329,-9532586744,-4568626458]
    prime_4019 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_4327 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4327 (primeRows 4327 [2359]) :=
  prime_covered_by_coeffs [2359] [1677,246,3612,3367] [1380,373,3223,1100,1416] [1192482928,-1818767655,1539254232,-7371115416,-3860474588,-13251439652,-6245237268,-10827787809,-3327360925,-3001345151]
    prime_4327 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_8681 (n : ℕ) : Certified n (cyclotomic n) (rem n) 8681 (primeRows 8681 [1552]) :=
  prime_covered_by_coeffs [1552] [1547,3564,1965,6695] [6335,1207,4072,1142,204] [2728580944,-4379249411,-705942988,-10134670019,-5366319199,-12168386805,-4047251179,-4933805962,-1278032698,-215526161]
    prime_8681 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_12713 (n : ℕ) : Certified n (cyclotomic n) (rem n) 12713 (primeRows 12713 [6281]) :=
  prime_covered_by_coeffs [6281] [9424,10834,92,6689] [7170,7364,5019,2533,7514] [2108779095,-1620441835,-3592248165,-8671208298,-7374122305,-15207899113,-9712368623,-10047821321,-3625919573,-5420791799]
    prime_12713 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_19391 (n : ℕ) : Certified n (cyclotomic n) (rem n) 19391 (primeRows 19391 [3488]) :=
  prime_covered_by_coeffs [3488] [18025,12715,15490,1815] [870,13740,4577,18877,10701] [167756373,2348189899,-3968234907,131379794,-12080370440,-10633198311,-17958263889,-10561828600,-10607653843,-5061319359]
    prime_19391 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_24571 (n : ℕ) : Certified n (cyclotomic n) (rem n) 24571 (primeRows 24571 [11515]) :=
  prime_covered_by_coeffs [11515] [4947,18197,11429,9501] [167,7421,12719,10131,15653] [25412865,1083646264,-106324072,-2632130751,-4463820249,-11218359450,-9738172958,-12275950833,-5720078816,-5842710081]
    prime_24571 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_44017 (n : ℕ) : Certified n (cyclotomic n) (rem n) 44017 (primeRows 44017 [2770]) :=
  prime_covered_by_coeffs [2770] [25458,12792,10940,18713] [25937,38708,1335,24733,42824] [2203227183,-667794487,-7022767525,-5745001830,-10651311579,-16085655677,-15726136195,-11569161059,-8113929925,-8922907159]
    prime_44017 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_4842251 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4842251 (primeRows 4842251 [4635174]) :=
  prime_covered_by_coeffs [4635174] [615032,3004133,234206,2210034] [1074022,1254302,3631404,4427720,1041803] [829327104,-520509486,601140287,-4341823013,-10128749976,-13564926933,-14112793627,-11779350821,-9041031868,-1973230818]
    prime_4842251 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_112882841 (n : ℕ) : Certified n (cyclotomic n) (rem n) 112882841 (primeRows 112882841 [71399977]) :=
  prime_covered_by_coeffs [71399977] [8795641,92077209,47947911,19096978] [54478762,58444576,52160906,83427433,86149488] [1804509936,-1304097913,-2757546675,-6174491154,-9641948651,-17221719221,-15029227955,-14002723244,-9100625339,-6999457054]
    prime_112882841 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 2322 6752 (primeRows 43 [32]) (primeRows 211 [153])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 9073 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 43 211 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_43 n) (cover_211 n)

private def merge_1 : List Row := combineWeighted 3139258 299410 merge_0 (primeRows 379 [241])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3438667 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 9073 379 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_379 n)

private def merge_2 : List Row := combineWeighted 863105417 2413944235 merge_1 (primeRows 953 [425])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3277049651 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 3438667 953 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_953 n)

private def merge_3 : List Row := combineWeighted 1310819860400 1995723237460 merge_2 (primeRows 1009 [904])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3306543097859 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 3277049651 1009 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_1009 n)

private def merge_4 : List Row := combineWeighted 15075269 2314945 (primeRows 4019 [2468]) (primeRows 4327 [2359])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 17390213 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 4019 4327 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_4019 n) (cover_4327 n)

private def merge_5 : List Row := combineWeighted 150894878201 69560853 merge_4 (primeRows 8681 [1552])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 150964439053 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 17390213 8681 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_8681 n)

private def merge_6 : List Row := combineWeighted 653826985538543 1265383928142247 merge_5 (primeRows 12713 [6281])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1919210913680789 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 150964439053 12713 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_12713 n)

private def merge_7 : List Row := combineWeighted 27051277828330720955 10164140998853458545 merge_6 (primeRows 19391 [3488])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 37215418827184179499 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 1919210913680789 19391 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_19391 n)

private def merge_8 : List Row := combineWeighted 880777317382967976202833 33642738619774498267097 merge_7 (primeRows 24571 [11515])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 914420056002742474469929 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 37215418827184179499 24571 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_24571 n)

private def merge_9 : List Row := combineWeighted 28066294778892174768905530797 12183732826180540729837333997 merge_8 (primeRows 44017 [2770])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 40250027605072715498742864793 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 914420056002742474469929 44017 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_44017 n)

private def merge_10 : List Row := combineWeighted 68626417816731795143503080700659379 126274318603959166553000055086109665 merge_9 (primeRows 4842251 [4635174])

private theorem cover_merge_10 (n : ℕ) : Certified n (cyclotomic n) (rem n) 194900736420690961696503135786769043 merge_10 :=
  combine_certified_weighted (show Nat.Coprime 40250027605072715498742864793 4842251 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_9 n) (cover_4842251 n)

private def merge_11 : List Row := combineWeighted 12182639477069332928830419982788043386513399 9818309363090434010493033750231216398177765 merge_10 (primeRows 112882841 [71399977])

private theorem cover_merge_11 (n : ℕ) : Certified n (cyclotomic n) (rem n) 22000948840159766939323453733019259784691163 merge_11 :=
  combine_certified_weighted (show Nat.Coprime 194900736420690961696503135786769043 112882841 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_10 n) (cover_112882841 n)

private def left_71 : List Row := combineWeighted 95889749837912 138874810110078 [( 71, 70 )] (merge_3)

private def chunk_71_0 : List Row := [(71,70),(71639,59426),(67663,425)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_0 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_0 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_3 : List Row := [(68271967,56296041),(26909,21086),(27151181,23270462)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_3 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_3 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_6 : List Row := [(25644277,24562094),(25875075493,3742982259),(14981,1419)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_6 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_6 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_9 : List Row := [(15115829,345982),(14276893,271077),(14405385037,1285191447)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_9 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_9 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_12 : List Row := [(5677799,5079978),(5728899191,5154843671),(5410942447,4768753339)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_12 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_12 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_15 : List Row := [(5459640929023,1168121379444),(3053,1064),(3080477,2351874)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_15 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_15 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_18 : List Row := [(2909509,2165641),(2935694581,261111942),(1157087,101813)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_18 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_18 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_21 : List Row := [(1167500783,430538177),(1102703911,947756066),(1112628246199,29618057752)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_21 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_21 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_24 : List Row := [(644183,181191),(649980647,544515826),(613906399,514239225)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_24 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_24 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_27 : List Row := [(619431556591,519879052779),(244145357,84569164),(246342665213,131190625873)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_27 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_27 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_71_30 : List Row := [(232670525221,31823465574),(234764559947989,61224171598697)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_71_30 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 chunk_71_30 (merge_11)).all (safe 8)=true := by
  decide +kernel

private theorem left_value_71 : left_71=chunk_71_0 ++ chunk_71_3 ++ chunk_71_6 ++ chunk_71_9 ++ chunk_71_12 ++ chunk_71_15 ++ chunk_71_18 ++ chunk_71_21 ++ chunk_71_24 ++ chunk_71_27 ++ chunk_71_30 := by decide +kernel

private theorem table_71 :
    (combineWeighted 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 left_71 (merge_11)).all (safe 8)=true := by
  rw [left_value_71]
  simp only [weighted_append,List.all_append,table_71_0,table_71_3,table_71_6,table_71_9,table_71_12,table_71_15,table_71_18,table_71_21,table_71_24,table_71_27,table_71_30,Bool.true_and]

private theorem no_u_71 {n T : ℕ} (hUN : 71∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣72747085533779248804046023591992561165783815449601520017) 
    (hn : 1<n) (hBelow : n<71*T) (hCut : 8*n^2<71*T) (hFifth : n^5<(71*T)^2) : False := by
  have hSmall : T∣72747085533779248804046023591992561165783815449601520017 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 71 3306543097859 by decide)
    (show Nat.Coprime 71 22000948840159766939323453733019259784691163 by decide) (show Nat.Coprime 3306543097859 22000948840159766939323453733019259784691163 by decide)
    (show CRTWeights 71 3306543097859 95889749837912 138874810110078 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 234764559947989 22000948840159766939323453733019259784691163 4439986912141026366797675602243162334611835033156342461474 725056160757300298289592072788309508158815863765365459734 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_3 n) (cover_merge_11 n) (show 0<71 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_71 hn hBelow hCut hFifth

private def left_9479 : List Row := combineWeighted 21492530136083501 9850191888521961 [( 9479, 9478 )] (merge_3)

private def chunk_9479_0 : List Row := [(9479,9478),(9564311,4275028),(9033487,3109111)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_0 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_0 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_3 : List Row := [(9114788383,1773672563),(3592541,2369749),(3624873869,3332655256)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_3 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_3 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_6 : List Row := [(3423691573,2053710660),(3454504797157,1214040527502),(2000069,1658824)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_6 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_6 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_9 : List Row := [(2018069621,61660894),(1906065757,969692220),(1923220348813,1733583465333)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_9 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_9 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_12 : List Row := [(758026151,149663930),(764848386359,405693654715),(722398921903,515607446610)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_12 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_12 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_15 : List Row := [(728900512200127,301755957880161),(407597,37915),(411265373,386847468)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_15 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_15 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_18 : List Row := [(388439941,84410494),(391935900469,92921556393),(154479263,74220569)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_18 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_18 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_21 : List Row := [(155869576367,64955511029),(147218737639,132153990434),(148543706277751,35759088499072)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_21 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_21 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_24 : List Row := [(86002967,65661032),(86776993703,26296565967),(81960827551,6687889491)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_24 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_24 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_27 : List Row := [(82698474998959,5580024162959),(32595124493,12278082346),(32888480613437,1935390427433)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_27 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_27 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_9479_30 : List Row := [(31063153641829,20742777259894),(31342722024605461,22168771323883971)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_9479_30 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 chunk_9479_30 (merge_11)).all (safe 8)=true := by
  decide +kernel

private theorem left_value_9479 : left_9479=chunk_9479_0 ++ chunk_9479_3 ++ chunk_9479_6 ++ chunk_9479_9 ++ chunk_9479_12 ++ chunk_9479_15 ++ chunk_9479_18 ++ chunk_9479_21 ++ chunk_9479_24 ++ chunk_9479_27 ++ chunk_9479_30 := by decide +kernel

private theorem table_9479 :
    (combineWeighted 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 left_9479 (merge_11)).all (safe 8)=true := by
  rw [left_value_9479]
  simp only [weighted_append,List.all_append,table_9479_0,table_9479_3,table_9479_6,table_9479_9,table_9479_12,table_9479_15,table_9479_18,table_9479_21,table_9479_24,table_9479_27,table_9479_30,Bool.true_and]

private theorem no_u_9479 {n T : ℕ} (hUN : 9479∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣72747085533779248804046023591992561165783815449601520017) 
    (hn : 1<n) (hBelow : n<9479*T) (hCut : 8*n^2<9479*T) (hFifth : n^5<(9479*T)^2) : False := by
  have hSmall : T∣72747085533779248804046023591992561165783815449601520017 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 9479 3306543097859 by decide)
    (show Nat.Coprime 9479 22000948840159766939323453733019259784691163 by decide) (show Nat.Coprime 3306543097859 22000948840159766939323453733019259784691163 by decide)
    (show CRTWeights 9479 3306543097859 21492530136083501 9850191888521961 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 31342722024605461 22000948840159766939323453733019259784691163 501084339851251957952019878664776377413417943107585919617533 188485283923441541461532378963721109877046843539186888623611 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_3 n) (cover_merge_11 n) (show 0<9479 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_9479 hn hBelow hCut hFifth

private def left_673009 : List Row := combineWeighted 1619971353390962012 605361910356025720 [( 673009, 673008 )] (merge_3)

private def chunk_673009_0 : List Row := [(673009,673008),(679066081,214689870),(641377577,75377007)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_0 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_0 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_3 : List Row := [(647149975193,448398303330),(255070411,113738520),(257366044699,61330637160)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_3 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_3 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_6 : List Row := [(243082101683,183509364029),(245269840598147,111758194036526),(142004899,105662412)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_6 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_6 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_9 : List Row := [(143282943091,127200047017),(135330668747,27654612818),(136548644765723,69046295673788)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_9 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_9 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_12 : List Row := [(53819856721,3939794685),(54304235431489,9583874291023),(51290323455113,9906793431349)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_12 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_12 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_15 : List Row := [(51751936366209017,46222488226488162),(28939387,24901332),(29199841483,11079747166)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_15 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_15 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_18 : List Row := [(27579235811,12902928547),(27827448933299,24392947385471),(10968027673,9806414138)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_18 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_18 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_21 : List Row := [(11066739922057,5208651531140),(10452530372369,426591465712),(10546603145720321,8205662933775377)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_21 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_21 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_24 : List Row := [(6106210657,4365809382),(6161166552913,4712254225929),(5819218756121,5170220025204)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_24 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_24 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_27 : List Row := [(5871591724926089,3892408349114032),(2314253839003,273039078290),(2335082123554027,824147405763358)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_27 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_27 (merge_11)).all (safe 8)=true := by
  decide +kernel

private def chunk_673009_30 : List Row := [(2205483908569859,2164100378546095),(2225333263746987731,1495276706480340638)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_673009_30 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 chunk_673009_30 (merge_11)).all (safe 8)=true := by
  decide +kernel

private theorem left_value_673009 : left_673009=chunk_673009_0 ++ chunk_673009_3 ++ chunk_673009_6 ++ chunk_673009_9 ++ chunk_673009_12 ++ chunk_673009_15 ++ chunk_673009_18 ++ chunk_673009_21 ++ chunk_673009_24 ++ chunk_673009_27 ++ chunk_673009_30 := by decide +kernel

private theorem table_673009 :
    (combineWeighted 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 left_673009 (merge_11)).all (safe 8)=true := by
  rw [left_value_673009]
  simp only [weighted_append,List.all_append,table_673009_0,table_673009_3,table_673009_6,table_673009_9,table_673009_12,table_673009_15,table_673009_18,table_673009_21,table_673009_24,table_673009_27,table_673009_30,Bool.true_and]

private theorem no_u_673009 {n T : ℕ} (hUN : 673009∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣72747085533779248804046023591992561165783815449601520017) 
    (hn : 1<n) (hBelow : n<673009*T) (hCut : 8*n^2<673009*T) (hFifth : n^5<(673009*T)^2) : False := by
  have hSmall : T∣72747085533779248804046023591992561165783815449601520017 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 673009 3306543097859 by decide)
    (show Nat.Coprime 673009 22000948840159766939323453733019259784691163 by decide) (show Nat.Coprime 3306543097859 22000948840159766939323453733019259784691163 by decide)
    (show CRTWeights 673009 3306543097859 1619971353390962012 605361910356025720 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 2225333263746987731 22000948840159766939323453733019259784691163 34289995904811233429216080502461153254646192488799453523433540 14669447383192005029146129789162168342976807363121415861687614 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_3 n) (cover_merge_11 n) (show 0<673009 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_673009 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣673009)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(8*phase (n:ℤ)+3)^7+8^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 8*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((-3736939520)*(n:ℤ)^0 + (2976484736)*(n:ℤ)^1 + (8805441792)*(n:ℤ)^2 + (11942275520)*(n:ℤ)^3 + (12903095744)*(n:ℤ)^4 + (12260326400)*(n:ℤ)^5 + (9317672448)*(n:ℤ)^6 + (4135613440)*(n:ℤ)^7 + (-2033436160)*(n:ℤ)^8 + (-6857614848)*(n:ℤ)^9 + (-8425439232)*(n:ℤ)^10 + (-7377993728)*(n:ℤ)^11 + (-4814602240)*(n:ℤ)^12 + (-982904832)*(n:ℤ)^13 + (3016986624)*(n:ℤ)^14 + (5433262080)*(n:ℤ)^15 + (4680417280)*(n:ℤ)^16 + (986775552)*(n:ℤ)^17 + (-2404548608)*(n:ℤ)^18 + (-2857795584)*(n:ℤ)^19 + (-1056964608)*(n:ℤ)^20 + (798490624)*(n:ℤ)^21 + (1095761920)*(n:ℤ)^22 + (196345856)*(n:ℤ)^23 + (-332136448)*(n:ℤ)^24 + (-146800640)*(n:ℤ)^25 + (44040192)*(n:ℤ)^26 + (29360128)*(n:ℤ)^27 + (-2097152)*(n:ℤ)^28 + (-2097152)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣72747085533779248804046023591992561165783815449601520017 := by exact_mod_cast bezout hF hR
  have hUC : u∣673009 := hU
  rcases two_prime_options prime_71 prime_9479 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_71 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_9479 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_673009 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase3q8

namespace A066023.NegativePhaseKernel.Phase5q8

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (-186024659)*n^0 + (-8704721032)*n^1 + (-7075302472)*n^2 + (-11763433808)*n^3 + (-6661693248)*n^4 + (-8057304696)*n^5

private def remCoeffs : List ℤ := [-186024659,-8704721032,-7075302472,-11763433808,-6661693248,-8057304696]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (8*phase n+5)^7+8^7=cyclotomic n*((188199936)*n^0 + (8893795968)*n^1 + (15785973504)*n^2 + (18865161280)*n^3 + (18518997056)*n^4 + (14997126144)*n^5 + (8762983936)*n^6 + (1374442496)*n^7 + (-5851858432)*n^8 + (-10568803840)*n^9 + (-10989862912)*n^10 + (-8174157824)*n^11 + (-3466330112)*n^12 + (1563455488)*n^13 + (4796313600)*n^14 + (5569052672)*n^15 + (3685842944)*n^16 + (10551296)*n^17 + (-2507309056)*n^18 + (-2450423808)*n^19 + (-880803840)*n^20 + (732430336)*n^21 + (1051721728)*n^22 + (200015872)*n^23 + (-328466432)*n^24 + (-146800640)*n^25 + (44040192)*n^26 + (29360128)*n^27 + (-2097152)*n^28 + (-2097152)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣98973837300399637424955406699121398401782675196161923921 := by
  let U := (97468188251640790703309763103972341766558142192982701056)*n^0 + (44030040467741173020071189129043339763192332663578523264)*n^1 + (667386406397403804191254001775303607937126824748062747392)*n^2 + (443388380077345235895505816451319028563609451794915329088)*n^3 + (968560346805427186212795120958585503142881572786746906176)*n^4
  let V := (-8093814319309391781471528434029042543357292235)*n^0 + (91473076967154169985951096375613456292475633992)*n^1 + (-97604685275189875684476263263166854261099563960)*n^2 + (108570251673001467361973197034842002966777003920)*n^3 + (-164567102834948011534323560658209390099052070656)*n^4 + (120208975997427910378331200813581036149372099256)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=98973837300399637424955406699121398401782675196161923921 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [2]) :=
  prime_covered_by_coeffs [2] [4,0,42,35] [42,2,19,7,8] [-181698504,-8510937969,-7397828241,-15695504584,-11631859895,-16148844457,-6549610175,-6833211917,-2551039043,-1499033431]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_239 (n : ℕ) : Certified n (cyclotomic n) (rem n) 239 (primeRows 239 [141]) :=
  prime_covered_by_coeffs [141] [55,159,195,139] [90,25,201,86,88] [-70051126,-3297387068,-3731323032,-12557483902,-12890168256,-19375068672,-13283325880,-13504627775,-5352122216,-2966706331]
    prime_239 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_743 (n : ℕ) : Certified n (cyclotomic n) (rem n) 743 (primeRows 743 [151]) :=
  prime_covered_by_coeffs [151] [577,273,119,158] [376,114,659,220,301] [-94138992,-4433623041,-5081079646,-14814229043,-14104285994,-21154468439,-13494226201,-13884427840,-5084490849,-3264130166]
    prime_743 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_3347 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3347 (primeRows 3347 [2592]) :=
  prime_covered_by_coeffs [2592] [1185,2806,606,3165] [583,1404,1072,1661,680] [-32402860,-1594272776,-4943456261,-7897297425,-12718670716,-13245328564,-12788784044,-8276557545,-5351997165,-1636978545]
    prime_3347 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_12433 (n : ℕ) : Certified n (cyclotomic n) (rem n) 12433 (primeRows 12433 [10662]) :=
  prime_covered_by_coeffs [10662] [10460,3230,1797,8842] [9195,8446,2604,1599,1704] [-137577151,-6564069345,-11184902137,-15353279622,-15544772295,-15051058697,-9351330391,-4156531821,-1949260477,-1104290774]
    prime_12433 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_16633 (n : ℕ) : Certified n (cyclotomic n) (rem n) 16633 (primeRows 16633 [14830]) :=
  prime_covered_by_coeffs [14830] [4474,1385,9045,14830] [6378,15410,16426,415,4453] [-71332006,-3510211672,-10961442392,-19666839405,-20707180903,-23385481832,-16231358480,-11272558190,-1984506793,-2157108026]
    prime_16633 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_27259 (n : ℕ) : Certified n (cyclotomic n) (rem n) 27259 (primeRows 27259 [17367]) :=
  prime_covered_by_coeffs [17367] [7603,23211,23539,18479] [10599,2873,15171,10382,8167] [-72331169,-3404225652,-3772037658,-10235100690,-11138879747,-15684680964,-11156871116,-10545912643,-5064638692,-2414028667]
    prime_27259 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_142031 (n : ℕ) : Certified n (cyclotomic n) (rem n) 142031 (primeRows 142031 [71662]) :=
  prime_covered_by_coeffs [71662] [102605,99280,73934,133289] [114241,121856,138472,105716,92082] [-149626792,-7161142682,-13340547643,-24157123538,-28948416780,-34574626966,-26750357874,-20440320571,-10316114517,-5223737993]
    prime_142031 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1658119 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1658119 (primeRows 1658119 [1089429]) :=
  prime_covered_by_coeffs [1089429] [359834,749510,980526,1063796] [385762,1293581,1483852,802872,102357] [-43278705,-2170283652,-8603530646,-16136498226,-21285144199,-21562015722,-18380153342,-11162289596,-4312630922,-497383804]
    prime_1658119 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_2543899 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2543899 (primeRows 2543899 [2025113]) :=
  prime_covered_by_coeffs [2025113] [2504157,2237261,483973,492007] [2465553,1203769,1696959,366117,1630637] [-180295543,-8524663036,-11100551864,-20582602055,-18114712091,-25406490258,-14484772006,-13873886219,-5429743758,-5164725155]
    prime_2543899 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_12247369 (n : ℕ) : Certified n (cyclotomic n) (rem n) 12247369 (primeRows 12247369 [5061391]) :=
  prime_covered_by_coeffs [5061391] [1398172,7940064,463395,5745406] [6493031,4927298,12075373,6394198,3951695] [-98622314,-4689711107,-7436473088,-17762565651,-19844936788,-25052532953,-18234147631,-15217688613,-6356057491,-2599742906]
    prime_12247369 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_93629257 (n : ℕ) : Certified n (cyclotomic n) (rem n) 93629257 (primeRows 93629257 [73281960]) :=
  prime_covered_by_coeffs [73281960] [87642739,16935746,70926811,39848039] [81341081,52193799,76515870,4917027,2080963] [-161610240,-7665987911,-11151205118,-21287163782,-18588303148,-20891781509,-10710660243,-7195898978,-571196692,-179078137]
    prime_93629257 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 8127 2151 (primeRows 43 [2]) (primeRows 239 [141])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 10277 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 43 239 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_43 n) (cover_239 n)

private def merge_1 : List Row := combineWeighted 6536172 1099640 merge_0 (primeRows 743 [151])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 7635811 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 10277 743 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_0 n) (cover_743 n)

private def merge_2 : List Row := combineWeighted 9237720 32375532 (primeRows 3347 [2592]) (primeRows 12433 [10662])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 41613251 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 3347 12433 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_3347 n) (cover_12433 n)

private def merge_3 : List Row := combineWeighted 158796165816 533357038068 merge_2 (primeRows 16633 [14830])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 692153203883 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 41613251 16633 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_16633 n)

private def merge_4 : List Row := combineWeighted 13893591261543459 4973812923103239 merge_3 (primeRows 27259 [17367])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 18867404184646697 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 692153203883 27259 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_27259 n)

private def merge_5 : List Row := combineWeighted 1333717934408490364233 1346038349341064657375 merge_4 (primeRows 142031 [71662])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 2679756283749555021607 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 18867404184646697 142031 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_142031 n)

private def merge_6 : List Row := combineWeighted 719613713169254256837278959 3723741096285274166034698275 merge_5 (primeRows 1658119 [1089429])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 4443354809454528422871977233 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 2679756283749555021607 1658119 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_1658119 n)

private def merge_7 : List Row := combineWeighted 7220513772330941050564883211306262 4082932084085624349850716799745206 merge_6 (primeRows 2543899 [2025113])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 11303445856416565400415600011051467 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 4443354809454528422871977233 2543899 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_2543899 n)

private def merge_8 : List Row := combineWeighted 3013283899849384421008191066546111124327 135424188475205309750514415625205283215997 merge_7 (primeRows 12247369 [5061391])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 138437472375054694171522606691751394340323 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 11303445856416565400415600011051467 12247369 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_12247369 n)

private def merge_9 : List Row := combineWeighted 8530230066870636766468205457982048918610235770421 4431567612563759583173686765269862162188211859591 merge_8 (primeRows 93629257 [73281960])

private theorem cover_merge_9 (n : ℕ) : Certified n (cyclotomic n) (rem n) 12961797679434396349641892223251911080798447630011 merge_9 :=
  combine_certified_weighted (show Nat.Coprime 138437472375054694171522606691751394340323 93629257 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_8 n) (cover_93629257 n)

private def left_418993 : List Row := combineWeighted 402979925526 2796371432798 [( 418993, 418992 )] (merge_1)

private def chunk_418993_0 : List Row := [(418993,418992),(311311799,173044108),(100139327,33100446)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_418993_0 :
    (combineWeighted 30391159907301453346845070688248134451027114157862728874381522 11078185104704891936749270030836837629531014270602744115050032 chunk_418993_0 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_418993_3 : List Row := [(74403519961,53407361737),(18016699,1256978),(13386407357,5154032892)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_418993_3 :
    (combineWeighted 30391159907301453346845070688248134451027114157862728874381522 11078185104704891936749270030836837629531014270602744115050032 chunk_418993_3 (merge_9)).all (safe 8)=true := by
  decide +kernel

private def chunk_418993_6 : List Row := [(4305991061,433657754),(3199351358323,1839091840801)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_418993_6 :
    (combineWeighted 30391159907301453346845070688248134451027114157862728874381522 11078185104704891936749270030836837629531014270602744115050032 chunk_418993_6 (merge_9)).all (safe 8)=true := by
  decide +kernel

private theorem left_value_418993 : left_418993=chunk_418993_0 ++ chunk_418993_3 ++ chunk_418993_6 := by decide +kernel

private theorem table_418993 :
    (combineWeighted 30391159907301453346845070688248134451027114157862728874381522 11078185104704891936749270030836837629531014270602744115050032 left_418993 (merge_9)).all (safe 8)=true := by
  rw [left_value_418993]
  simp only [weighted_append,List.all_append,table_418993_0,table_418993_3,table_418993_6,Bool.true_and]

private theorem no_u_418993 {n T : ℕ} (hUN : 418993∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣98973837300399637424955406699121398401782675196161923921) 
    (hn : 1<n) (hBelow : n<418993*T) (hCut : 8*n^2<418993*T) (hFifth : n^5<(418993*T)^2) : False := by
  have hSmall : T∣98973837300399637424955406699121398401782675196161923921 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 418993 7635811 by decide)
    (show Nat.Coprime 418993 12961797679434396349641892223251911080798447630011 by decide) (show Nat.Coprime 7635811 12961797679434396349641892223251911080798447630011 by decide)
    (show CRTWeights 418993 7635811 402979925526 2796371432798 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 3199351358323 12961797679434396349641892223251911080798447630011 30391159907301453346845070688248134451027114157862728874381522 11078185104704891936749270030836837629531014270602744115050032 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_1 n) (cover_merge_9 n) (show 0<418993 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_418993 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣418993)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(8*phase (n:ℤ)+5)^7+8^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 8*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((188199936)*(n:ℤ)^0 + (8893795968)*(n:ℤ)^1 + (15785973504)*(n:ℤ)^2 + (18865161280)*(n:ℤ)^3 + (18518997056)*(n:ℤ)^4 + (14997126144)*(n:ℤ)^5 + (8762983936)*(n:ℤ)^6 + (1374442496)*(n:ℤ)^7 + (-5851858432)*(n:ℤ)^8 + (-10568803840)*(n:ℤ)^9 + (-10989862912)*(n:ℤ)^10 + (-8174157824)*(n:ℤ)^11 + (-3466330112)*(n:ℤ)^12 + (1563455488)*(n:ℤ)^13 + (4796313600)*(n:ℤ)^14 + (5569052672)*(n:ℤ)^15 + (3685842944)*(n:ℤ)^16 + (10551296)*(n:ℤ)^17 + (-2507309056)*(n:ℤ)^18 + (-2450423808)*(n:ℤ)^19 + (-880803840)*(n:ℤ)^20 + (732430336)*(n:ℤ)^21 + (1051721728)*(n:ℤ)^22 + (200015872)*(n:ℤ)^23 + (-328466432)*(n:ℤ)^24 + (-146800640)*(n:ℤ)^25 + (44040192)*(n:ℤ)^26 + (29360128)*(n:ℤ)^27 + (-2097152)*(n:ℤ)^28 + (-2097152)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣98973837300399637424955406699121398401782675196161923921 := by exact_mod_cast bezout hF hR
  have hUC : u∣418993 := hU
  have hOnly : u=418993 := ((Nat.dvd_prime prime_418993).mp hUC).resolve_left (by omega)
  subst u
  exact no_u_418993 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase5q8

namespace A066023.NegativePhaseKernel.Phase7q8

open A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def rem (n : ℤ) : ℤ :=
  (-7063061257)*n^0 + (-11040361416)*n^1 + (-14349735176)*n^2 + (-12780012112)*n^3 + (-11215092672)*n^4 + (-4707015992)*n^5

private def remCoeffs : List ℤ := [-7063061257,-11040361416,-14349735176,-12780012112,-11215092672,-4707015992]

private theorem rem_eq_coeffs (n : ℤ) : rem n=coeffEval n remCoeffs := by
  unfold rem remCoeffs
  simp only [coeffEval]
  ring

set_option maxHeartbeats 2000000 in
private theorem division (n : ℤ) :
    (8*phase n+7)^7+8^7=cyclotomic n*((7065981952)*n^0 + (18112931712)*n^1 + (25425861888)*n^2 + (27260304064)*n^3 + (24387677888)*n^4 + (16914709504)*n^5 + (6882788864)*n^6 + (-2861042688)*n^7 + (-10954384896)*n^8 + (-14662649344)*n^9 + (-13003784192)*n^10 + (-8125300736)*n^11 + (-1534525440)*n^12 + (4071968768)*n^13 + (6179966976)*n^14 + (5539692544)*n^15 + (2773843968)*n^16 + (-910622720)*n^17 + (-2615574528)*n^18 + (-2048557056)*n^19 + (-704643072)*n^20 + (666370048)*n^21 + (1007681536)*n^22 + (203685888)*n^23 + (-324796416)*n^24 + (-146800640)*n^25 + (44040192)*n^26 + (29360128)*n^27 + (-2097152)*n^28 + (-2097152)*n^29)+rem n := by
  unfold phase cyclotomic rem
  ring

private theorem bezout {n T : ℤ} (hF : T∣cyclotomic n) (hR : T∣rem n) :
    T∣23553519681450398778586248793593294165572910298363 := by
  let U := (-36474553094125347886775128153412441347284135169024)*n^0 + (202600150132768401545735951530478888281082886388608)*n^1 + (397651282527471208984885343029435518247712150182144)*n^2 + (446132132684626379230577013496197131686010671859904)*n^3 + (185132387124940375850706655796276706879761041713856)*n^4
  let V := (-8498874721790586710943115489817382949091)*n^0 + (47133295276865284220769401845852220565784)*n^1 + (-33956300958549858143582471572430661850088)*n^2 + (13409313831260813789132181777396313341744)*n^3 + (-38262634013179878564133068229426288895744)*n^4 + (39331157455081868319836091985870760321768)*n^5
  have h := dvd_add (hF.mul_right U) (hR.mul_right V)
  rwa [show cyclotomic n*U+rem n*V=23553519681450398778586248793593294165572910298363 by unfold cyclotomic rem U V; ring] at h

private theorem cover_one_block (n : ℕ) :
    Certified n (cyclotomic n) (rem n) 1 [(1,0)] := local_one n (cyclotomic n) (rem n)

private theorem roots_7 {n : ℕ} (hF : (7:ℤ)∣cyclotomic n)
    (hR : (7:ℤ)∣rem n) : ∃ r∈([6]:List ℕ), Nat.ModEq 7 n r ∧ r < 7 := by
  have hFz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 hF
  have hRz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 hR
  unfold cyclotomic at hFz
  unfold rem at hRz
  push_cast at hFz hRz
  have hTable : ∀ x : ZMod 7, x^6-x^5+x^4-x^3+x^2-x+1=0 →
    (-7063061257)*x^0 + (-11040361416)*x^1 + (-14349735176)*x^2 + (-12780012112)*x^3 + (-11215092672)*x^4 + (-4707015992)*x^5=0 →
    ([6]:List ℕ).any (fun r => decide (x=(r:ZMod 7)))=true := by decide
  have hh := hTable (n:ZMod 7) hFz hRz
  obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hh
  exact ⟨r,hr,(ZMod.natCast_eq_natCast_iff n r 7).1 (of_decide_eq_true hEq),
    (show ∀ y∈([6]:List ℕ), y < 7 by decide) r hr⟩

private theorem roots49 {n : ℕ} (hF : (49:ℤ)∣cyclotomic n) :
    ∃ r∈([]:List ℕ), Nat.ModEq 49 n r ∧ r < 49 := by
  have hZero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).2 hF
  unfold cyclotomic at hZero
  push_cast at hZero
  exact ((show ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1≠0 by decide) (n:ZMod 49) hZero).elim

private def rows_7 : List Row := (1,0)::([6]:List ℕ).map (fun r => (7,r))

private theorem cover_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 49 rows_7 :=
  prime_square_certified (rs:=[6]) (ss:=[]) prime_7 roots_7 (fun hF _ => roots49 hF)

private theorem cover_29 (n : ℕ) : Certified n (cyclotomic n) (rem n) 29 (primeRows 29 [4]) :=
  prime_covered_by_coeffs [4] [12,3,25,10] [28,1,15,24,23] [-6819507420,-10903213135,-17888926385,-24389964336,-33429921291,-32173575136,-27920607096,-21851991124,-12790190181,-3733150614]
    prime_29 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_43 (n : ℕ) : Certified n (cyclotomic n) (rem n) 43 (primeRows 43 [22,39]) :=
  prime_covered_by_coeffs [22,39] [18,10,28] [42,23,7,25] [-6898804038,-14561525310,-21071130668,-26061941375,-26544915172,-21019657380,-11773658588,-7286661134,-2736637204]
    prime_43 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_71 (n : ℕ) : Certified n (cyclotomic n) (rem n) 71 (primeRows 71 [26]) :=
  prime_covered_by_coeffs [26] [39,39,42,35] [65,47,10,50,40] [-6466182840,-14782920720,-21440287120,-27728098839,-32502527687,-29858686361,-21779868887,-15760919408,-9633162063,-2651839995]
    prime_71 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_547 (n : ℕ) : Certified n (cyclotomic n) (rem n) 547 (primeRows 547 [466]) :=
  prime_covered_by_coeffs [466] [494,455,354,370] [308,544,212,338,223] [-3977007068,-13240834808,-21797155449,-30110367443,-34287794896,-32124945141,-22774865419,-13964408435,-7480689344,-1918948018]
    prime_547 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_372149 (n : ℕ) : Certified n (cyclotomic n) (rem n) 372149 (primeRows 372149 [273492]) :=
  prime_covered_by_coeffs [273492] [119172,27623,79766,321070] [19573,268668,183509,110562,365099] [-371478353,-5679745306,-12207998666,-18574199283,-27101402654,-29740438689,-26803115623,-18190865797,-12401044264,-4617846162]
    prime_372149 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_669971 (n : ℕ) : Certified n (cyclotomic n) (rem n) 669971 (primeRows 669971 [522772]) :=
  prime_covered_by_coeffs [522772] [447407,129805,305424,660885] [131581,131888,117199,572033,374728] [-1387171478,-3558713465,-6227176111,-13296677146,-20605631945,-23794984063,-21826366817,-17547161074,-10291755503,-2632726921]
    prime_669971 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_1635817 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1635817 (primeRows 1635817 [867094]) :=
  prime_covered_by_coeffs [867094] [1497728,1128968,216642,171509] [908509,1120798,76336,1155396,13000] [-3922721623,-10970990423,-15863659806,-22433634241,-23508763659,-21117854965,-12889125651,-8242565117,-3413745947,-37407123]
    prime_1635817 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_14403047 (n : ℕ) : Certified n (cyclotomic n) (rem n) 14403047 (primeRows 14403047 [371914]) :=
  prime_covered_by_coeffs [371914] [11875903,12091553,873290,5265176] [2432722,4860876,8358504,12842240,2261146] [-1192974271,-4248461805,-10248621008,-19706172784,-25487742934,-26524556272,-21744874336,-14737714663,-5957599874,-738958248]
    prime_14403047 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_28893607 (n : ℕ) : Certified n (cyclotomic n) (rem n) 28893607 (primeRows 28893607 [2032070]) :=
  prime_covered_by_coeffs [2032070] [8724060,8669427,9373300,24047045] [24085519,20555724,6752889,16688296,19236210] [-5887720979,-14228032258,-21467015524,-27521908648,-32873612734,-30527673984,-22904774120,-16086109964,-10185227271,-3133743325]
    prime_28893607 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private theorem cover_58476839 (n : ℕ) : Certified n (cyclotomic n) (rem n) 58476839 (primeRows 58476839 [17781100]) :=
  prime_covered_by_coeffs [17781100] [4904879,38435762,17425542,21852417] [28762144,14010988,52302579,38517291,3662858] [-3474004211,-7122562342,-16020562264,-24251035131,-29127338232,-26576303062,-20475468978,-12397650861,-3802886757,-294836921]
    prime_58476839 (by decide) (by decide +kernel) (rem_eq_coeffs n)

private def merge_0 : List Row := combineWeighted 784 638 rows_7 (primeRows 29 [4])

private theorem cover_merge_0 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1421 merge_0 :=
  combine_certified_weighted (show Nat.Coprime 49 29 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_7 n) (cover_29 n)

private def merge_1 : List Row := combineWeighted 1634 1420 (primeRows 43 [22,39]) (primeRows 71 [26])

private theorem cover_merge_1 (n : ℕ) : Certified n (cyclotomic n) (rem n) 3053 merge_1 :=
  combine_certified_weighted (show Nat.Coprime 43 71 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_43 n) (cover_71 n)

private def merge_2 : List Row := combineWeighted 1538712 131280 merge_1 (primeRows 547 [466])

private theorem cover_merge_2 (n : ℕ) : Certified n (cyclotomic n) (rem n) 1669991 merge_2 :=
  combine_certified_weighted (show Nat.Coprime 3053 547 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_1 n) (cover_547 n)

private def merge_3 : List Row := combineWeighted 160501165019 460984315641 merge_2 (primeRows 372149 [273492])

private theorem cover_merge_3 (n : ℕ) : Certified n (cyclotomic n) (rem n) 621485480659 merge_3 :=
  combine_certified_weighted (show Nat.Coprime 1669991 372149 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_2 n) (cover_372149 n)

private def merge_4 : List Row := combineWeighted 33929999816578105 382447249146012785 merge_3 (primeRows 669971 [522772])

private theorem cover_merge_4 (n : ℕ) : Certified n (cyclotomic n) (rem n) 416377248962590889 merge_4 :=
  combine_certified_weighted (show Nat.Coprime 621485480659 669971 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_3 n) (cover_669971 n)

private def merge_5 : List Row := combineWeighted 409667329595558736823765 271449652670679803447549 merge_4 (primeRows 1635817 [867094])

private theorem cover_merge_5 (n : ℕ) : Certified n (cyclotomic n) (rem n) 681116982266238540271313 merge_5 :=
  combine_certified_weighted (show Nat.Coprime 416377248962590889 1635817 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_4 n) (cover_1635817 n)

private def merge_6 : List Row := combineWeighted 6836022419111315914570549668744 2974137488967484294168564221968 merge_5 (primeRows 14403047 [371914])

private theorem cover_merge_6 (n : ℕ) : Certified n (cyclotomic n) (rem n) 9810159908078800208739113890711 merge_6 :=
  combine_certified_weighted (show Nat.Coprime 681116982266238540271313 14403047 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_5 n) (cover_14403047 n)

private def merge_7 : List Row := combineWeighted 130504380674293933758452674784078400202 152946524316891044504373247502366184376 merge_6 (primeRows 28893607 [2032070])

private theorem cover_merge_7 (n : ℕ) : Certified n (cyclotomic n) (rem n) 283450904991184978262825922286444584577 merge_7 :=
  combine_certified_weighted (show Nat.Coprime 9810159908078800208739113890711 28893607 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_6 n) (cover_28893607 n)

private def merge_8 : List Row := combineWeighted 967161415665897308405697015303966134812258815 15608151519907923084688074127266965719918853289 merge_7 (primeRows 58476839 [17781100])

private theorem cover_merge_8 (n : ℕ) : Certified n (cyclotomic n) (rem n) 16575312935573820393093771142570931854731112103 merge_8 :=
  combine_certified_weighted (show Nat.Coprime 283450904991184978262825922286444584577 58476839 by decide)
    ⟨by decide,by decide,by decide,by decide⟩ (cover_merge_7 n) (cover_58476839 n)

private def left_127 : List Row := combineWeighted 52578 127890 [( 127, 126 )] (merge_0)

private def chunk_127_0 : List Row := [(127,126),(3683,1396)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_127_0 :
    (combineWeighted 2921548082711306008666315007818409877783051088162678 69748916832894636214138588967938481244708519729424 chunk_127_0 (merge_8)).all (safe 8)=true := by
  decide +kernel

private def chunk_127_2 : List Row := [(889,888),(25781,12445)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_127_2 :
    (combineWeighted 2921548082711306008666315007818409877783051088162678 69748916832894636214138588967938481244708519729424 chunk_127_2 (merge_8)).all (safe 8)=true := by
  decide +kernel

private theorem left_value_127 : left_127=chunk_127_0 ++ chunk_127_2 := by decide +kernel

private theorem table_127 :
    (combineWeighted 2921548082711306008666315007818409877783051088162678 69748916832894636214138588967938481244708519729424 left_127 (merge_8)).all (safe 8)=true := by
  rw [left_value_127]
  simp only [weighted_append,List.all_append,table_127_0,table_127_2,Bool.true_and]

private theorem no_u_127 {n T : ℕ} (hUN : 127∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣23553519681450398778586248793593294165572910298363) 
    (hn : 1<n) (hBelow : n<127*T) (hCut : 8*n^2<127*T) (hFifth : n^5<(127*T)^2) : False := by
  have hSmall : T∣23553519681450398778586248793593294165572910298363 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 127 1421 by decide)
    (show Nat.Coprime 127 16575312935573820393093771142570931854731112103 by decide) (show Nat.Coprime 1421 16575312935573820393093771142570931854731112103 by decide)
    (show CRTWeights 127 1421 52578 127890 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 180467 16575312935573820393093771142570931854731112103 2921548082711306008666315007818409877783051088162678 69748916832894636214138588967938481244708519729424 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_8 n) (show 0<127 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_127 hn hBelow hCut hFifth

private def left_337 : List Row := combineWeighted 85261 393617 [( 337, 336 )] (merge_0)

private def chunk_337_0 : List Row := [(337,336),(9773,6065)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_337_0 :
    (combineWeighted 3957902948695123554924109954736514821068259141290650 3979633183953660833459455888704425312729811629257682 chunk_337_0 (merge_8)).all (safe 8)=true := by
  decide +kernel

private def chunk_337_2 : List Row := [(2359,2358),(68411,35384)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_337_2 :
    (combineWeighted 3957902948695123554924109954736514821068259141290650 3979633183953660833459455888704425312729811629257682 chunk_337_2 (merge_8)).all (safe 8)=true := by
  decide +kernel

private theorem left_value_337 : left_337=chunk_337_0 ++ chunk_337_2 := by decide +kernel

private theorem table_337 :
    (combineWeighted 3957902948695123554924109954736514821068259141290650 3979633183953660833459455888704425312729811629257682 left_337 (merge_8)).all (safe 8)=true := by
  rw [left_value_337]
  simp only [weighted_append,List.all_append,table_337_0,table_337_2,Bool.true_and]

private theorem no_u_337 {n T : ℕ} (hUN : 337∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣23553519681450398778586248793593294165572910298363) 
    (hn : 1<n) (hBelow : n<337*T) (hCut : 8*n^2<337*T) (hFifth : n^5<(337*T)^2) : False := by
  have hSmall : T∣23553519681450398778586248793593294165572910298363 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 337 1421 by decide)
    (show Nat.Coprime 337 16575312935573820393093771142570931854731112103 by decide) (show Nat.Coprime 1421 16575312935573820393093771142570931854731112103 by decide)
    (show CRTWeights 337 1421 85261 393617 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 478877 16575312935573820393093771142570931854731112103 3957902948695123554924109954736514821068259141290650 3979633183953660833459455888704425312729811629257682 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_8 n) (show 0<337 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_337 hn hBelow hCut hFifth

private def left_42799 : List Row := combineWeighted 43184191 17633189 [( 42799, 42798 )] (merge_0)

private def chunk_42799_0 : List Row := [(42799,42798),(1241171,1198371)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_42799_0 :
    (combineWeighted 11895439081343907943307675798177454954866329911838981 996171649765051709381405186318821942037488657947799057 chunk_42799_0 (merge_8)).all (safe 8)=true := by
  decide +kernel

private def chunk_42799_2 : List Row := [(299593,299592),(8688197,1198371)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table_42799_2 :
    (combineWeighted 11895439081343907943307675798177454954866329911838981 996171649765051709381405186318821942037488657947799057 chunk_42799_2 (merge_8)).all (safe 8)=true := by
  decide +kernel

private theorem left_value_42799 : left_42799=chunk_42799_0 ++ chunk_42799_2 := by decide +kernel

private theorem table_42799 :
    (combineWeighted 11895439081343907943307675798177454954866329911838981 996171649765051709381405186318821942037488657947799057 left_42799 (merge_8)).all (safe 8)=true := by
  rw [left_value_42799]
  simp only [weighted_append,List.all_append,table_42799_0,table_42799_2,Bool.true_and]

private theorem no_u_42799 {n T : ℕ} (hUN : 42799∣n+1)
    (hF : (T:ℤ)∣cyclotomic n) (hR : (T:ℤ)∣rem n)
    (hConst : T∣23553519681450398778586248793593294165572910298363) 
    (hn : 1<n) (hBelow : n<42799*T) (hCut : 8*n^2<42799*T) (hFifth : n^5<(42799*T)^2) : False := by
  have hSmall : T∣23553519681450398778586248793593294165572910298363 := hConst
  have hCov := shifted_product_cover (show Nat.Coprime 42799 1421 by decide)
    (show Nat.Coprime 42799 16575312935573820393093771142570931854731112103 by decide) (show Nat.Coprime 1421 16575312935573820393093771142570931854731112103 by decide)
    (show CRTWeights 42799 1421 43184191 17633189 from ⟨by decide,by decide,by decide,by decide⟩)
    (show CRTWeights 60817379 16575312935573820393093771142570931854731112103 11895439081343907943307675798177454954866329911838981 996171649765051709381405186318821942037488657947799057 from ⟨by decide,by decide,by decide,by decide⟩)
    (cover_merge_0 n) (cover_merge_8 n) (show 0<42799 by decide) hUN hSmall hF hR
  exact no_geometry_from_table hCov table_42799 hn hBelow hCut hFifth

private theorem excluded {n T u : ℕ} (hu : 1<u) (hu7 : u.Coprime 7)
    (hUN : u∣n+1) (hU : u∣299593)
    (hF : (T:ℤ)∣cyclotomic n) (hE : (T:ℤ)∣(8*phase (n:ℤ)+7)^7+8^7)
    (hn : 1<n) (hBelow : n<u*T) (hCut : 8*n^2<u*T) (hFifth : n^5<(u*T)^2) : False := by
  have hR : (T:ℤ)∣rem n := by
    have h := dvd_sub hE (hF.mul_right ((7065981952)*(n:ℤ)^0 + (18112931712)*(n:ℤ)^1 + (25425861888)*(n:ℤ)^2 + (27260304064)*(n:ℤ)^3 + (24387677888)*(n:ℤ)^4 + (16914709504)*(n:ℤ)^5 + (6882788864)*(n:ℤ)^6 + (-2861042688)*(n:ℤ)^7 + (-10954384896)*(n:ℤ)^8 + (-14662649344)*(n:ℤ)^9 + (-13003784192)*(n:ℤ)^10 + (-8125300736)*(n:ℤ)^11 + (-1534525440)*(n:ℤ)^12 + (4071968768)*(n:ℤ)^13 + (6179966976)*(n:ℤ)^14 + (5539692544)*(n:ℤ)^15 + (2773843968)*(n:ℤ)^16 + (-910622720)*(n:ℤ)^17 + (-2615574528)*(n:ℤ)^18 + (-2048557056)*(n:ℤ)^19 + (-704643072)*(n:ℤ)^20 + (666370048)*(n:ℤ)^21 + (1007681536)*(n:ℤ)^22 + (203685888)*(n:ℤ)^23 + (-324796416)*(n:ℤ)^24 + (-146800640)*(n:ℤ)^25 + (44040192)*(n:ℤ)^26 + (29360128)*(n:ℤ)^27 + (-2097152)*(n:ℤ)^28 + (-2097152)*(n:ℤ)^29))
    rw [division,add_sub_cancel_left] at h
    exact h
  have hCap : T∣23553519681450398778586248793593294165572910298363 := by exact_mod_cast bezout hF hR
  have hUC : u∣42799 := hu7.dvd_mul_left.mp hU
  rcases two_prime_options prime_127 prime_337 (by decide) hUC hu with hChoice|hChoice|hChoice
  · subst u
    exact no_u_127 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_337 hUN hF hR hCap hn hBelow hCut hFifth
  · subst u
    exact no_u_42799 hUN hF hR hCap hn hBelow hCut hFifth

end A066023.NegativePhaseKernel.Phase7q8

namespace A066023.NegativePhaseKernel

open A066023.FractionalFixedPhase
open A066023.NegativePhaseFrontier

/-- Exclusion of the checked finite primitive phase prefix. -/
private theorem checked_phase_prefix {p q n a b u T : ℕ} {k g t : ℤ}
    (hp : 0<p) (hpq : p<q) (hCap : q≤8) (hQP : q.Coprime p)
    (hn : 1<n) (ha : 0<a) (hb : 0<b) (hSquare : n<a^2)
    (hu : 1<u) (hu7 : u.Coprime 7) (hUN : u∣n+1) (hS : a*n^2+b=u*T)
    (hAB : a.Coprime b) (hF : (T:ℤ)∣cyclotomic n)
    (hRoot : (a:ℤ)*(n:ℤ)^2+b∣k^7+1)
    (hLinear : (a:ℤ)*(k-n)=(b:ℤ)*((n:ℤ)^3-2*n-1)-g*t)
    (hRat : (a:ℤ)*(p:ℤ)= -(q:ℤ)*g*t)
    (hShift : (u:ℤ)∣shiftedSextic (q:ℤ) ((q:ℤ)-p)) : False := by
  have hQa : q∣a := by
    have hz : (q:ℤ)∣(a:ℤ)*(p:ℤ) := ⟨-g*t,by linear_combination hRat⟩
    exact hQP.dvd_of_dvd_mul_right (by exact_mod_cast hz)
  have hUNZ : (u:ℤ)∣(n:ℤ)+1 := by exact_mod_cast hUN
  have hSZ : (a:ℤ)*(n:ℤ)^2+b=(u:ℤ)*T := by exact_mod_cast hS
  have hUS : (u:ℤ)∣(a:ℤ)*(n:ℤ)^2+b := ⟨T,hSZ⟩
  have hTS : (T:ℤ)∣(a:ℤ)*(n:ℤ)^2+b := ⟨u,by simpa only [mul_comm] using hSZ⟩
  have hPower := (fixed_phase_powers hAB.isCoprime hUNZ hUS hRoot hLinear
    (show (a:ℤ)*(-(p:ℤ))=(q:ℤ)*g*t by linear_combination -hRat)).1
  have hE : (T:ℤ)∣((q:ℤ)*phase (n:ℤ)+p)^7+(q:ℤ)^7 :=
    hTS.trans (by simpa only [sub_neg_eq_add] using hPower)
  obtain ⟨hBelow,hCut,hFifth⟩ := geometry_cut hn ha hb hSquare (show 0<q by omega) hQa
  rw [hS] at hBelow hCut hFifth
  interval_cases q <;> interval_cases p <;> norm_num [Nat.coprime_iff_gcd_eq_one] at hQP
  · exact Half.no_negative_half hn ha hb hSquare hu hUN hS hAB hF hRoot hLinear
      (by norm_num at hRat; linear_combination hRat)
  · exact Phase1q3.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase2q3.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase1q4.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase3q4.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase1q5.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase2q5.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase3q5.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase4q5.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase1q6.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase5q6.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase1q7.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase2q7.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase3q7.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase4q7.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase5q7.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase6q7.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase1q8.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase3q8.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase5q8.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth
  · exact Phase7q8.excluded hu hu7 hUN
      (by norm_num [shiftedSextic] at hShift; exact_mod_cast hShift)
      hF (by norm_num at hE ⊢; exact hE) hn hBelow hCut hFifth

/-- In the exact negative child, a primitive phase denominator is beyond
the kernel-checked finite interval. -/
private theorem canonical_prefix_excluded {n A L D k : ℕ} {t T p q : ℤ}
    (hn : 1<n) (hL : 0<L) (hGap : L+2≤A) (hSquare : n<A^2) (hAB : A.Coprime L)
    (hProduct : n^7+1=D*(A*n^2+L)) (hRoot : n^7+1∣k^7+1) :
    let g : ℤ := (n+1).gcd (k+1)
    let u : ℤ := (((n+1)/((n+1).gcd (k+1)):ℕ):ℤ)
    1<u → 0<p → p<q → IsCoprime q p → (A:ℤ)*p= -q*g*t →
    (A:ℤ)*(n:ℤ)^2+L=u*T → T∣cyclotomic n →
    (A:ℤ)*((k:ℤ)-n)=(L:ℤ)*((n:ℤ)^3-2*n-1)-g*t →
    u∣shiftedSextic q (q-p) → (8:ℤ)<q := by
  intro g u hu hp hpq hPQ hRat hS hF hLinear hDiv
  by_contra! hq
  let G := Nat.gcd (n+1) (k+1)
  let U := (n+1)/G
  let P := p.toNat
  let Q := q.toNat
  let V := T.toNat
  have hPz : (P:ℤ)=p := Int.toNat_of_nonneg hp.le
  have hQz : (Q:ℤ)=q := Int.toNat_of_nonneg (hp.trans hpq).le
  have hTpos : 0<T := by
    have hSz : 0<(A:ℤ)*(n:ℤ)^2+L :=
      add_pos_of_nonneg_of_pos (by positivity) (by exact_mod_cast hL)
    have h := hS ▸ hSz
    exact pos_of_mul_pos_right h (by omega)
  have hVz : (V:ℤ)=T := Int.toNat_of_nonneg hTpos.le
  have hP : 0<P := by exact_mod_cast (show (0:ℤ)<P by rw [hPz]; exact hp)
  have hPQlt : P<Q := by exact_mod_cast (show (P:ℤ)<Q by rw [hPz,hQz]; exact hpq)
  have hQmax : Q≤8 := by exact_mod_cast (show (Q:ℤ)≤8 by rw [hQz]; exact hq)
  have hQPnat := (show IsCoprime (Q:ℤ) (P:ℤ) by rwa [hQz,hPz]).natCoprime
  have hQPnat' : Q.Coprime P := by simpa only [Int.natAbs_natCast] using hQPnat
  have hU : 1<U := by
    change (1:ℤ)<(U:ℤ) at hu
    exact_mod_cast hu
  have hUN : U∣n+1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (n+1) (k+1))
  obtain ⟨_,_,_,h14⟩ := A066023.CyclotomicHalfMass.canonical_shift_factors hRoot
  have hU7 : U.Coprime 7 :=
    (show U.Coprime 14 from h14).coprime_dvd_right (by decide : 7∣14)
  have hSN : A*n^2+L=U*V := by
    exact_mod_cast (show (A:ℤ)*(n:ℤ)^2+L=(U:ℤ)*(V:ℤ) by rw [hVz]; exact hS)
  have hFN : (V:ℤ)∣cyclotomic n := by rwa [hVz]
  have hBase : (A:ℤ)*(n:ℤ)^2+L∣(n:ℤ)^7+1 := by
    exact_mod_cast (show A*n^2+L∣n^7+1 from ⟨D,by simpa only [mul_comm D] using hProduct⟩)
  have hRootZ : (A:ℤ)*(n:ℤ)^2+L∣(k:ℤ)^7+1 := hBase.trans (by exact_mod_cast hRoot)
  have hRatN : (A:ℤ)*(P:ℤ)= -(Q:ℤ)*g*t := by rwa [hPz,hQz]
  have hDivN : (U:ℤ)∣shiftedSextic (Q:ℤ) ((Q:ℤ)-P) := by rw [hPz,hQz]; exact hDiv
  exact checked_phase_prefix hP hPQlt hQmax hQPnat' hn (by omega) hL hSquare hU hU7 hUN hSN
    hAB hFN hRootZ hLinear hRatN hDivN

end A066023.NegativePhaseKernel

namespace OMA.R_oeis_a066023_R4_H1_R1_H3_R1_H1_R1

open A066023.NegativePhaseFrontier A066023.NegativePhaseKernel
open A066023.FractionalFixedPhase

private def Prepared (range : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ (n A L D k : ℕ) (B H t T p q : ℤ),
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
    t<0 → -(A:ℤ)<g*t → g*t<0 →
    0<p → p<q → 8<q → IsCoprime q p → (A:ℤ)*p= -q*g*t →
    (-t)*q<p*u → q*(((A:ℤ)-L)^2+(A:ℤ)-L)≤(q-p)*A →
    u∣shiftedSextic q (q-p) → IsCoprime u q → IsCoprime u p → IsCoprime u (q-p) →
    u≤q^6+6*q^5*(q-p) → u<7*q^6 →
    range g u t A L p q → ¬(n^7+1∣k^7+1)

/-- Unit primitive numerator, in which the leading carry is an exact multiple of the common shift. -/
def H1 : Prop := Prepared fun g _ t a _ p q => p=1 ∧ a=g*q*(-t)

/-- Unit complementary numerator, with the corresponding stronger endpoint and shifted bounds. -/
def H2 : Prop := Prepared fun _ u _ a b p q =>
  q-p=1 ∧ q*((a-b)^2+(a-b))≤a ∧ u∣q^6+q^5+q^4+q^3+q^2+q+1

/-- Both primitive numerators are at least two. -/
def H3 : Prop := Prepared fun _ _ _ _ _ p q => 2≤p ∧ 2≤q-p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R4_H1_R1_H3_R1.H1 := by
  intro first last middle n A L D k B H t T hn hL hGap hAB hAn hSquare hHeight hCoupled hFraction
    hProduct hSaux hD2 hAD hLD hnk hk3 g u hu hH hHB hB hUB hChart hBForm hUT hS hTF hLinear
    ht hNegLow hNegHigh hRoot
  obtain ⟨p,q,hP,hPQ,hCo,hRat,hLow,hEnd,hDiv,hUQ,hUP,hUH,hMax,hMaxStrict⟩ :=
    canonical_negative_phase hn hL hGap hAB hAn hHeight hProduct hAD hLD hRoot
      hu ht hS hLinear
  have hPrefix := canonical_prefix_excluded hn hL hGap hSquare hAB hProduct hRoot
    hu hP hPQ hCo hRat hS hTF hLinear hDiv
  by_cases hOne : p=1
  · have hExtra : (A:ℤ)=((n+1).gcd (k+1):ℤ)*q*(-t) := by
      rw [hOne] at hRat
      linear_combination hRat
    exact first n A L D k B H t T p q hn hL hGap hAB hAn hSquare hHeight hCoupled hFraction
      hProduct hSaux hD2 hAD hLD hnk hk3 hu hH hHB hB hUB hChart hBForm hUT hS hTF hLinear
      ht hNegLow hNegHigh hP hPQ hPrefix hCo hRat hLow hEnd hDiv hUQ hUP hUH hMax hMaxStrict
      ⟨hOne,hExtra⟩ hRoot
  · by_cases hUnit : q-p=1
    · have hEndpoint : q*(((A:ℤ)-L)^2+((A:ℤ)-L))≤(A:ℤ) := by
        rw [hUnit,one_mul] at hEnd
        nlinarith only [hEnd]
      have hSextic :
          (((n+1)/((n+1).gcd (k+1)):ℕ):ℤ)∣q^6+q^5+q^4+q^3+q^2+q+1 := by
        simpa only [hUnit,shiftedSextic,one_pow,mul_one] using hDiv
      exact last n A L D k B H t T p q hn hL hGap hAB hAn hSquare hHeight hCoupled hFraction
        hProduct hSaux hD2 hAD hLD hnk hk3 hu hH hHB hB hUB hChart hBForm hUT hS hTF hLinear
        ht hNegLow hNegHigh hP hPQ hPrefix hCo hRat hLow hEnd hDiv hUQ hUP hUH hMax hMaxStrict
        ⟨hUnit,hEndpoint,hSextic⟩ hRoot
    · exact middle n A L D k B H t T p q hn hL hGap hAB hAn hSquare hHeight hCoupled hFraction
        hProduct hSaux hD2 hAD hLD hnk hk3 hu hH hHB hB hUB hChart hBForm hUT hS hTF hLinear
        ht hNegLow hNegHigh hP hPQ hPrefix hCo hRat hLow hEnd hDiv hUQ hUP hUH hMax hMaxStrict
        ⟨by omega,by omega⟩ hRoot

end OMA.R_oeis_a066023_R4_H1_R1_H3_R1_H1_R1
