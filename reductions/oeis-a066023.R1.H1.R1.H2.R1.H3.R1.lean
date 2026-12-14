import OMAReductions.R_oeis_a066023_R1_H1_R1_H2_R1

namespace A066023.AdjacentCarries

private def phi (n : ℤ) : ℤ := n^6 - n^5 + n^4 - n^3 + n^2 - n + 1

private theorem no_square_seven (n : ℤ) : ¬ (49 : ℤ) ∣ phi n := by
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr h
  unfold phi at hz
  push_cast at hz
  exact (show ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1 ≠ 0 by decide) n hz

private theorem complementary_carry {n A L : ℤ} (hF : A*n^2+L ∣ phi n) :
    ∃ c : ℤ, c*(A*n^2+L) = n*L^3-A^3 := by
  have hN : A*n^2+L ∣ n^7+1 := hF.trans ⟨n+1, by unfold phi; ring⟩
  obtain ⟨D,hD⟩ := hN
  refine ⟨n*(L^2-L*(A*n^2)+(A*n^2)^2)-A^3*D,?_⟩
  linear_combination A^3*hD

private theorem common_shift_divides_seven {n S : ℤ} (hS : S ∣ phi n) :
    S.gcd (n+1) ∣ 7 := by
  apply Int.natCast_dvd_natCast.mp
  have hleft := (Int.gcd_dvd_left S (n+1)).trans hS
  have hright := Int.gcd_dvd_right S (n+1)
  have h7 : (7:ℤ) = phi n - (n+1)*(n^5-2*n^4+3*n^3-4*n^2+5*n-6) := by
    unfold phi
    ring
  change (↑(S.gcd (n+1)) : ℤ) ∣ (7:ℤ)
  rw [h7]
  exact Int.dvd_sub hleft (hright.mul_right _)

private theorem integral_second_carry {n A L c : ℤ} (hS0 : A*n^2+L ≠ 0)
    (hS : A*n^2+L ∣ phi n) (hc : c*(A*n^2+L) = n*L^3-A^3) :
    n+1 ∣ c+(A^2-A*L+L^2) := by
  let S := A*n^2+L
  let Q := A^2-A*L+L^2
  let X := A*Q*(n-1)+L^3
  have hrel : (c+Q)*S = (n+1)*X := by
    dsimp [Q,S,X]
    linear_combination hc
  have hd := common_shift_divides_seven hS
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with hone | hseven
  · apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := S)
    · exact ⟨X, by rw [mul_comm, hrel]⟩
    · rwa [Int.gcd_comm]
  · have hn7 : (7:ℤ) ∣ n+1 := by
      have hh := Int.gcd_dvd_right S (n+1)
      rwa [hseven] at hh
    have hS7 : (7:ℤ) ∣ S := by
      have hh := Int.gcd_dvd_left S (n+1)
      rwa [hseven] at hh
    have hX7 : (7:ℤ) ∣ X := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd X 7).mp
      have hNZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hn7
      have hSZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hS7
      dsimp [S] at hSZ
      push_cast at hNZ hSZ
      have hNZ' : (n : ZMod 7) = -1 := eq_neg_of_add_eq_zero_left hNZ
      rw [hNZ'] at hSZ
      norm_num at hSZ
      have hLZ : (L : ZMod 7) = -(A : ZMod 7) := eq_neg_of_add_eq_zero_right hSZ
      dsimp [X,Q]
      push_cast
      rw [hNZ', hLZ]
      have hz7 : (7 : ZMod 7) = 0 := by decide
      linear_combination -(A : ZMod 7)^3 * hz7
    obtain ⟨T,N,hTN,hTS,hNN⟩ := Int.exists_gcd_one
      (show 0 < S.gcd (n+1) by rw [hseven]; decide)
    rw [hseven] at hTS hNN
    push_cast at hTS hNN
    obtain ⟨Y,hY⟩ := hX7
    have hpartial : (c+Q)*T = N*X := by
      apply mul_right_cancel₀ (by decide : (7:ℤ) ≠ 0)
      linear_combination hrel - (c+Q)*hTS + X*hNN
    have hTgcd : T.gcd 7 = 1 := by
      have hh : T.gcd 7 ∣ 7 := by exact_mod_cast Int.gcd_dvd_right T 7
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hh with h | h
      · exact h
      · exfalso
        have ht : (7:ℤ) ∣ T := by
          have hz := Int.gcd_dvd_left T 7
          rwa [h] at hz
        obtain ⟨W,hW⟩ := ht
        apply no_square_seven n
        exact (show (49:ℤ) ∣ S from ⟨W, by linear_combination hTS + 7*hW⟩).trans hS
    have hTX : T ∣ X := Int.dvd_of_dvd_mul_right_of_gcd_one
      ⟨c+Q, by linear_combination -hpartial⟩ hTN
    have hTY : T ∣ Y := Int.dvd_of_dvd_mul_right_of_gcd_one (hY ▸ hTX) hTgcd
    obtain ⟨Z,hZ⟩ := hTY
    have hSX : S ∣ X := ⟨Z, by linear_combination hY + 7*hZ - Z*hTS⟩
    obtain ⟨e,he⟩ := hSX
    refine ⟨e,?_⟩
    apply mul_right_cancel₀ hS0
    linear_combination hrel + (n+1)*he

end A066023.AdjacentCarries

namespace A066023.AdjacentCarries

private theorem indices_of_dominant_carry {n A L c : ℤ}
    (hL : 0 < L) (hLA : L < A) (hAn : A < n) (hcop : IsCoprime A L)
    (hF : A*n^2+L ∣ phi n) (hc0 : 0 < c)
    (hc : c*(A*n^2+L) = n*L^3-A^3) :
    let d := A-L
    ∃ j k : ℤ, 1 ≤ j ∧ j ≤ 2*d ∧ d^2 ≤ k ∧ j*k < (2*d+1)*d^2 ∧
      j*(n+1) < (2*d+1)*A ∧
      j*(n+1) = (A^2-A*L+L^2)-n*c ∧
      d^2*n=k*A+c ∧ c*n<A^2 ∧ c<A := by
  let d := A-L
  let R := A*n^2+L
  let Q := A^2-A*L+L^2
  have hd0 : 0 < d := by omega
  have hA0 : 0 < A := by omega
  have hn0 : 0 < n := by omega
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hQ0 : 0 < Q := by
    dsimp [Q]
    nlinarith only [mul_pos hA0 (sub_pos.mpr hLA), sq_nonneg L]
  have hQle : Q ≤ A^2 := by
    dsimp [Q]
    nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hLA.le)]
  have hcB : c*n < A^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ A*n by positivity)
    have hL3 : L^3 < A^3 := pow_lt_pow_left₀ hLA hL.le (by decide)
    nlinarith only [hc,mul_pos hc0 hL,mul_lt_mul_of_pos_left hL3 hn0,
      pow_pos hA0 3]
  have hcA : c<A := by
    apply lt_of_mul_lt_mul_right _ hA0.le
    have hcAN := mul_lt_mul_of_pos_left hAn hc0
    nlinarith only [hcAN,hcB]
  obtain ⟨e,he⟩ := integral_second_carry hR0.ne' hF hc
  let j := e-c
  have hjEq : j*(n+1)=Q-n*c := by
    dsimp [j,Q] at *
    linear_combination -he
  have hIdentity :
      j*(n+1)*R = d*(A^2+L^2)*n^2+A^3*n+L*Q := by
    dsimp [Q,R,d] at *
    linear_combination (A*n^2+L)*hjEq - n*hc
  have hj0 : 0<j := by
    apply (mul_pos_iff_of_pos_right (show 0<(n+1)*R by positivity)).mp
    rw [← mul_assoc, hIdentity]
    positivity
  have hLead : d*(A^2+L^2)*n^2 < 2*d*A^2*n^2 := by
    have hSquares := pow_lt_pow_left₀ hLA hL.le (by decide : 2 ≠ 0)
    nlinarith only [mul_lt_mul_of_pos_left hSquares (show 0<d*n^2 by positivity)]
  have hTail : A^3*n+L*Q < A^2*n^2 := by
    have hLAQ : L*Q < A*A^2 :=
      (mul_lt_mul_of_pos_right hLA hQ0).trans_le (mul_le_mul_of_nonneg_left hQle hA0.le)
    have hAshift : A*(n+1) < n^2 := by
      have hmul := mul_le_mul_of_nonneg_right (show A ≤ n-1 by omega)
        (show 0 ≤ n+1 by omega)
      nlinarith only [hmul]
    nlinarith only [hLAQ, mul_lt_mul_of_pos_left hAshift (show 0<A^2 by positivity)]
  have hjSize : j*(n+1)<(2*d+1)*A := by
    apply lt_of_mul_lt_mul_right _ hR0.le
    rw [hIdentity]
    dsimp only [R]
    nlinarith only [hLead,hTail,mul_nonneg (show 0 ≤ (2*d+1)*A by positivity) hL.le]
  have hjD : j≤2*d := by
    by_contra! hnJ
    have hmul := mul_le_mul_of_nonneg_right (show 2*d+1 ≤ j by omega)
      (show 0 ≤ n+1 by omega)
    have hlt := mul_lt_mul_of_pos_left (show A<n+1 by omega)
      (show 0<2*d+1 by positivity)
    nlinarith only [hmul,hlt,hjSize]
  have hAprod : A ∣ L*(c-n*d^2) := by
    refine ⟨-c*n^2-A^2+L*n*(2*L-A),?_⟩
    dsimp [d]
    linear_combination hc
  have hAdvd : A ∣ c-n*d^2 :=
    Int.dvd_of_dvd_mul_right_of_gcd_one hAprod (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  obtain ⟨z,hz⟩ := hAdvd
  let k := -z
  have hkEq : d^2*n = k*A+c := by dsimp [k]; linear_combination -hz
  have hkPos : d^2 ≤ k := by
    by_contra! hbad
    have hl := mul_le_mul_of_nonneg_right (show k+1≤d^2 by omega) hA0.le
    have hN := mul_lt_mul_of_pos_left hAn (show 0<d^2 by positivity)
    nlinarith only [hl,hN,hkEq,hcA]
  have hjk : j*k < (2*d+1)*d^2 := by
    apply lt_of_mul_lt_mul_right _ hA0.le
    have hmul := mul_lt_mul_of_pos_right hjSize (show 0<d^2 by positivity)
    have hExact := congrArg (fun x : ℤ => j*x) hkEq
    nlinarith only [hmul,hExact,mul_pos hj0 hc0,mul_pos hj0 (show 0<d^2 by positivity)]
  exact ⟨j,k,by omega,hjD,hkPos,hjk,hjSize,hjEq,hkEq,hcB,hcA⟩

end A066023.AdjacentCarries

namespace LittleMimir.A066023.DominantGap

private def quadB (j k a : ℤ) := k*a+j

private def quadP (d j k a : ℤ) := -d^2*a^2+(j*k+d^3)*a-d^4+d^2*j

private def lineU (d j k a : ℤ) := (j*k-2*d^3)*a+j*d^2+d^4-j^2

private def lineV (d j k a : ℤ) :=
  (j*(k^2+d^2)-2*d^3*k-d^4)*a^2 +
  (j*k*d^2+2*d^4*k-j*(j*k+d^3))*a-d^5*k+j*d^4-j^2*d^2

private def resultant (d j k a : ℤ) :=
  lineV d j k a ^ 2 - quadB j k a * lineU d j k a * lineV d j k a +
    quadP d j k a * lineU d j k a ^ 2

private theorem equation_pair {n a l c d j k : ℤ} (ha : 0<a)
    (hl : l=a-d) (hc : c*(a*n^2+l)=n*l^3-a^3)
    (hj : j*(n+1)=a^2-a*l+l^2-n*c) (hk : d^2*n=k*a+c) :
    c^2+quadB j k a*c+quadP d j k a=0 ∧
      lineU d j k a*c+lineV d j k a=0 := by
  subst l
  have h1 : c^2+quadB j k a*c+quadP d j k a=0 := by
    unfold quadB quadP
    linear_combination d^2*hj - (c+j)*hk
  have h2 : j*n*(n+1)=a^2+(2*d*a-2*d^2)*n+c+d*k := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination -hc + a*n*hj + d*hk
  have h3 :
      j*(k*a+c)*(k*a+c+d^2)-d^2*(k*a+c)*(2*d*a-2*d^2)-
        d^4*(a^2+c+d*k)=0 := by
    rw [← hk]
    linear_combination d^4*h2
  refine ⟨h1,?_⟩
  unfold lineU lineV quadB quadP at *
  linear_combination h3-j*h1

private theorem resultant_zero {d j k a c : ℤ}
    (hq : c^2+quadB j k a*c+quadP d j k a=0)
    (hl : lineU d j k a*c+lineV d j k a=0) :
    resultant d j k a = 0 := by
  unfold resultant
  linear_combination lineU d j k a ^ 2 * hq -
    (lineU d j k a*c-lineV d j k a+lineU d j k a*quadB j k a)*hl

end LittleMimir.A066023.DominantGap

namespace LittleMimir.A066023.DominantGap

private def shifted (p0 p1 p2 p3 p4 x : ℤ) :=
  p0+p1*x+p2*x^2+p3*x^3+p4*x^4

private def finite_certificate (d j k limit : ℕ) : Prop :=
  ∀ a : Fin limit, d < a.val → resultant d j k a.val = 0 →
    ∀ c : Fin a.val, 0<c.val →
      (c.val:ℤ)^2+quadB j k a.val*c.val+quadP d j k a.val=0 →
      lineU d j k a.val*c.val+lineV d j k a.val=0 →
      (d:ℤ)^2 ∣ (k:ℤ)*a.val+c.val →
      (d:ℤ)^2*a.val < (k:ℤ)*a.val+c.val → False

private theorem excluded_by_certificate {d j k : ℕ} {a c : ℤ}
    (limit : ℕ) (sign p0 p1 p2 p3 p4 : ℤ)
    (hp : 0<p0 ∧ 0≤p1 ∧ 0≤p2 ∧ 0≤p3 ∧ 0≤p4)
    (hshape : ∀ x : ℤ, sign*resultant d j k (x+limit)=shifted p0 p1 p2 p3 p4 x)
    (hfinite : finite_certificate d j k limit)
    (ha : (d:ℤ)<a) (hc0 : 0<c) (hca : c<a)
    (hq : c^2+quadB j k a*c+quadP d j k a=0)
    (hl : lineU d j k a*c+lineV d j k a=0)
    (hdvd : (d:ℤ)^2 ∣ (k:ℤ)*a+c) (hgt : (d:ℤ)^2*a<(k:ℤ)*a+c) :
    False := by
  have hr := resultant_zero hq hl
  by_cases hsmall : a<(limit:ℤ)
  · obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0≤a by omega)
    obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le hc0.le
    have hud : u<limit := by exact_mod_cast hsmall
    have hvu : v<u := by exact_mod_cast hca
    exact hfinite ⟨u,hud⟩ (by exact_mod_cast ha) hr ⟨v,hvu⟩ (by exact_mod_cast hc0)
      hq hl hdvd hgt
  · have hx : 0≤a-(limit:ℤ) := by omega
    have hpos := hp.1
    have hp1 := hp.2.1
    have hp2 := hp.2.2.1
    have hp3 := hp.2.2.2.1
    have hp4 := hp.2.2.2.2
    have hpoly : 0<shifted p0 p1 p2 p3 p4 (a-limit) := by unfold shifted; positivity
    have h := hshape (a-limit)
    rw [show a-(limit:ℤ)+limit=a by ring,hr,mul_zero] at h
    omega

end LittleMimir.A066023.DominantGap

namespace LittleMimir.A066023.DominantGap

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem exclude_small_carry_gap {d j k a c : ℤ}
    (hd0 : 1≤d) (hdhi : d≤3) (hjlo : 1≤j) (hjhi : j≤2*d)
    (hklo : d^2≤k) (hmass : j*k<(2*d+1)*d^2)
    (ha : d<a) (hc0 : 0<c) (hca : c<a)
    (hq : c^2+quadB j k a*c+quadP d j k a=0)
    (hl : lineU d j k a*c+lineV d j k a=0)
    (hdvd : d^2∣k*a+c) (hgt : d^2*a<k*a+c) : False := by
  interval_cases d
  · norm_num at hjhi
    interval_cases j
    · norm_num at hklo hmass
      have hkhi : k≤2 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=1) (j:=1) (k:=1) 3 (-1) 19 40 29 9 1
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=1) (j:=1) (k:=2) 4 1 6 8 2 0 0
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤1 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=1) (j:=2) (k:=1) 3 1 1 17 24 9 1
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
  · norm_num at hjhi
    interval_cases j
    · norm_num at hklo hmass
      have hkhi : k≤19 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=4) 7 1 2704 8736 7808 1920 144
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=5) 8 1 59296 91392 37696 5920 320
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=6) 9 1 153456 220480 76704 10144 464
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=7) 10 1 287200 396096 122624 14304 576
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=8) 11 1 456016 610656 172096 18112 656
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=9) 12 1 646944 846976 220608 21280 704
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=10) 13 1 836656 1076352 262496 23520 720
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=11) 14 1 989536 1256640 290944 24544 704
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=12) 15 1 1055760 1330336 297984 24064 656
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=13) 16 1 969376 1222656 274496 21792 576
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=14) 17 1 646384 839616 210208 17440 464
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=15) 19 1 153664 286944 127776 12000 320
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=16) 46 1 4590208 8309472 651104 16896 144
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=17) 20 (-1) 2893280 3229824 347456 10976 64
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=18) 21 (-1) 5430864 6105344 700704 26528 304
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=1) (k:=19) 22 (-1) 8962976 10081344 1163392 45600 576
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤9 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=2) (j:=2) (k:=4) 11 1 13120 33024 12160 1536 64
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=2) (k:=5) 8 1 17152 28416 13632 2528 160
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=2) (k:=6) 9 1 30784 48512 20992 3456 192
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=2) (k:=7) 10 1 2304 12672 12928 2720 160
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=2) (k:=8) 35 1 1576000 1904640 180864 5888 64
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=2) (k:=9) 12 (-1) 409856 500992 97088 6048 96
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤6 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=2) (j:=3) (k:=4) 24 1 40896 130720 19232 960 16
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=3) (k:=5) 16 1 4320 44544 12096 1088 32
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=2) (j:=3) (k:=6) 9 (-1) 58000 78848 22944 2144 48
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤4 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=2) (j:=4) (k:=4) 7 1 10240 12288 2048 0 0
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
  · norm_num at hjhi
    interval_cases j
    · norm_num at hklo hmass
      have hkhi : k≤62 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=9) 13 1 17755929 22956696 5703291 518643 16119
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=10) 14 1 28886706 36512532 8293266 686880 19440
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=11) 15 1 43664913 54203904 11384469 868077 22599
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=12) 16 1 62641188 76598946 14992938 1060776 25596
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=13) 17 1 86358393 104252184 19128879 1263519 28431
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=14) 18 1 115341894 137694816 23796666 1474848 31104
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=15) 19 1 150089841 177424992 28994841 1693305 33615
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=16) 20 1 191063448 223898094 34716114 1917432 35964
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=17) 21 1 238677273 277517016 40947363 2145771 38151
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=18) 22 1 293289498 338622444 47669634 2376864 40176
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=19) 23 1 355192209 407483136 54858141 2609253 42039
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=20) 24 1 424601676 484286202 62482266 2841480 43740
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=21) 25 1 501648633 569127384 70505559 3072087 45279
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=22) 26 1 586368558 662001336 78885738 3299616 46656
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=23) 27 1 678691953 762791904 87574689 3522609 47871
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=24) 28 1 778434624 871262406 96518466 3739608 48924
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=25) 29 1 885287961 987045912 105657291 3949155 49815
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=26) 30 1 998809218 1109635524 114925554 4149792 50544
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=27) 31 1 1118411793 1238374656 124251813 4340061 51111
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=28) 32 1 1243355508 1372447314 133558794 4518504 51516
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=29) 33 1 1372736889 1510868376 142763391 4683663 51759
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=30) 34 1 1505479446 1652473872 151776666 4834080 51840
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=31) 35 1 1640323953 1795911264 160503849 4968297 51759
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=32) 36 1 1775818728 1939629726 168844338 5084856 51516
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=33) 37 1 1910309913 2081870424 176691699 5182299 51111
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=34) 38 1 2041931754 2220656796 183933666 5259168 50544
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=35) 39 1 2168596881 2353784832 190452141 5314005 49815
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=36) 40 1 2287986588 2478813354 196123194 5345352 48924
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=37) 41 1 2397541113 2593054296 200817063 5351751 47871
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=38) 42 1 2494449918 2693562984 204398154 5331744 46656
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=39) 43 1 2575641969 2777128416 206725041 5283873 45279
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=40) 44 1 2637776016 2840263542 207650466 5206680 43740
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=41) 45 1 2677230873 2879195544 207021339 5098707 42039
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=42) 46 1 2690095698 2889856116 204678738 4958496 40176
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=43) 47 1 2672160273 2867871744 200457909 4784589 38151
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=44) 48 1 2618905284 2808553986 194188266 4575528 35964
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=45) 49 1 2525492601 2706889752 185693391 4329855 33615
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=46) 50 1 2386755558 2557531584 174791034 4046112 31104
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=47) 51 1 2197189233 2354787936 161293113 3722841 28431
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=48) 52 1 1950940728 2092613454 145005714 3358584 25596
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=49) 53 1 1641799449 1764599256 125729091 2951883 22599
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=50) 54 1 1263187386 1363963212 103257666 2501280 19440
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=51) 55 1 808149393 883540224 77380029 2005317 16119
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=52) 56 1 269343468 315772506 47878938 1462536 12636
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=53) 71 1 361704285 670691664 61706853 1374975 8991
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=54) 126 1 679029966 5492840040 167993514 1640736 5184
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=55) 554 1 172670863536 184398239637 1036584216 1944405 1215
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=56) 60 (-1) 2884483872 2994189786 110908926 1205928 2916
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=57) 61 (-1) 3966479847 4126472424 161990037 2004669 7209
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=58) 62 (-1) 5184964062 5400237276 218120526 2858976 11664
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=59) 63 (-1) 6550258671 6826063104 279558459 3770307 16281
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=60) 64 (-1) 8073150444 8414999118 346567734 4740120 21060
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=61) 65 (-1) 9764900487 10178574696 419418081 5769873 26001
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=1) (k:=62) 66 (-1) 11637253962 12128809104 498385062 6861024 31104
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤31 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=9) 13 1 12628467 16455393 4209894 395685 12717
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=10) 14 1 20097639 25583931 5983389 512082 14985
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=11) 15 1 29401299 36751239 7961166 628155 16929
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=12) 16 1 40502025 49876155 10096569 740988 18549
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=13) 17 1 53241867 64745325 12331278 847665 19845
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=14) 18 1 67322907 80993763 14595309 945270 20817
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=15) 19 1 82287819 98085411 16807014 1030887 21465
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=16) 20 1 97500429 115293699 18873081 1101600 21789
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=17) 21 1 112126275 131682105 20688534 1154493 21789
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=18) 22 1 125113167 146084715 22136733 1186650 21465
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=19) 23 1 135171747 157086783 23089374 1195155 20817
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=20) 24 1 140756049 163005291 23406489 1177092 19845
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=21) 25 1 140044059 161869509 22936446 1129545 18549
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=22) 26 1 130918275 151401555 21515949 1049598 16929
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=23) 27 1 110946267 128996955 18970038 934335 14985
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=24) 28 1 77361237 91705203 15112089 780840 12717
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=25) 29 1 27042579 36210321 9743814 586197 10125
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=26) 38 1 4367439 82777707 13763277 578178 7209
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=27) 74 1 339449616 912211632 45629487 744471 3969
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=28) 769 1 134898800814 176192116677 696992283 920160 405
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=29) 33 (-1) 417452373 448000227 31206546 662175 3483
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=30) 34 (-1) 611992341 658402749 47509011 1106298 7695
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=2) (k:=31) 35 (-1) 850508181 915667821 66756474 1609065 12231
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤20 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=9) 13 1 8048889 10618614 2840913 280665 9477
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=10) 14 1 12030930 15518466 3822876 346032 10692
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=11) 15 1 16067889 20395962 4714443 397791 11421
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=12) 16 1 19537200 24523560 5406264 431568 11664
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=13) 17 1 21583017 26922942 5771493 442989 11421
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=14) 18 1 21087054 26335854 5665788 427680 10692
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=15) 19 1 16639425 21194946 4927311 381267 9477
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=16) 20 1 6509484 9594612 3376728 299376 7776
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=17) 28 1 27840024 34482915 6190668 334125 5589
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=18) 58 1 30047922 333551034 20968956 431568 2916
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=19) 23 (-1) 80704431 88705206 8203437 202905 243
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=3) (k:=20) 24 (-1) 138305880 152985024 15145704 470448 3888
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤15 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=3) (j:=4) (k:=9) 13 1 4006017 5434209 1595376 173583 6399
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=4) (k:=10) 14 1 4674429 6303015 1810755 188730 6561
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=4) (k:=11) 15 1 3651561 5123979 1643328 176985 6075
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=4) (k:=12) 17 1 1317222 2785509 1348245 152280 4941
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=4) (k:=13) 31 1 11208375 39102345 5242158 226395 3159
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=4) (k:=14) 157 1 1363918500 2456358615 49023711 327402 729
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=4) (k:=15) 19 (-1) 46872351 53264385 6645240 255555 2349
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤12 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=3) (j:=5) (k:=9) 13 1 488673 890028 472311 74439 3483
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=5) (k:=10) 21 1 847584 6631308 1551798 112752 2592
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=5) (k:=11) 79 1 244848825 343775340 14065569 193833 891
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=5) (k:=12) 16 (-1) 18925812 22131306 3360042 156168 1620
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
    · norm_num at hklo hmass
      have hkhi : k≤10 := by omega
      clear hmass
      interval_cases k
      · exact excluded_by_certificate (d:=3) (j:=6) (k:=9) 56 1 47985696 90293940 5395329 108621 729
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt
      · exact excluded_by_certificate (d:=3) (j:=6) (k:=10) 14 (-1) 7956549 9630333 1772199 99630 1215
          (by decide) (by intro x; unfold resultant shifted quadB quadP lineU lineV; ring)
          (by unfold finite_certificate; decide +kernel) ha hc0 hca hq hl hdvd hgt

end LittleMimir.A066023.DominantGap

namespace A066023.AdjacentCarries

private def binary (a l : ℤ) : ℤ :=
  a^6-a^5*l+a^4*l^2-a^3*l^3+a^2*l^4-a*l^5+l^6

private theorem binary_modEq {m a l z : ℤ} (h : l ≡ z [ZMOD m]) :
    binary a l ≡ binary a z [ZMOD m] := by
  have ha : a ≡ a [ZMOD m] := Int.ModEq.refl a
  unfold binary
  have h1 := (ha.pow 6).sub ((ha.pow 5).mul h)
  have h2 := h1.add ((ha.pow 4).mul (h.pow 2))
  have h3 := h2.sub ((ha.pow 3).mul (h.pow 3))
  have h4 := h3.add ((ha.pow 2).mul (h.pow 4))
  exact (h4.sub (ha.mul (h.pow 5))).add (h.pow 6)

private theorem binary_of_phi_divisor {n a l : ℤ}
    (hF : a*n^2+l ∣ phi n) : a*n^2+l ∣ binary a l := by
  have hl : l ≡ -a*n^2 [ZMOD a*n^2+l] := Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  have hdiv : a*n^2+l ∣ binary a (-a*n^2) := by
    rw [show binary a (-a*n^2) = phi n * (a^6*(n^6+n^5+n^4+n^3+n^2+n+1)) by
      unfold binary phi
      ring]
    exact hF.mul_right _
  exact Int.modEq_zero_iff_dvd.mp ((binary_modEq hl).trans (Int.modEq_zero_iff_dvd.mpr hdiv))

private theorem coprime_sum_left {a l : ℤ} (h : IsCoprime a l) : IsCoprime (a+l) a := by
  obtain ⟨u,v,he⟩ := h
  exact ⟨v,u-v,by linear_combination he⟩

private theorem coprime_complement_left {n a l : ℤ}
    (h : IsCoprime a l) : IsCoprime (a*n^2+l) a := by
  obtain ⟨u,v,he⟩ := h
  exact ⟨v,u-v*n^2,by linear_combination he⟩

private theorem binary_chart {n a l : ℤ} (hL : 0<l)
    (hLA : l<a) (hAn : a<n) (hcop : IsCoprime a l)
    (hF : a*n^2+l ∣ phi n) :
    ∃ C : ℤ, 0<C ∧ binary a l=(a*n^2+l)*C ∧
      a^5<2*(n^2+1)*C ∧ n^2*C<a^5 ∧
      a ∣ C-l^5 ∧ l ∣ n^2*C-a^5 ∧ a+l ∣ (n^2-1)*C-7*a^5 := by
  obtain ⟨C,hC⟩ := binary_of_phi_divisor hF
  have hA : 0<a := by omega
  have hn : 0<n := by omega
  have hAP : 0<a+l := by positivity
  have hRP : 0<a*n^2+l := by positivity
  have hPower : binary a l*(a+l)=a^7+l^7 := by unfold binary; ring
  have hBinary : 0<binary a l := by
    apply (mul_pos_iff_of_pos_right hAP).mp
    rw [hPower]
    positivity
  have hCP : 0<C := by
    apply (mul_pos_iff_of_pos_left hRP).mp
    rwa [← hC]
  have hBig : a^6 < 2*binary a l := by
    apply lt_of_mul_lt_mul_right _ hAP.le
    have hA7 := mul_lt_mul_of_pos_left hLA (show 0<a^6 by positivity)
    nlinarith only [hPower,hA7,pow_pos hL 7]
  have hSmall : binary a l < a^6 := by
    apply lt_of_mul_lt_mul_right _ hAP.le
    have hL6 := pow_lt_pow_left₀ hLA hL.le (by decide : 6 ≠ 0)
    have hL7 := mul_lt_mul_of_pos_right hL6 hL
    nlinarith only [hPower,hL7]
  have hClo : a^5<2*(n^2+1)*C := by
    apply lt_of_mul_lt_mul_left _ hA.le
    have hProd := mul_lt_mul_of_pos_right hLA hCP
    nlinarith only [hBig,hC,hProd]
  have hChi : n^2*C<a^5 := by
    apply lt_of_mul_lt_mul_left _ hA.le
    nlinarith only [hSmall,hC,mul_pos hL hCP]
  have hAres : a ∣ C-l^5 := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := l)
    · refine ⟨a^5-a^4*l+a^3*l^2-a^2*l^3+a*l^4-l^5-C*n^2,?_⟩
      unfold binary at hC
      linear_combination -hC
    · exact Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hLres : l ∣ n^2*C-a^5 := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := a)
    · refine ⟨-a^5+a^4*l-a^3*l^2+a^2*l^3-a*l^4+l^5-C,?_⟩
      unfold binary at hC
      linear_combination -hC
    · exact Int.isCoprime_iff_gcd_eq_one.mp hcop.symm
  have hAddres : a+l ∣ (n^2-1)*C-7*a^5 := by
    have hl : l ≡ -a [ZMOD a+l] := Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
    have h7 : binary a (-a)=7*a^6 := by unfold binary; ring
    have hmod := binary_modEq (a:=a) hl
    rw [h7] at hmod
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hmod
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := a)
    · refine ⟨-z-C,?_⟩
      linear_combination -hC - hz
    · exact Int.isCoprime_iff_gcd_eq_one.mp (coprime_sum_left hcop)
  exact ⟨C,hCP,hC,hClo,hChi,hAres,hLres,hAddres⟩

private theorem coprime_of_gcd_dvd_seven {r s : ℤ} (h : r.gcd s ∣ 7)
    (hseven : ¬(7:ℤ)∣r) : IsCoprime r s := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h with hone | h7
  · exact hone
  · have hr := Int.gcd_dvd_left r s
    rw [h7] at hr
    exact (hseven hr).elim

private theorem common_sum_divides_seven {n a l r : ℤ} (hF : a*n^2+l ∣ phi n)
    (hR : r ∣ a*n^2+l) (hAL : IsCoprime a l) : r.gcd (a+l) ∣ 7 := by
  let d : ℤ := r.gcd (a+l)
  have hDr : d ∣ r := Int.gcd_dvd_left r (a+l)
  have hDsum : d ∣ a+l := Int.gcd_dvd_right r (a+l)
  have hDR := hDr.trans hR
  have hDPhi := hDR.trans hF
  have hDA : IsCoprime d a :=
    (coprime_complement_left (n:=n) hAL).of_isCoprime_of_dvd_left hDR
  have hAmul : d ∣ a*(n^2-1) := by
    have hs := dvd_sub hDR hDsum
    rwa [show a*n^2+l-(a+l)=a*(n^2-1) by ring] at hs
  have hn2 : d ∣ n^2-1 :=
    Int.dvd_of_dvd_mul_right_of_gcd_one hAmul (Int.isCoprime_iff_gcd_eq_one.mp hDA)
  have hlin : d ∣ 4-3*n := by
    have hh := dvd_sub hDPhi (hn2.mul_right (n^4-n^3+2*n^2-2*n+3))
    rwa [show phi n-(n^2-1)*(n^4-n^3+2*n^2-2*n+3)=4-3*n by unfold phi; ring] at hh
  have hd : d ∣ 7 := by
    have hh := dvd_add (hlin.mul_right (4+3*n)) (hn2.mul_right 9)
    rwa [show (4-3*n)*(4+3*n)+(n^2-1)*9=7 by ring] at hh
  exact Int.natCast_dvd_natCast.mp hd

private theorem seven_shift_of_phi {n : ℤ} (h : (7:ℤ) ∣ phi n) : (7:ℤ) ∣ n+1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h
  unfold phi at hz
  push_cast at hz
  have hc : ∀ x : ZMod 7, x^6-x^5+x^4-x^3+x^2-x+1=0 → x+1=0 := by decide
  have hN := hc n hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n+1) 7).mp (by push_cast; exact hN)

private theorem seven_shift_to_sum {n a l : ℤ} (hN : (7:ℤ)∣n+1)
    (hR : (7:ℤ)∣a*n^2+l) : (7:ℤ) ∣ a+l := by
  obtain ⟨k,hk⟩ := hN
  obtain ⟨r,hr⟩ := hR
  refine ⟨r-a*(n-1)*k,?_⟩
  linear_combination hr-a*(n-1)*hk

private theorem no_square_seven_binary {a l : ℤ} (hcop : IsCoprime a l)
    (hs : (7:ℤ)∣a+l) : ¬(49:ℤ)∣binary a l := by
  intro hBad
  obtain ⟨k,hk⟩ := hs
  have hSub : (49:ℤ) ∣ binary a l - 7*a^6 := by
    refine ⟨2401*k^6-2401*a*k^5+1029*a^2*k^4-245*a^3*k^3+
      35*a^4*k^2-3*a^5*k,?_⟩
    rw [show binary a l =
      (a+l)^6-7*a*(a+l)^5+21*a^2*(a+l)^4-35*a^3*(a+l)^3+
        35*a^4*(a+l)^2-21*a^5*(a+l)+7*a^6 by unfold binary; ring, hk]
    ring
  obtain ⟨j,hj⟩ := dvd_sub hBad hSub
  have ha6 : (7:ℤ)∣a^6 := ⟨j,by
    apply mul_left_cancel₀ (show (7:ℤ)≠0 by decide)
    linear_combination hj⟩
  have haZ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^6) 7).mpr ha6
  push_cast at haZ
  have haZero : ∀ x : ZMod 7, x^6=0 → x=0 := by decide
  have ha7 : (7:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp
    (haZero a haZ)
  have hl7 : (7:ℤ)∣l := by
    rw [← add_sub_cancel_left a l,hk]
    exact dvd_sub (dvd_mul_right _ _) ha7
  obtain ⟨u,v,he⟩ := hcop
  have h1 : (7:ℤ)∣1 := he ▸ dvd_add (ha7.mul_left u) (hl7.mul_left v)
  norm_num at h1

private theorem first_carry_at_least_two_below_base {n a l : ℤ}
    (hL : 0<l) (hLA : l<a) (hAn : a<n)
    (hF : a*n^2+l ∣ phi n) : a+2≤n := by
  by_contra! hclose
  have ha : a=n-1 := by omega
  subst a
  let d := n-1-l
  let R := (n-1)*n^2+l
  let P := (d+1)*(n^2-n+1)+d^2
  have hd0 : 0≤d := by omega
  have hd : d≤n-2 := by omega
  have hn : 0<n-1 := by omega
  have hS : 0<n^2-n+1 := by nlinarith only [sq_nonneg (n-1)]
  have hP0 : 0<P := by dsimp [P]; positivity
  have hP1 : P<R := by
    have hM := mul_le_mul_of_nonneg_right (show d+1≤n-1 by omega) hS.le
    have hD := pow_le_pow_left₀ hd0 hd 2
    dsimp only [P,R]
    nlinarith only [hM,hD,hL,hn]
  have hDiv : R∣P := by
    have h := dvd_sub hF (dvd_mul_right R (n^3+d))
    rwa [show phi n-R*(n^3+d)=P by unfold phi; dsimp [R,P,d]; ring] at h
  exact (not_lt_of_ge (Int.le_of_dvd hP0 hDiv)) hP1

end A066023.AdjacentCarries

namespace A066023.AdjacentCarries

private theorem no_second_carry_deficit {n l : ℤ} (hL : 0<l)
    (hGap : 4≤n-2-l) (hF : (n-2)*n^2+l∣phi n) : False := by
  by_cases hn : 10≤n
  · let d := n-2-l
    let R := (n-2)*n^2+l
    let P := (3*d+9)*n^2+(d-1)*n+(d+3)^2
    have hdd : d=n-2-l := rfl
    have hd4 : 4≤d := hGap
    have hdhi : d≤n-3 := by omega
    have hn0 : 0<n := by omega
    have hn2 : 0<n-2 := by omega
    have hR0 : 0<R := by dsimp [R]; positivity
    have hd1 : 0≤d-1 := by omega
    have hd3 : 0<3*d+9 := by omega
    have hP0 : 0<P := by
      dsimp [P]
      positivity
    have hP4 : P<4*R := by
      have h1 := mul_le_mul_of_nonneg_right (show 3*d+9≤3*n by omega) (sq_nonneg n)
      have h2 := mul_le_mul_of_nonneg_right (show d-1≤n-4 by omega) hn0.le
      have h3 := pow_le_pow_left₀ (show 0≤d+3 by omega) (show d+3≤n by omega) 2
      have h4 := mul_nonneg (show 0≤n-10 by omega) (sq_nonneg n)
      dsimp only [P,R]
      nlinarith only [h1,h2,h3,h4,hL,hn0]
    have hDiv : R∣P := by
      have h := dvd_sub hF (dvd_mul_right R (n^3+n^2+2*n+d+4))
      change R∣phi n-R*(n^3+n^2+2*n+d+4) at h
      rwa [show phi n-R*(n^3+n^2+2*n+d+4)=P by
        unfold phi
        dsimp [R,P,d]
        ring] at h
    obtain ⟨j,hj⟩ := hDiv
    have hj0 : 0<j := (mul_pos_iff_of_pos_left hR0).mp (hj ▸ hP0)
    have hj4 : j<4 := by
      apply lt_of_mul_lt_mul_left _ hR0.le
      rw [← hj]
      simpa only [mul_comm R 4] using hP4
    let U := (d-1)*n+(d+3)^2-j*l
    have hU0 : 0<U := by
      have h1 := mul_le_mul_of_nonneg_right (show j≤3 by omega) hL.le
      have h2 := mul_le_mul_of_nonneg_left (show l<n by omega).le (by decide : (0:ℤ)≤3)
      have h3 := mul_le_mul_of_nonneg_right (show 3≤d-1 by omega) hn0.le
      dsimp only [U]
      nlinarith only [h1,h2,h3,sq_pos_of_ne_zero (show d+3≠0 by omega)]
    have hU2 : U<2*n^2 := by
      have h1 := mul_le_mul_of_nonneg_right (show d-1≤n-4 by omega) hn0.le
      have h2 := pow_le_pow_left₀ (show 0≤d+3 by omega) (show d+3≤n by omega) 2
      dsimp only [U]
      nlinarith only [h1,h2,mul_pos hj0 hL,hn0]
    have hUeq : U=(j*(n-2)-3*d-9)*n^2 := by
      dsimp [P,R] at hj
      dsimp [U]
      linear_combination hj
    let s := j*(n-2)-3*d-9
    have hs0 : 0<s := by
      apply (mul_pos_iff_of_pos_right (show 0<n^2 by positivity)).mp
      rwa [← hUeq]
    have hs2 : s<2 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg n)
      rwa [← hUeq]
    have hs : s=1 := by omega
    have hD : j*(n-2)-10=3*d := by
      dsimp [s] at hs
      omega
    have hUeqn : U=n^2 := by simpa only [← show s=j*(n-2)-3*d-9 from rfl,hs,one_mul] using hUeq
    let w := j*(n-2)-10
    have hPol : (3*w-9)*n+w^2+18*w+81-j*(9*n-18-3*w)-9*n^2=0 := by
      dsimp only [w]
      rw [hD]
      rw [show 9*n-18-3*(3*d)=9*l by linear_combination -9*hdd]
      dsimp [U] at hUeqn
      linear_combination 9*hUeqn
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with hj1 | hj2 | hj3
    · dsimp [w] at hPol
      rw [hj1] at hPol
      nlinarith only [hPol,hn0,sq_nonneg n]
    · dsimp [w] at hPol
      rw [hj2] at hPol
      have hN : n*(n-77)=23 := by linear_combination hPol
      by_cases hle : n≤77
      · have hnonpos := mul_nonpos_of_nonneg_of_nonpos hn0.le (show n-77≤0 by omega)
        omega
      · have hge := mul_le_mul_of_nonneg_left (show 1≤n-77 by omega) hn0.le
        rw [mul_one] at hge
        omega
    · dsimp [w] at hPol
      rw [hj3] at hPol
      have hN : 9*(n*(n-11))=41 := by linear_combination hPol
      by_cases hle : n≤11
      · have hnonpos := mul_nonpos_of_nonneg_of_nonpos hn0.le (show n-11≤0 by omega)
        omega
      · have hge := mul_le_mul_of_nonneg_left (show 1≤n-11 by omega) hn0.le
        rw [mul_one] at hge
        omega
  · have hnlo : 7≤n := by omega
    have hnhi : n≤9 := by omega
    have hLlo : 1≤l := by omega
    have hLhi : l≤3 := by omega
    interval_cases n <;> interval_cases l <;> norm_num [phi] at hF

end A066023.AdjacentCarries

namespace A066023.AdjacentCarries

private theorem exclude_quadratic_by_square {a b c n : ℤ}
    (h : a*n^2+b*n+c=0) (r : ℤ) (hr : 0≤r)
    (hl : r^2 < b^2-4*a*c) (hu : b^2-4*a*c < (r+1)^2) : False := by
  let x := |2*a*n+b|
  have hx : x^2=b^2-4*a*c := by
    dsimp [x]
    rw [sq_abs]
    linear_combination 4*a*h
  have hx0 : 0≤x := abs_nonneg _
  by_cases hle : x≤r
  · have hp := pow_le_pow_left₀ hx0 hle 2
    omega
  · have hp := pow_le_pow_left₀ (show 0≤r+1 by omega) (show r+1≤x by omega) 2
    omega

private theorem third_deficit_resultant {n j s : ℤ}
    (hjlo : 1 ≤ j) (hjhi : j ≤ 5) (hslo : 1 ≤ s) (hshi : s ≤ 5)
    (h : let w := j*(n-3)-55-s
      (25*w-25)*n+w^2+105*w+1375-j*(25*n-75-5*w)-25*s*n^2=0) :
    False := by
  dsimp at h
  interval_cases j <;> interval_cases s
  · have hEq : 1*n^2+(-1533)*n+(-1559)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1535 (by decide) (by decide) (by decide)
  · have hEq : (-24)*n^2+(-1560)*n+(-1550)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1511 (by decide) (by decide) (by decide)
  · have hEq : (-49)*n^2+(-1587)*n+(-1539)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1488 (by decide) (by decide) (by decide)
  · have hEq : (-74)*n^2+(-1614)*n+(-1526)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1467 (by decide) (by decide) (by decide)
  · have hEq : (-99)*n^2+(-1641)*n+(-1511)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1447 (by decide) (by decide) (by decide)
  · have hEq : 29*n^2+(-1643)*n+(-1761)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1704 (by decide) (by decide) (by decide)
  · have hEq : 4*n^2+(-1672)*n+(-1751)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1680 (by decide) (by decide) (by decide)
  · have hEq : (-21)*n^2+(-1701)*n+(-1739)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1657 (by decide) (by decide) (by decide)
  · have hEq : (-46)*n^2+(-1730)*n+(-1725)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1635 (by decide) (by decide) (by decide)
  · have hEq : (-71)*n^2+(-1759)*n+(-1709)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1615 (by decide) (by decide) (by decide)
  · have hEq : 59*n^2+(-1755)*n+(-1975)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1883 (by decide) (by decide) (by decide)
  · have hEq : 34*n^2+(-1786)*n+(-1964)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1859 (by decide) (by decide) (by decide)
  · have hEq : 9*n^2+(-1817)*n+(-1951)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1836 (by decide) (by decide) (by decide)
  · have hEq : (-16)*n^2+(-1848)*n+(-1936)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1814 (by decide) (by decide) (by decide)
  · have hEq : (-41)*n^2+(-1879)*n+(-1919)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1793 (by decide) (by decide) (by decide)
  · have hEq : 91*n^2+(-1869)*n+(-2201)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2072 (by decide) (by decide) (by decide)
  · have hEq : 66*n^2+(-1902)*n+(-2189)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2048 (by decide) (by decide) (by decide)
  · have hEq : 41*n^2+(-1935)*n+(-2175)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2025 (by decide) (by decide) (by decide)
  · have hEq : 16*n^2+(-1968)*n+(-2159)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2002 (by decide) (by decide) (by decide)
  · have hEq : (-9)*n^2+(-2001)*n+(-2141)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 1981 (by decide) (by decide) (by decide)
  · have hEq : 125*n^2+(-1985)*n+(-2439)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2271 (by decide) (by decide) (by decide)
  · have hEq : 100*n^2+(-2020)*n+(-2426)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2247 (by decide) (by decide) (by decide)
  · have hEq : 75*n^2+(-2055)*n+(-2411)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2224 (by decide) (by decide) (by decide)
  · have hEq : 50*n^2+(-2090)*n+(-2394)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2201 (by decide) (by decide) (by decide)
  · have hEq : 25*n^2+(-2125)*n+(-2375)=0 := by linear_combination h
    exact exclude_quadratic_by_square hEq 2180 (by decide) (by decide) (by decide)

set_option maxRecDepth 10000 in
private theorem no_small_third_carry_deficit :
    ∀ n l : Fin 64, 0<l.val → 4≤(n.val:ℤ)-3-l.val →
      ¬ (((n.val:ℤ)-3)*(n.val:ℤ)^2+l.val∣phi n.val) := by
  unfold phi
  decide +kernel

private theorem no_third_carry_deficit {n l : ℤ} (hL : 0<l)
    (hGap : 4≤n-3-l) (hF : (n-3)*n^2+l∣phi n) : False := by
  by_cases hn : 64≤n
  · let d := n-3-l
    let R := (n-3)*n^2+l
    let X := (5*d-1)*n+d^2+21*d+55
    let P := (5*d+55)*n^2+X
    have hdd : d=n-3-l := rfl
    have hd4 : 4≤d := hGap
    have hdhi : d≤n-4 := by omega
    have hn0 : 0<n := by omega
    have hn3 : 0<n-3 := by omega
    have hR0 : 0<R := by dsimp [R]; positivity
    have hd1 : 0≤5*d-1 := by omega
    have hd3 : 0<5*d+55 := by omega
    have hXlo : 0<X := by
      dsimp [X]
      positivity
    have hXhi : X≤6*n^2-8*n-13 := by
      have h1 := mul_le_mul_of_nonneg_right (show 5*d-1≤5*n-21 by omega) hn0.le
      have h2 := pow_le_pow_left₀ (show 0≤d by omega) hdhi 2
      have h3 := mul_le_mul_of_nonneg_left hdhi (by decide : (0:ℤ)≤21)
      dsimp only [X]
      nlinarith only [h1,h2,h3]
    have hP0 : 0<P := by dsimp only [P]; positivity
    have hP6 : P<6*R := by
      have h1 := mul_le_mul_of_nonneg_right (show 5*d+55≤5*n+35 by omega) (sq_nonneg n)
      have h2 := mul_nonneg (show 0≤n-59 by omega) (sq_nonneg n)
      dsimp only [P,R]
      nlinarith only [h1,h2,hXhi,hL,hn0]
    have hDiv : R∣P := by
      have h := dvd_sub hF (dvd_mul_right R (n^3+2*n^2+6*n+d+18))
      change R∣phi n-R*(n^3+2*n^2+6*n+d+18) at h
      rwa [show phi n-R*(n^3+2*n^2+6*n+d+18)=P by
        unfold phi
        dsimp [R,P,X,d]
        ring] at h
    obtain ⟨j,hj⟩ := hDiv
    have hj0 : 0<j := (mul_pos_iff_of_pos_left hR0).mp (hj ▸ hP0)
    have hj6 : j<6 := by
      apply lt_of_mul_lt_mul_left _ hR0.le
      rw [← hj]
      simpa only [mul_comm R 6] using hP6
    let U := X-j*l
    have hU0 : 0<U := by
      have h1 := mul_le_mul_of_nonneg_right (show j≤5 by omega) hL.le
      have h2 := mul_le_mul_of_nonneg_left (show l<n by omega).le (by decide : (0:ℤ)≤5)
      have h3 := mul_le_mul_of_nonneg_right (show 5≤5*d-1 by omega) hn0.le
      dsimp only [U,X]
      nlinarith only [h1,h2,h3,sq_nonneg d,show 0≤21*d by positivity]
    have hU6 : U<6*n^2 := by
      dsimp only [U]
      nlinarith only [hXhi,mul_pos hj0 hL,hn0]
    let s := j*(n-3)-5*d-55
    have hUeq : U=s*n^2 := by
      dsimp [P,R] at hj
      dsimp [U,s]
      linear_combination hj
    have hs0 : 0<s := by
      apply (mul_pos_iff_of_pos_right (show 0<n^2 by positivity)).mp
      rwa [← hUeq]
    have hs6 : s<6 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg n)
      rwa [← hUeq]
    apply third_deficit_resultant (n:=n) (j:=j) (s:=s) (by omega) (by omega)
      (by omega) (by omega)
    dsimp only
    have hD : j*(n-3)-55-s=5*d := by dsimp [s]; ring
    rw [hD, show 25*n-75-5*(5*d)=25*l by linear_combination -25*hdd]
    dsimp [U,X] at hUeq
    linear_combination 25*hUeq
  · obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0≤n by omega)
    obtain ⟨L,rfl⟩ := Int.eq_ofNat_of_zero_le hL.le
    have hNhi : N<64 := by exact_mod_cast lt_of_not_ge hn
    have hL64 : L<64 := by omega
    exact no_small_third_carry_deficit ⟨N,hNhi⟩ ⟨L,hL64⟩
      (by exact_mod_cast hL) hGap hF

end A066023.AdjacentCarries

namespace A066023.AdjacentCarries

private def witness (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

private def jet (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => -(t+n-1)
  | 4 => t+n-1
  | 5 => 1-n
  | _ => n*t-1

private def support (Q : Fin 7 → ℤ) := Finset.univ.filter fun i => Q i ≠ 1

private theorem label_of_seven {n t : ℤ} (hn : (7:ℤ)∣n+1)
    (i : Fin 7) (hi : (7:ℤ)∣witness n t i) : (t:ZMod 7)=(i.val:ZMod 7) := by
  have hN := (ZMod.intCast_zmod_eq_zero_iff_dvd (n+1) 7).mpr hn
  push_cast at hN
  have hN' : (n:ZMod 7)=-1 := eq_neg_of_add_eq_zero_left hN
  have hW := (ZMod.intCast_zmod_eq_zero_iff_dvd (witness n t i) 7).mpr hi
  have h7 : (7:ZMod 7)=0 := by decide
  fin_cases i
  all_goals
    norm_num [witness, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow] at hW ⊢
    try simp only [hN'] at hW
    first | exact hW | linear_combination hW | linear_combination -hW |
      linear_combination hW-h7 | linear_combination -hW-h7

private theorem phi_of_seven_shift {n : ℤ} (h : (7:ℤ) ∣ n+1) : (7:ℤ) ∣ phi n := by
  obtain ⟨k,hk⟩ := h
  refine ⟨1+k*(n^5-2*n^4+3*n^3-4*n^2+5*n-6),?_⟩
  unfold phi
  linear_combination (n^5-2*n^4+3*n^3-4*n^2+5*n-6)*hk

private theorem prime_seven_int : Prime (7:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by decide)

private theorem seven_free_complement_choice {n a l r : ℤ} (h : a*n^2+l ∣ phi n)
    (hr : r ∣ a*n^2+l) (hfree : ¬(7:ℤ)∣r) (hAL : IsCoprime a l) :
    IsCoprime r 7 ∧ IsCoprime r (n+1) ∧ IsCoprime r (a+l) := by
  have hR7 : r.gcd 7 ∣ 7 := by
    exact_mod_cast Int.gcd_dvd_right r 7
  exact ⟨coprime_of_gcd_dvd_seven hR7 hfree,
    coprime_of_gcd_dvd_seven (common_shift_divides_seven (hr.trans h)) hfree,
    coprime_of_gcd_dvd_seven (common_sum_divides_seven h hr hAL) hfree⟩

private theorem square_of_seven_dvd_product {x y : ℤ} (hx : (7:ℤ)∣x) (hy : (7:ℤ)∣y) :
    (49:ℤ)∣x*y := by
  have h := mul_dvd_mul hx hy
  norm_num at h
  exact h

private structure DominantChart (n t A L C c j k : ℤ) (Q : Fin 7 → ℤ) : Prop where
  base : 2≤n
  shift : n<t
  shiftCap : t≤n^2-n
  primeCap : ∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*n^4
  divides : phi n ∣ t*phi ((n+1)*t-1)
  excludesRamifiedPair : 7 ∣ n+1 → ∀ i j, i.val < j.val → ¬ phi n ∣ 7*witness n t i*witness n t j
  positive : ∀ i, 0<Q i
  assigned : ∀ i, Q i∣witness n t i
  product : (∏ i,Q i)=phi n
  disjoint : ∀ i j, i ≠ j → IsCoprime (Q i) (Q j)
  separatesWitnesses : ∀ i j, i ≠ j → IsCoprime (Q i) (witness n t j)
  cofactor : ∃ b : ℤ, 0<b ∧ (∏ i ∈ support Q,witness n t i)=phi n*b ∧
    b ≡ (n+1)*(∏ i ∈ support Q,jet n t i) [ZMOD n^2]
  largest : n^3<Q 5
  complementarySupport : 3≤((support Q).erase 5).card
  lowerCarry : 0<L
  carryDifference : 4≤A-L
  carryDeficit : A+4≤n
  primitiveCarry : IsCoprime A L
  complement : (∏ i ∈ Finset.univ.erase (5 : Fin 7),Q i)=A*n^2+L
  complementLo : n^2 < A*n^2+L
  complementHi : A*n^2+L≤n^3-n^2+n-1
  carryL : n^2*t-n+1=Q 5*L
  carryA : n^4-n^3+n^2-n+1-t=Q 5*A
  lowerCubic : A*n^2+L≤n*L^3-A^3
  height : n*A<L^3
  lowerL : n<L^2
  quotientPositive : 0<c
  cubic : c*(A*n^2+L)=n*L^3-A^3
  firstIndex : 1≤j ∧ j≤2*(A-L) ∧ j*(n+1)<(2*(A-L)+1)*A
  secondIndex : (A-L)^2≤k ∧ j*k<(2*(A-L)+1)*(A-L)^2
  linearIndex : j*(n+1)=A^2-A*L+L^2-n*c
  integralIndex : (A-L)^2*n=k*A+c
  quotientHeight : c*n<A^2 ∧ c<A
  binaryPositive : 0<C
  binaryEq : binary A L=(A*n^2+L)*C
  binaryLo : A^5<2*(n^2+1)*C
  binaryHi : n^2*C<A^5
  binaryResidues : A∣C-L^5 ∧ L∣n^2*C-A^5 ∧ A+L∣(n^2-1)*C-7*A^5

end A066023.AdjacentCarries

namespace OMA.R_oeis_a066023_R1_H1_R1_H2_R1_H3_R1

open A066023.AdjacentCarries
open LittleMimir.A066023.DominantGap

/-- A dominant fifth block whose complement misses seven. The primitive
carry gap is at least four and the complement divides the homogeneous
cyclotomic value with the stated small cofactor and exact carry indices. -/
def H1 : Prop :=
  ∀ (n t A L C c j k : ℤ) (Q : Fin 7 → ℤ), DominantChart n t A L C c j k Q →
    IsCoprime (A*n^2+L) 7 → IsCoprime (A*n^2+L) (n+1) →
    IsCoprime (A*n^2+L) (A+L) →
    ((7:ℤ)∣n+1 → (7:ℤ)∣Q 5 ∧ (t:ZMod 7)=5) → False

/-- A dominant fifth block whose complement carries the single ramified
prime. Its residual factor and homogeneous cofactor are prime to seven,
and a unique complementary label receives the ramified factor. -/
def H2 : Prop :=
  ∀ (n t A L C c j k r : ℤ) (Q : Fin 7 → ℤ) (i : Fin 7),
    DominantChart n t A L C c j k Q →
    0<r → A*n^2+L=7*r → IsCoprime r (7*(n+1)*(A+L)) → IsCoprime C 7 →
    (7:ℤ)∣n+1 → (7:ℤ)∣A+L → i≠5 → (7:ℤ)∣Q i →
    (t:ZMod 7)=(i.val:ZMod 7) → (∀ k : Fin 7, k≠i → ¬(7:ℤ)∣Q k) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H1_R1_H2_R1.H3 := by
  classical
  intro h1 h2
  unfold OMA.R_oeis_a066023_R1_H1_R1_H2_R1.H3
  intro n t A L Q chart ht h5 hCount hL hLA hAn hcop hR hRlo hRhi htL htA
    hCub hLeast hHeight hLowL
  obtain ⟨hn,_ht1,htn,hPrime,hD,hPair,hPos,hAssign,hProd,hDisj,_hMany,hSep,hCof⟩ :=
    chart
  change (∏ i,Q i)=phi n at hProd
  have hRc : (∏ i ∈ Finset.univ.erase (5:Fin 7),Q i)=A*n^2+L :=
    hR.trans (by ring)
  have hFact : phi n=Q 5*(A*n^2+L) := by
    rw [← hProd,← hRc]
    exact (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ 5)).symm
  have hF : A*n^2+L∣phi n := ⟨Q 5, hFact.trans (mul_comm _ _)⟩
  rw [mul_comm (n^2) A] at hRlo hRhi hCub hLeast
  have hR0 : 0<A*n^2+L := by
    exact lt_trans (sq_pos_of_ne_zero (show n≠0 by omega)) hRlo
  obtain ⟨c,hc'⟩ := hCub
  have hc : c*(A*n^2+L)=n*L^3-A^3 := by simpa only [mul_comm c] using hc'.symm
  have hc0 : 0<c := by
    apply (mul_pos_iff_of_pos_right hR0).mp
    rw [hc]
    exact hR0.trans_le hLeast
  obtain ⟨j,k,hjlo,hjhi,hklo,hMass,hjSize,hjEq,hkEq,hcN,hcA⟩ :=
    indices_of_dominant_carry hL hLA hAn hcop hF hc0 hc
  have hGap : 4≤A-L := by
    by_contra! hFail
    have hA0 : 0<A := by omega
    obtain ⟨hQuad,hLin⟩ := equation_pair hA0 (show L=A-(A-L) by ring) hc hjEq hkEq
    have hNdiv : (A-L)^2 ∣ k*A+c := ⟨n,hkEq.symm⟩
    have hGT : (A-L)^2*A<k*A+c := by
      rw [← hkEq]
      exact mul_lt_mul_of_pos_left hAn (sq_pos_of_pos (sub_pos.mpr hLA))
    exact exclude_small_carry_gap (by omega) (by omega) hjlo hjhi hklo hMass
      (by omega) hc0 hcA hQuad hLin hNdiv hGT
  have hDeficit2 : A+3≤n := by
    have hs := first_carry_at_least_two_below_base hL hLA hAn hF
    by_contra! hFail
    have ha : A=n-2 := by omega
    rw [ha] at hGap hF
    exact no_second_carry_deficit hL hGap hF
  have hDeficit : A+4≤n := by
    by_contra! hFail
    have ha : A=n-3 := by omega
    rw [ha] at hGap hF
    exact no_third_carry_deficit hL hGap hF
  obtain ⟨C,hC0,hC,hCLo,hCHi,hCA,hCL,hCS⟩ := binary_chart hL hLA hAn hcop hF
  have hChart : DominantChart n t A L C c j k Q :=
    ⟨hn,ht,htn,hPrime,hD,hPair,hPos,hAssign,hProd,hDisj,hSep,hCof,h5,hCount,hL,hGap,
      hDeficit,hcop,hRc,hRlo,hRhi,htL,htA,hLeast,hHeight,hLowL,hc0,hc,
      ⟨hjlo,hjhi,hjSize⟩,⟨hklo,hMass⟩,hjEq,hkEq,⟨hcN,hcA⟩,hC0,hC,hCLo,hCHi,
      ⟨hCA,hCL,hCS⟩⟩
  by_cases hSeven : (7:ℤ)∣A*n^2+L
  · have hSevenCopy := hSeven
    obtain ⟨r,hr⟩ := hSevenCopy
    have hr0 : 0<r := (mul_pos_iff_of_pos_left (by decide : (0:ℤ)<7)).mp (hr ▸ hR0)
    have hrdvd : r ∣ A*n^2+L := ⟨7,hr.trans (mul_comm 7 r)⟩
    have hrFree : ¬(7:ℤ)∣r := by
      intro hBad
      have hSquare := square_of_seven_dvd_product (dvd_refl (7:ℤ)) hBad
      rw [←hr] at hSquare
      exact no_square_seven n (hSquare.trans hF)
    obtain ⟨hr7,hrN,hrS⟩ := seven_free_complement_choice hF hrdvd hrFree hcop
    have hn7 := seven_shift_of_phi (hSeven.trans hF)
    have hs7 := seven_shift_to_sum hn7 hSeven
    have hCFree : ¬(7:ℤ)∣C := by
      intro hBad
      have hSquare := square_of_seven_dvd_product hSeven hBad
      rw [← hC] at hSquare
      exact no_square_seven_binary hcop hs7 hSquare
    have hC7 : IsCoprime C 7 := coprime_of_gcd_dvd_seven
      (by exact_mod_cast Int.gcd_dvd_right C 7) hCFree
    have hR7 : (7:ℤ)∣∏ v ∈ Finset.univ.erase (5:Fin 7), Q v := hRc.symm ▸ hSeven
    obtain ⟨i,hiMem,hi⟩ := (prime_seven_int.dvd_finsetProd_iff Q).mp hR7
    have hi5 := (Finset.mem_erase.mp hiMem).1
    have hUnique : ∀ k : Fin 7, k≠i → ¬(7:ℤ)∣Q k := by
      intro v hv hBad
      obtain ⟨a,b,he⟩ := hDisj i v hv.symm
      exact (show ¬(7:ℤ)∣1 by decide) (he ▸ dvd_add (hi.mul_left a) (hBad.mul_left b))
    exact h2 n t A L C c j k r Q i hChart hr0 hr ((hr7.mul_right hrN).mul_right hrS)
      hC7 hn7 hs7 hi5 hi (label_of_seven hn7 i (hi.trans (hAssign i))) hUnique
  · obtain ⟨hR7,hRN,hRS⟩ := seven_free_complement_choice hF (dvd_refl _) hSeven hcop
    apply h1 n t A L C c j k Q hChart hR7 hRN hRS
    intro hN
    have hDvd := phi_of_seven_shift hN
    rw [hFact] at hDvd
    have hQ7 := (prime_seven_int.dvd_mul.mp hDvd).resolve_right hSeven
    exact ⟨hQ7,label_of_seven hN 5 (hQ7.trans (hAssign 5))⟩

end OMA.R_oeis_a066023_R1_H1_R1_H2_R1_H3_R1
