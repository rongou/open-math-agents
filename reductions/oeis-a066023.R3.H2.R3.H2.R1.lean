import OMAReductions.R_oeis_a066023_R3_H2_R3

/-! Split the multiple-prime complement at the square and retain both full
prime powers. The carry units apply to the complete complementary block,
which may have more than two active primes. -/

namespace OMA.R_oeis_a066023_R3_H2_R3_H2_R1

open OMA.R_oeis_a066023_R3_H2_R3

/-- The complementary block and its companion carry satisfy a second
square-modulus relation and a height-sensitive bound. -/
theorem residual_coordinates {n m h : ℕ} (hn : 1<n) (hm : n < m)
    (hh : 0<h) (hHeight : h*m<n^3) :
    let F := (n^7+1)/(n+1)
    let G := F.gcd (n^5-m)
    let S := F/G
    let A := (n^2*m+1)/G
    0<A ∧ n^2∣S+(n-1)*A ∧ h*(n-1)*A<S := by
  intro F G S A
  have hM3 : m<n^3 := (Nat.le_mul_of_pos_left m hh).trans_lt hHeight
  have hM5 : m<n^5 := hM3.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  let D := n^5-m
  let B := D/G
  have hFn : (n+1)*F=n^7+1 := Nat.mul_div_cancel' (shifted_dvd n)
  have hFF : 0<F := by
    apply Nat.pos_of_ne_zero
    intro hZero
    simp [hZero] at hFn
  have hG0 : 0<G := Nat.gcd_pos_of_pos_left D hFF
  have hGd : G∣D := Nat.gcd_dvd_right F D
  have hGf : G∣F := Nat.gcd_dvd_left F D
  have hGF : G*S=F := Nat.mul_div_cancel' hGf
  have hGB : G*B=D := Nat.mul_div_cancel' hGd
  have hGn : G∣n^7+1 := hGf.trans (Nat.div_dvd_of_dvd (shifted_dvd n))
  have hID : n^2*D+(n^2*m+1)=n^7+1 := by
    have hD : D+m=n^5 := Nat.sub_add_cancel hM5.le
    have hScale := congrArg (fun z : ℕ => n^2*z) hD
    nlinarith only [hScale]
  have hGa : G∣n^2*m+1 := by
    have he := Nat.dvd_sub hGn (dvd_mul_of_dvd_right hGd (n^2))
    rwa [←hID,Nat.add_sub_cancel_left] at he
  have hGA : G*A=n^2*m+1 := Nat.mul_div_cancel' hGa
  have hA0 : 0<A := by
    apply Nat.pos_of_ne_zero
    intro hZero
    simp [hZero] at hGA
  have hS0 : 0<S := by
    apply Nat.pos_of_ne_zero
    intro hZero
    simp [hZero] at hGF
    omega
  have hIntGF : (G:ℤ)*(S:ℤ)=F := by exact_mod_cast hGF
  have hIntGB : (G:ℤ)*(B:ℤ)=D := by exact_mod_cast hGB
  have hIntGA : (G:ℤ)*(A:ℤ)=(n:ℤ)^2*m+1 := by exact_mod_cast hGA
  have hIntFn : ((n:ℤ)+1)*(F:ℤ)=(n:ℤ)^7+1 := by exact_mod_cast hFn
  have hIntID : (n:ℤ)^2*(D:ℤ)+((n:ℤ)^2*m+1)=(n:ℤ)^7+1 := by exact_mod_cast hID
  have hz : ((n:ℤ)+1)*(S:ℤ)=(n:ℤ)^2*B+A := by
    apply mul_left_cancel₀ (by exact_mod_cast hG0.ne' : (G:ℤ)≠0)
    linear_combination ((n:ℤ)+1)*hIntGF+hIntFn-(n:ℤ)^2*hIntGB-hIntGA-hIntID
  let z : ℤ := (n:ℤ)*B-S
  have hSplit : (S:ℤ)=A+(n:ℤ)*z := by dsimp [z]; linear_combination hz
  have hSecond : z+A=(n:ℤ)*(B-z) := by
    have hN : (n:ℤ)*(z+A-(n:ℤ)*(B-z))=0 := by
      linear_combination hz-((n:ℤ)+1)*hSplit
    have hZero := (mul_eq_zero.mp hN).resolve_left (by exact_mod_cast (show n≠0 by omega))
    linarith only [hZero]
  have hDvd : (n:ℤ)^2∣(S:ℤ)+((n:ℤ)-1)*A :=
    ⟨(B:ℤ)-z,by linear_combination hSplit+(n:ℤ)*hSecond⟩
  have hDvdNat : n^2∣S+(n-1)*A := by
    have hCast : (n:ℤ)^2∣((S+(n-1)*A:ℕ):ℤ) := by
      push_cast [Nat.cast_sub (show 1≤n by omega)]
      exact hDvd
    exact_mod_cast hCast
  have hFheight : ((n:ℤ)-1)*(n:ℤ)^5 < (F:ℤ) := by
    rw [cyclo_cast n]
    have hN : (1:ℤ)≤n := by exact_mod_cast (show 1≤n by omega)
    have hTop := mul_nonneg (sub_nonneg.mpr hN) (show (0:ℤ)≤(n:ℤ)^3+n by positivity)
    nlinarith only [hTop]
  have hAf : (A:ℤ)*F=(S:ℤ)*((n:ℤ)^2*m+1) := by
    linear_combination -(A:ℤ)*hIntGF+(S:ℤ)*hIntGA
  have hn0 : 0<(n:ℤ) := by exact_mod_cast (show 0<n by omega)
  have hH0 : 0<(h:ℤ) := by exact_mod_cast hh
  have hA0z : 0<(A:ℤ) := by exact_mod_cast hA0
  have hS0z : 0<(S:ℤ) := by exact_mod_cast hS0
  have hLoZ : (n:ℤ) < m := by exact_mod_cast hm
  have hHeightZ : (h:ℤ)*m<(n:ℤ)^3 := by exact_mod_cast hHeight
  have hCap : (h:ℤ)≤(n:ℤ)^2 := by
    apply le_of_mul_le_mul_right _ hn0
    have hSpan := mul_lt_mul_of_pos_left hLoZ hH0
    nlinarith only [hSpan,hHeightZ]
  have hMh : (h:ℤ)*((n:ℤ)^2*m+1)≤(n:ℤ)^5 := by
    have hStep : (h:ℤ)*m≤(n:ℤ)^3-1 := by omega
    have hScale := mul_le_mul_of_nonneg_left hStep (sq_nonneg (n:ℤ))
    nlinarith only [hScale,hCap]
  have hBound : (h:ℤ)*((n:ℤ)-1)*A<S := by
    have hLb := mul_lt_mul_of_pos_left hFheight (mul_pos hH0 hA0z)
    have hUb := mul_le_mul_of_nonneg_left hMh hS0z.le
    have hEq := congrArg (fun x : ℤ => (h:ℤ)*x) hAf
    have hBig : (h:ℤ)*((n:ℤ)-1)*A*(n:ℤ)^5<(S:ℤ)*(n:ℤ)^5 := by
      nlinarith only [hLb,hUb,hEq]
    exact lt_of_mul_lt_mul_right hBig (pow_nonneg hn0.le 5)
  refine ⟨hA0,hDvdNat,?_⟩
  exact_mod_cast (show (h:ℤ)*((n-1:ℕ):ℤ)*A<S by
    simpa only [Nat.cast_sub (show 1≤n by omega),Nat.cast_one] using hBound)

/-- If the height is below one h-th of the cube, the residual mass
lies strictly above h/(h+1) of the square. -/
theorem residual_mass {n m h : ℕ} (hn : 1<n) (hm : n < m) (hh : 0<h)
    (hHeight : h*m<n^3) :
    let F := (n^7+1)/(n+1)
    let S := F/F.gcd (n^5-m)
    h*n^2<(h+1)*S := by
  intro F S
  let A := (n^2*m+1)/F.gcd (n^5-m)
  obtain ⟨hA,hDiv,hBound⟩ := residual_coordinates hn hm hh hHeight
  change 0<A at hA
  change n^2∣S+(n-1)*A at hDiv
  change h*(n-1)*A<S at hBound
  have hMass := Nat.le_of_dvd (show 0<S+(n-1)*A by omega) hDiv
  have hScale := Nat.mul_le_mul_left h hMass
  nlinarith only [hScale,hBound]

/-- The unrestricted interior height still forces more than half a square. -/
theorem half_square {n m : ℕ} (hn : 1<n) (hm : n < m) (hHi : m<n^3) :
    let F := (n^7+1)/(n+1)
    n^2<2*(F/F.gcd (n^5-m)) := by
  have hHeight : 1*m<n^3 := by simpa using hHi
  simpa using residual_mass hn hm (by decide : 0<1) hHeight

/-- At or below the square, the residual coordinates have exactly one
square carry. -/
theorem below_square {n m : ℕ} (hn : 1<n) (hm : n < m) (hHi : m<n^3) :
    let F := (n^7+1)/(n+1)
    let G := F.gcd (n^5-m)
    let S := F/G
    let A := (n^2*m+1)/G
    S≤n^2 → 0<A ∧ S<n^2 ∧ S+(n-1)*A=n^2 := by
  intro F G S A hS
  have hHeight : 1*m<n^3 := by simpa using hHi
  obtain ⟨hA,hDiv,hBound⟩ := residual_coordinates hn hm (by decide : 0<1) hHeight
  change 0<A at hA
  change n^2∣S+(n-1)*A at hDiv
  change 1*(n-1)*A<S at hBound
  obtain ⟨t,ht⟩ := hDiv
  have hSpos : 0<S := (Nat.zero_le _).trans_lt hBound
  have ht0 : 0<t := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0,mul_zero] at ht
    omega
  have ht1 : t=1 := by
    by_contra! h
    have hLower := Nat.mul_le_mul_left (n^2) (show 2≤t by omega)
    nlinarith only [hLower,ht,hBound,hS]
  rw [ht1,mul_one] at ht
  have hAdd : 0<(n-1)*A := Nat.mul_pos (by omega) hA
  exact ⟨hA,by omega,ht⟩

/-- The dominant principal divisor bounds the complementary block
strictly below the cube. -/
theorem dominant_cap {n p : ℕ} (hn : 1<n) :
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5%Q
    let F := N/(n+1)
    let S := F/F.gcd (n^5-M)
    Q∣F → n^3<Q → S<n^3 := by
  intro N Q M F S hQF hQlo
  let G := F.gcd (n^5-M)
  have hFn : (n+1)*F=N := Nat.mul_div_cancel' (shifted_dvd n)
  have hFF : 0<F := by
    apply Nat.pos_of_ne_zero
    intro h0
    dsimp [N] at hFn
    simp [h0] at hFn
  have hG0 : 0<G := Nat.gcd_pos_of_pos_left _ hFF
  have hGS : G*S=F := Nat.mul_div_cancel' (Nat.gcd_dvd_left F _)
  have hEq : M ≡ n^5 [MOD Q] := Nat.mod_modEq _ _
  have hM5 : M≤n^5 := Nat.mod_le _ _
  have hQG : Q∣G := Nat.dvd_gcd hQF ((Nat.modEq_iff_dvd' hM5).mp hEq)
  have hGG : n^3<G := hQlo.trans_le (Nat.le_of_dvd hG0 hQG)
  have hFCap : F<n^6 := by
    apply Nat.lt_of_mul_lt_mul_left (a := n+1)
    rw [hFn]
    dsimp [N]
    nlinarith only [one_lt_pow₀ hn (by decide : 6≠0)]
  by_contra! hMass
  have hLower := Nat.mul_lt_mul_of_pos_right hGG (by positivity : 0<n^3)
  have hUpper := Nat.mul_le_mul_left G hMass
  nlinarith only [hLower,hUpper,hGS,hFCap]

/-- The residual block is coprime to the principal difference and carries. -/
private theorem residual_units {n m ell : ℕ} (hn : 1<n) (hm : m<n^3)
    (hRoot : n^7+1∣m^7+1) :
    let F := (n^7+1)/(n+1)
    let D := n^5-m
    let G := F.gcd D
    let S := F/G
    let A := (n^2*m+1)/G
    S+(n-1)*A=ell*n^2 →
      G*S=F ∧ G*A=n^2*m+1 ∧ S.Coprime D ∧ S.Coprime G ∧ S.Coprime A ∧ S.Coprime ell := by
  intro F D G S A hCarry
  have hM5 : m<n^5 := hm.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  have hGd : G∣D := Nat.gcd_dvd_right _ _
  have hGf : G∣F := Nat.gcd_dvd_left _ _
  have hGF : G*S=F := Nat.mul_div_cancel' hGf
  have hGn : G∣n^7+1 := hGf.trans (Nat.div_dvd_of_dvd (shifted_dvd n))
  have hID : n^2*D+(n^2*m+1)=n^7+1 := by
    have hD : D+m=n^5 := Nat.sub_add_cancel hM5.le
    have hScale := congrArg (fun z : ℕ => n^2*z) hD
    nlinarith only [hScale]
  have hGa : G∣n^2*m+1 := by
    have h := Nat.dvd_sub hGn (hGd.mul_left (n^2))
    rwa [←hID,Nat.add_sub_cancel_left] at h
  have hGA : G*A=n^2*m+1 := Nat.mul_div_cancel' hGa
  have hSD : S.Coprime D := Nat.coprime_of_dvd fun q hq hqS =>
    (active_witness hn hM5 hRoot hq hqS).2.2.2.2
  have hSG := hSD.of_dvd_right hGd
  have hSF : S∣F := ⟨G,by simpa only [mul_comm] using hGF.symm⟩
  obtain ⟨f,hF⟩ := (show (S:ℤ)∣(F:ℤ) by exact_mod_cast hSF)
  have hC : (F:ℤ)=(n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1 := cyclo_cast n
  let W : ℤ := (n:ℤ)^4+(n:ℤ)^2+1
  have hSn : IsCoprime (S:ℤ) (n:ℤ) := ⟨f,-((n:ℤ)-1)*W,by dsimp [W]; linear_combination hC-hF⟩
  have hSn1 : IsCoprime (S:ℤ) ((n:ℤ)-1) := ⟨f,-(n:ℤ)*W,by dsimp [W]; linear_combination hC-hF⟩
  have hFn : ((n:ℤ)+1)*(F:ℤ)=(n:ℤ)^7+1 := by
    exact_mod_cast Nat.mul_div_cancel' (shifted_dvd n)
  have hGAZ : (G:ℤ)*(A:ℤ)=(n:ℤ)^2*m+1 := by exact_mod_cast hGA
  have hIDZ : (n:ℤ)^2*(D:ℤ)+((n:ℤ)^2*m+1)=(n:ℤ)^7+1 := by exact_mod_cast hID
  have hAeq : (G:ℤ)*(A:ℤ)+(n:ℤ)^2*(D:ℤ)=(S:ℤ)*((n+1:ℤ)*f) := by
    linear_combination hGAZ+hIDZ-hFn+((n:ℤ)+1)*hF
  have hGAunit : IsCoprime (S:ℤ) ((G:ℤ)*(A:ℤ)) := by
    obtain ⟨u,v,h⟩ := (hSn.pow_right (n := 2)).mul_right hSD.isCoprime
    refine ⟨u+v*((n+1:ℤ)*f),-v,?_⟩
    linear_combination h-v*hAeq
  have hSA : IsCoprime (S:ℤ) (A:ℤ) :=
    hGAunit.of_isCoprime_of_dvd_right ⟨G,mul_comm _ _⟩
  have hCarryZ : (S:ℤ)+((n:ℤ)-1)*A=(ell:ℤ)*(n:ℤ)^2 := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) hCarry
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hn.le,Nat.cast_one] using h
  have hEunit : IsCoprime (S:ℤ) ((ell:ℤ)*(n:ℤ)^2) := by
    obtain ⟨u,v,h⟩ := hSn1.mul_right hSA
    refine ⟨u-v,v,?_⟩
    linear_combination h-v*hCarryZ
  exact ⟨hGF,hGA,hSD,hSG,hSA.natCoprime,
    (hEunit.of_isCoprime_of_dvd_right ⟨(n:ℤ)^2,rfl⟩).natCoprime⟩

private theorem distinct_primary_blocks {n m r s : ℕ} (hn : 1<n) (hm : m<n^5)
    (hRoot : n^7+1∣m^7+1) (hr : r.Prime) (hs : s.Prime) (hrs : r≠s)
    (hrD : ¬r∣n^5-m) (hsD : ¬s∣n^5-m) :
    let F := (n^7+1)/(n+1)
    let S := F/F.gcd (n^5-m)
    r^F.factorization r * s^F.factorization s ∣ S := by
  intro F S
  have hS0 : S≠0 := (lt_of_lt_of_le (by omega : 0<n) (active_height hn hm)).ne'
  have hrFull : r^F.factorization r∣S := by
    apply (hr.pow_dvd_iff_le_factorization hS0).2
    rw [active_factorization hm hRoot hr,if_neg hrD]
  have hsFull : s^F.factorization s∣S := by
    apply (hs.pow_dvd_iff_le_factorization hS0).2
    rw [active_factorization hm hRoot hs,if_neg hsD]
  have hRS : r.Coprime s := hr.coprime_iff_not_dvd.mpr fun hd =>
    hrs ((Nat.prime_dvd_prime_iff_eq hr hs).mp hd)
  exact ((hRS.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd hrFull hsFull

private def SizeCase (bounds : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ n p r s : ℕ, 3≤n → p.Prime → r≠s →
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5%Q
    let F := N/(n+1)
    let G := F.gcd (n^5-M)
    let S := F/G
    let A := (n^2*M+1)/G
    Q∣F → n^3<Q → Q<2*n^4 → n<M → M<n^3 →
    r.Prime → r≠p → 7∣r-1 → r∣F → ¬r∣n+1 → r∣M^7+1 → ¬r∣n^5-M →
    s.Prime → s≠p → 7∣s-1 → s∣F → ¬s∣n+1 → s∣M^7+1 → ¬s∣n^5-M → n≤S →
    G*S=F → G*A=n^2*M+1 → 0<A → (n-1)*A<S → S<n^3 →
    S.Coprime (n^5-M) → S.Coprime G → S.Coprime A →
    r^F.factorization r * s^F.factorization s ∣ S →
    (∀ h : ℕ, 0<h → h*M<n^3 → h*n^2<(h+1)*S) →
    ∀ ell : ℕ, S+(n-1)*A=ell*n^2 → S.Coprime ell → bounds n S ell → ¬N/Q∣M^7+1

def H1 : Prop := SizeCase fun n S ell => S<n^2 ∧ ell=1

def H2 : Prop := SizeCase fun n S ell => n^2<S ∧ 1<ell ∧ ell<2*n

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H2_R3.H2 := by
  intro low high n p r s hn hp hrs N Q M F S hQF hQlo hQhi hMlo hMhi
    hr hrP hrOrder hrF hrShift hrRoot hrD hs hsP hsOrder hsF hsShift hsRoot hsD hSlo hRest
  let G := F.gcd (n^5-M)
  let A := (n^2*M+1)/G
  have hn1 : 1<n := by omega
  have hRoot : N∣M^7+1 := (complementary_test n p hp).2 hRest
  have hM5 : M<n^5 := hMhi.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨hA,hDiv,hCarry⟩ := residual_coordinates hn1 hMlo (by decide : 0<1)
    (show 1*M<n^3 by simpa using hMhi)
  change 0<A at hA
  change n^2∣S+(n-1)*A at hDiv
  have hCA : (n-1)*A<S := by simpa using hCarry
  have hCap : S<n^3 := dominant_cap (p := p) hn1 hQF hQlo
  have hBlocks := distinct_primary_blocks hn1 hM5 hRoot hr hs hrs hrD hsD
  have hMass (h : ℕ) (hh : 0<h) (hHi : h*M<n^3) : h*n^2<(h+1)*S :=
    residual_mass hn1 hMlo hh hHi
  by_cases hBelow : S≤n^2
  · obtain ⟨_,hBelow,hSq⟩ := below_square hn1 hMlo hMhi hBelow
    have hEq : S+(n-1)*A=1*n^2 := by simpa using hSq
    obtain ⟨hGS,hGA,hSD,hSG,hSA,hE⟩ := residual_units hn1 hMhi hRoot hEq
    exact low n p r s hn hp hrs hQF hQlo hQhi hMlo hMhi hr hrP hrOrder hrF hrShift hrRoot hrD
      hs hsP hsOrder hsF hsShift hsRoot hsD hSlo hGS hGA hA hCA hCap hSD hSG hSA hBlocks hMass
      1 hEq hE ⟨hBelow,rfl⟩ hRest
  · have hAbove : n^2<S := lt_of_not_ge hBelow
    obtain ⟨ell,hEq⟩ := hDiv
    rw [mul_comm (n^2) ell] at hEq
    have hEllLo : 1<ell := by
      by_contra! hh
      nlinarith only [Nat.mul_le_mul_right (n^2) hh,hEq,hAbove,Nat.zero_le ((n-1)*A)]
    have hEllHi : ell<2*n := by
      have hScaled : ell*n^2<(2*n)*n^2 := by nlinarith only [hEq,hCA,hCap]
      exact Nat.lt_of_mul_lt_mul_right hScaled
    obtain ⟨hGS,hGA,hSD,hSG,hSA,hE⟩ := residual_units hn1 hMhi hRoot hEq
    exact high n p r s hn hp hrs hQF hQlo hQhi hMlo hMhi hr hrP hrOrder hrF hrShift hrRoot hrD
      hs hsP hsOrder hsF hsShift hsRoot hsD hSlo hGS hGA hA hCA hCap hSD hSG hSA hBlocks hMass
      ell hEq hE ⟨hAbove,hEllLo,hEllHi⟩ hRest

end OMA.R_oeis_a066023_R3_H2_R3_H2_R1
