import OMAReductions.R_mo_278747_R1

/- Credit: @bigdegenenergy.  Scale the pair sums to rational numbers u,v,w
such that u+v+w = d*u*v*w, with d squarefree. The product of the three
norms 1+d*u² is the square of m = 2*n+5. Its ramified primes control d,
while no inert prime can divide m. Reciprocity gives the obstruction. -/

open scoped NumberTheorySymbols

private lemma odd_factor {m e : ℕ} (hm : m % 4 = 3) (he : Odd e)
    (hd : e ∣ m+1) : jacobiSym (e : ℤ) m = 1 := by
  have hmo : Odd m := ⟨m/2, by omega⟩
  have hcon : (m : ℤ) % e = (-1 : ℤ) % e := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨k,hk⟩ := hd
    have h : (m : ℤ)+1 = e*k := by exact_mod_cast hk
    exact ⟨-(k : ℤ), by linarith⟩
  have hJ := jacobiSym.mod_left' hcon
  rw [jacobiSym.at_neg_one he] at hJ
  rcases he with ⟨k,hk⟩
  by_cases h : e % 4 = 1
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h hmo, hJ, ZMod.χ₄_nat_one_mod_four h]
  · have h' : e % 4 = 3 := by omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four h' hm, hJ, ZMod.χ₄_nat_three_mod_four h']
    norm_num

private lemma reciprocity_obstruction {m d : ℕ} (hm : m % 4 = 3) (hd : d ∣ m+1)
    (sf : Squarefree d) (h8 : 2 ∣ d → m % 8 = 7) : jacobiSym (-(d : ℤ)) m = -1 := by
  have hmo : Odd m := ⟨m/2, by omega⟩
  rw [jacobiSym.neg _ hmo, ZMod.χ₄_nat_three_mod_four hm]
  by_cases h : 2 ∣ d
  · obtain ⟨k,hk⟩ := h
    have hkodd : Odd k := by
      have h4 : ¬ 4 ∣ d := by intro H; have := sf 2 H; simpa using this
      exact ⟨k/2, by omega⟩
    have ht := h8 (show 2 ∣ d from ⟨k,hk⟩)
    have hj := odd_factor hm hkodd (dvd_trans (hk ▸ dvd_mul_left k 2) hd)
    rw [hk, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.at_two hmo, hj,
      ZMod.χ₈_nat_mod_eight m, ht]
    decide
  · rw [odd_factor hm (show Odd d from ⟨d/2, by omega⟩) hd]; norm_num

private lemma ramified_factor {p d x a : ℕ} (hp : p.Prime) (sf : Squarefree d)
    (hd : p ∣ d) (ha : 0 < a) (hc : x.Coprime a) :
    ∃ l r : ℕ, 0 < r ∧ ¬ p ∣ l ∧ (p ∣ a → p ∣ r) ∧
      (1 + (d : ℚ) * ((x : ℚ)/a)^2) = (l : ℚ)/r := by
  by_cases h : p ∣ a
  · obtain ⟨s,hs⟩ := h
    obtain ⟨k,hk⟩ := hd
    have hpk : ¬ p ∣ k := by
      rintro ⟨t,ht⟩
      have H := sf p (show p*p ∣ d from ⟨t, by rw [hk,ht]; ring⟩)
      exact hp.ne_one (Nat.isUnit_iff.mp H)
    have hpx : ¬ p ∣ x := by
      intro H
      exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd H (show p ∣ a from ⟨s,hs⟩))
    have hsp : 0 < s := by
      by_contra! H
      have hzero : s=0 := by omega
      simp [hs,hzero] at ha
    refine ⟨p*s^2+k*x^2,p*s^2, by have := hp.pos; positivity, ?_, fun _ => dvd_mul_right .., ?_⟩
    · intro H
      have H' := (Nat.dvd_add_iff_right (dvd_mul_right p (s^2))).mpr H
      exact (hp.dvd_mul.mp H').elim hpk (fun h => hpx (hp.dvd_of_dvd_pow h))
    · rw [hs,hk]; push_cast; have := hp.pos; field_simp <;> ring
  · refine ⟨a^2+d*x^2,a^2,by positivity,?_,fun H => (h H).elim,?_⟩
    · intro H
      have H' := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd (x^2))).mpr H
      exact h (hp.dvd_of_dvd_pow H')
    · push_cast; field_simp <;> ring

private lemma reduced_frac {u : ℚ} (hu : 0 < u) : ∃ x a : ℕ,
    0 < a ∧ x.Coprime a ∧ u = (x : ℚ)/a := by
  refine ⟨u.num.natAbs,u.den,u.den_pos,u.reduced,?_⟩
  have h : (u.num.natAbs : ℤ) = u.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hu.le)
  rw [← Int.cast_natCast, h, Rat.num_div_den]

private lemma denominator_coprime {d m x y z a b c : ℕ} (sf : Squarefree d)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : x.Coprime a) (hy : y.Coprime b) (hz : z.Coprime c)
    (hnorm : (1+(d : ℚ)*((x:ℚ)/a)^2)*(1+d*((y:ℚ)/b)^2)*(1+d*((z:ℚ)/c)^2) = (m:ℚ)^2) :
    d.Coprime (a*b*c) := by
  by_contra H
  obtain ⟨p,hp,hpd,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
  obtain ⟨l,r,hr,hl,har,h1⟩ := ramified_factor hp sf hpd ha hx
  obtain ⟨j,s,hs,hj,hbs,h2⟩ := ramified_factor hp sf hpd hb hy
  obtain ⟨k,t,ht,hk,hct,h3⟩ := ramified_factor hp sf hpd hc hz
  rw [h1,h2,h3] at hnorm
  have eqn : l*j*k = m^2*r*s*t := by
    exact_mod_cast (show (l:ℚ)*j*k = (m:ℚ)^2*r*s*t by field_simp at hnorm; linarith only [hnorm])
  have : p ∣ m^2*r*s*t := by
    simp only [hp.dvd_mul] at hpt ⊢
    rcases hpt with ((H|H)|H)
    · exact Or.inl (Or.inl (Or.inr (har H)))
    · exact Or.inl (Or.inr (hbs H))
    · exact Or.inr (hct H)
  rw [← eqn] at this
  simp only [hp.dvd_mul,hl,hj,hk,or_self] at this

private lemma inert_factor {p d x a : ℕ} (hp : p.Prime) (hJ : jacobiSym (-(d:ℤ)) p = -1)
    (hc : x.Coprime a) : ¬ p ∣ a^2+d*x^2 := by
  intro H
  haveI : Fact p.Prime := ⟨hp⟩
  have H' : (p:ℤ) ∣ (a:ℤ)^2 - (-(d:ℤ))*(x:ℤ)^2 := by
    rw [neg_mul, sub_neg_eq_add]; exact_mod_cast H
  obtain ⟨ha,hx⟩ := jacobiSym.prime_dvd_of_eq_neg_one hJ H'
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (by exact_mod_cast hx) (by exact_mod_cast ha))

private lemma even_case {d m X Y Z T : ℕ} (hm : m%4=3) (hd : 2 ∣ d) (sf : Squarefree d)
    (hc : d.Coprime T) (h1 : (X+Y+Z)*T^2 = d*X*Y*Z)
    (h2 : (m+1)*T^2 = d*(X*Y+Y*Z+Z*X)) : m%8=7 := by
  obtain ⟨k,hk⟩ := hd
  have hT : Nat.Coprime 2 T := hc.coprime_dvd_left ⟨k,hk⟩
  have hk2 : ¬ 2 ∣ k := by
    rintro ⟨s,hs⟩
    have H := sf 2 (show 2*2 ∣ d from ⟨s,by rw [hk,hs]; ring⟩)
    simpa using H
  have hsum : 2 ∣ X+Y+Z := (hT.pow_right 2).dvd_of_dvd_mul_right (by
    rw [h1,hk]; exact ⟨k*X*Y*Z,by ring⟩)
  have hprod : 2 ∣ X*Y+Y*Z+Z*X := by
    obtain ⟨s,hs⟩ : 4 ∣ m+1 := by omega
    rw [hs,hk] at h2
    have H : 2 ∣ k*(X*Y+Y*Z+Z*X) := ⟨s*T^2, by
      linarith only [show 4*(s*T^2)=2*(k*(X*Y+Y*Z+Z*X)) by linear_combination h2]⟩
    exact (Nat.prime_two.dvd_mul.mp H).resolve_left hk2
  have all_even : 2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z := by
    simp only [Nat.dvd_iff_mod_eq_zero] at hsum hprod ⊢
    rcases Nat.mod_two_eq_zero_or_one X with H|H <;>
      rcases Nat.mod_two_eq_zero_or_one Y with I|I <;>
      rcases Nat.mod_two_eq_zero_or_one Z with J|J <;>
      simp [Nat.add_mod,Nat.mul_mod,H,I,J] at *
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩ := all_even
  have H8 : Nat.Coprime 8 (T^2) := (hT.pow_left 3).pow_right 2
  have : 8 ∣ m+1 := H8.dvd_of_dvd_mul_right (by
    rw [h2,hk,hi,hj,hl]; exact ⟨k*(i*j+j*l+l*i),by ring⟩)
  omega

private lemma obstruct {m d : ℕ} {u v w : ℚ} (hm : m%4=3) (sf : Squarefree d)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (h1 : u+v+w = d*u*v*w) (h2 : (m:ℚ)+1=d*(u*v+v*w+w*u)) : False := by
  have hnorm : (1+d*u^2)*(1+d*v^2)*(1+d*w^2)=(m:ℚ)^2 := by
    linear_combination (d:ℚ)*(u+v+w-d*u*v*w)*h1 - ((m:ℚ)-1+d*(u*v+v*w+w*u))*h2
  obtain ⟨x,a,ha,hx,rfl⟩ := reduced_frac hu
  obtain ⟨y,b,hb,hy,rfl⟩ := reduced_frac hv
  obtain ⟨z,c,hc,hz,rfl⟩ := reduced_frac hw
  have hcop := denominator_coprime sf ha hb hc hx hy hz hnorm
  let T := a*b*c
  let X := x*b*c
  let Y := y*a*c
  let Z := z*a*b
  have H1 : (X+Y+Z)*T^2=d*X*Y*Z := by
    dsimp [T,X,Y,Z]; field_simp at h1
    exact_mod_cast (show ((x:ℚ)*b*c+y*a*c+z*a*b)*((a:ℚ)*b*c)^2 = d*(x*b*c)*(y*a*c)*(z*a*b) by
      linear_combination ((a:ℚ)*b*c)^2*h1)
  have H2 : (m+1)*T^2=d*(X*Y+Y*Z+Z*X) := by
    dsimp [T,X,Y,Z]; field_simp at h2
    exact_mod_cast (show ((m:ℚ)+1)*((a:ℚ)*b*c)^2 = d*((x*b*c)*(y*a*c)+(y*a*c)*(z*a*b)+(z*a*b)*(x*b*c)) by
      first | linear_combination ((a:ℚ)*b*c)*h2 | linear_combination h2)
  have hd : d ∣ m+1 := (hcop.pow_right 2).dvd_of_dvd_mul_right (H2 ▸ dvd_mul_right ..)
  have hJ := reciprocity_obstruction hm hd sf (fun h => even_case hm h sf hcop H1 H2)
  obtain ⟨p,hp,hpm,hjp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have eqn : (a^2+d*x^2)*(b^2+d*y^2)*(c^2+d*z^2)=m^2*(a*b*c)^2 := by
    exact_mod_cast (show ((a:ℚ)^2+d*(x:ℚ)^2)*((b:ℚ)^2+d*(y:ℚ)^2)*((c:ℚ)^2+d*(z:ℚ)^2)=(m:ℚ)^2*((a:ℚ)*b*c)^2 by
      field_simp at hnorm; linear_combination hnorm)
  have H := dvd_mul_of_dvd_left (dvd_pow hpm (by decide : 2 ≠ 0)) ((a*b*c)^2)
  rw [← eqn] at H
  simp only [hp.dvd_mul,inert_factor hp hjp hx,inert_factor hp hjp hy,inert_factor hp hjp hz,or_self] at H

private lemma scale_obstruction {m A B C : ℕ} (hm : m%4=3) (ha : 0<A) (hb : 0<B) (hc : 0<C)
    (he : (m+1)*(A*B*C)=(A+B+C)*(A*B+B*C+C*A)) : False := by
  let P := A*B*C
  let S := A+B+C
  have hp : 0<P := by dsimp [P]; positivity
  have hs : 0<S := by dsimp [S]; positivity
  obtain ⟨d,k,hd,hk,heq,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hp hs)
  let f : ℚ := (k:ℚ)/P
  have hf : 0<f := by dsimp [f]; positivity
  have H : (d:ℚ)*f^2*P=S := by
    dsimp [f]; field_simp
    have H : (k:ℚ)^2*d=(P:ℚ)*S := by exact_mod_cast heq
    linear_combination H
  have H' : (d:ℚ)*f^2*((A:ℚ)*B*C) = A+B+C := by exact_mod_cast H
  have HE : ((m:ℚ)+1)*(A*B*C)=(A+B+C)*(A*B+B*C+C*A) := by exact_mod_cast he
  apply obstruct (u:=f*A) (v:=f*B) (w:=f*C) hm sf (by positivity) (by positivity) (by positivity)
  · linear_combination -f*H'
  · apply mul_right_cancel₀ (show (A:ℚ)*B*C ≠ 0 by positivity)
    linear_combination HE - (A*B+B*C+C*A)*H'

theorem OMA.solution : OMA.R_mo_278747_R1.H1 := by
  rintro n ⟨k,hk⟩ ⟨_,a,b,c,ha,hb,hc,he⟩
  apply scale_obstruction (m:=2*n+5) (A:=a+b) (B:=b+c) (C:=a+c) (by omega) (by omega) (by omega) (by omega)
  field_simp at he
  exact_mod_cast (show ((2*(n:ℚ)+5)+1)*(((a:ℚ)+b)*(b+c)*(a+c)) =
    ((a:ℚ)+b+(b+c)+(a+c))*((a+b)*(b+c)+(b+c)*(a+c)+(a+c)*(a+b)) by
    linear_combination -2*he)
