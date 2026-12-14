import OMAReductions.R_OeisA280831_conjecture_R1

-- Reduction OeisA280831.conjecture.R1.H2.R3 of step OeisA280831.conjecture.R1.H2
-- Credit: @Ethant35

/-!
# Sun's 1680 conjecture: an exact circle reduction and a uniform counting theorem

The identity a(a+x²)=420y³z with r=x²+2a lets us split the two factors as
d*u and Q*v where d*Q=420y³ and u*v=z. Use the smaller of u,v as m. If
m=1 we get the one_cofactor test, which covers every witness with prime z.
This shortcut fails at 1239 (no_one_at_1239). When m≥2, completing the
square gives an integral circle problem with m≤n^(1/4). The equivalence
is proved in circle_iff.

The same splitting gives an unconditional bound for each y. Compare x with
the least root in its fibre and group the differences by their gcd with Q.
Within each group the spacing is at least floor(sqrt Q). Thus fixed_y_cover
gives at most 36*B⁷*tau(420y³)² distinct inputs up to B⁸. A second moment
estimate and the earlier local constructions then show that in every
compatible progression there are arbitrarily large genuinely represented n
for which every representation needs y > n^(s/(8s+32)), for any fixed s.
Theorem joint_escape simultaneously excludes any given finite ray catalogue.

For the reduction, transport a chosen root through Gauss reduction at
determinant 46 and use quadratic reciprocity to detect the desired form
(from46). Retain the earlier tests at 3 and 22 and the twelve explicit rays.
Verify all 16384 inputs congruent to 7 modulo 8 below 131072 by explicit
certificates. Two circle problems remain, for primes and squarefree composites.

The earlier reductions by @MrSeizy and @nixhound are credited at the points
of use below. The squarefree descent also follows @ivillar and @amurthy04.
-/

namespace OMA.R_OeisA280831_conjecture_R1_H2_R3

open OeisA280831 Finset Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L404-L414 (via LTS Wiki)
lemma sun_three_squares_mod_eight (a b c : ℕ) : (a^2+b^2+c^2)%8 ≠ 7 := by
  have sq (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
    have h := Nat.mod_lt x (by decide : 0<8)
    have h' := (Nat.mod_modEq x 8).pow 2
    change (x%8)^2%8=x^2%8 at h'
    rw [← h']
    interval_cases x%8 <;> decide
  have ha := sq a
  have hb := sq b
  have hc := sq c
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L416-L435 (via LTS Wiki)
lemma sun_seven_witness_positive {n x y z w : ℕ} (hn : n%8=7)
    (hs : x^2+y^2+z^2+w^2=n) : 0<x ∧ 0<y ∧ 0<z ∧ 0<w := by
  have h (a b c : ℕ) : a^2+b^2+c^2 ≠ n := by
    intro eq
    exact sun_three_squares_mod_eight a b c (eq ▸ hn)
  constructor
  · by_contra! h0
    simp [show x=0 by omega] at hs
    exact h y z w hs
  constructor
  · by_contra! h0
    simp [show y=0 by omega] at hs
    exact h x z w hs
  constructor
  · by_contra! h0
    simp [show z=0 by omega] at hs
    exact h x y w hs
  · by_contra! h0
    simp [show w=0 by omega] at hs
    exact h x y z hs

/-- Move the part of M dividing a out of a product a*b, including when
a and b are not coprime. -/
lemma quotient_dvd {a b M : ℕ} (hM : 0 < M) (h : M ∣ a*b) :
    M / a.gcd M ∣ b := by
  let d := a.gcd M
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a hM
  have h1 : d ∣ a := Nat.gcd_dvd_left _ _
  have h2 : d ∣ M := Nat.gcd_dvd_right _ _
  have hc : (a/d).Coprime (M/d) := Nat.coprime_div_gcd_div_gcd hd
  apply hc.symm.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hd
  rw [Nat.mul_div_cancel' h2,← mul_assoc,Nat.mul_div_cancel' h1]
  exact h

lemma split_product {a b M z : ℕ} (hM : 0 < M) (h : a*b=M*z) :
    ∃ d Q u v : ℕ, d*Q=M ∧ a=d*u ∧ b=Q*v ∧ u*v=z := by
  let d := a.gcd M
  let Q := M/d
  have hd : d ∣ M := Nat.gcd_dvd_right _ _
  have he : d*Q=M := Nat.mul_div_cancel' hd
  obtain ⟨u,hu⟩ := (show d ∣ a from Nat.gcd_dvd_left _ _)
  obtain ⟨v,hv⟩ := quotient_dvd hM (show M ∣ a*b from ⟨z,h⟩)
  change b=Q*v at hv
  refine ⟨d,Q,u,v,he,hu,hv,Nat.eq_of_mul_eq_mul_left hM ?_⟩
  calc M*(u*v) = d*Q*(u*v) := by rw [he]
       _ = (d*u)*(Q*v) := by ring
       _ = M*z := by rw [← hu,← hv,h]

/-- The two factors differ by the original square x². -/
lemma sun_gap_iff (x y z : ℕ) :
    IsSquare (x^4 + 1680*y^3*z) ↔ ∃ a : ℕ, a*(a+x^2)=420*y^3*z := by
  constructor
  · rintro ⟨r,hr⟩
    have hr' : x^2 ≤ r := by
      by_contra! h
      have h' := Nat.mul_self_lt_mul_self h
      nlinarith [Nat.zero_le (1680*y^3*z)]
    have hp : r % 2 = x^2 % 2 := by
      have h : (x^2)^2 + 2*(840*y^3*z) = r^2 := by nlinarith
      have he := congrArg (· % 2) h
      rw [Nat.add_mul_mod_self_left, Nat.pow_mod, Nat.pow_mod r] at he
      have h1 := Nat.mod_lt (x^2) (by decide : 0 < 2)
      have h2 := Nat.mod_lt r (by decide : 0 < 2)
      rcases (show r%2=0 ∨ r%2=1 by omega) with hr2|hr2 <;>
        rcases (show x^2%2=0 ∨ x^2%2=1 by omega) with hx2|hx2 <;>
        simp [hr2,hx2] at he ⊢
    obtain ⟨a,ha⟩ : ∃ a : ℕ, r=x^2+2*a := ⟨(r-x^2)/2,by omega⟩
    refine ⟨a,?_⟩
    rw [ha] at hr
    nlinarith
  · rintro ⟨a,ha⟩
    refine ⟨x^2+2*a,?_⟩
    nlinarith

/-- An exact integer parametrisation. Neither a primitive-triple assumption
nor a bound on any denominator is imposed. -/
lemma sun_split_iff (x y z : ℕ) (hy : 0<y) :
    IsSquare (x^4 + 1680*y^3*z) ↔ ∃ d Q u v : ℕ,
      d*Q = 420*y^3 ∧ u*v=z ∧ d*u+x^2=Q*v := by
  rw [sun_gap_iff]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨d,Q,u,v,he,hu,hv,hz⟩ :=
      split_product (by positivity : 0 < 420*y^3) ha
    exact ⟨d,Q,u,v,he,hz,by rw [← hu,hv]⟩
  · rintro ⟨d,Q,u,v,he,rfl,hx⟩
    refine ⟨d*u,?_⟩
    rw [hx,← he]
    ring

/-- Split by the smaller cofactor. On each side m² ≤ z, so m ≤ B²
for numbers n ≤ B⁸. -/
lemma sun_branches {x y z : ℕ} (hy : 0<y) (hz : 0<z)
    (hs : IsSquare (x^4 + 1680*y^3*z)) :
    ∃ d Q m t : ℕ, d*Q=420*y^3 ∧ 0 < m ∧ m ≤ t ∧ m*t=z ∧
      (x^2+d*m=Q*t ∨ x^2+Q*t=d*m) := by
  obtain ⟨d,Q,u,v,he,hu,hv⟩ := (sun_split_iff x y z hy).mp hs
  have hp : 0 < u*v := hu.symm ▸ hz
  rcases le_total u v with h|h
  · exact ⟨d,Q,u,v,he,Nat.pos_of_mul_pos_right hp,h,hu,Or.inl (by rw [add_comm,hv])⟩
  · exact ⟨Q,d,v,u,by rw [mul_comm,he],Nat.pos_of_mul_pos_left hp,h,
      by rw [mul_comm,hu],Or.inr (by rw [add_comm,hv])⟩

/-- When either cofactor is 1 (in particular, whenever z is prime), the
remaining search just asks whether a distance is a square. -/
theorem one_cofactor (n y d z w : ℕ) (hy : 0 < y) (hd : d ∣ 420*y^3)
    (hs : IsSquare (Nat.dist d (420*y^3/d*z)))
    (he : n=y^2+z^2+w^2+Nat.dist d (420*y^3/d*z)) : A n := by
  obtain ⟨x,hx⟩ := hs
  rw [← pow_two] at hx
  refine ⟨x,y,z,w,by omega,(sun_split_iff x y z hy).mpr ?_⟩
  let Q := 420*y^3/d
  change Nat.dist d (Q*z) = x^2 at hx
  rw [Nat.dist] at hx
  rcases le_total d (Q*z) with h|h
  · exact ⟨d,Q,1,z,Nat.mul_div_cancel' hd,one_mul _,by rw [mul_one]; omega⟩
  · exact ⟨Q,d,z,1,Nat.div_mul_cancel hd,mul_one _,by rw [mul_one]; omega⟩

theorem prime_last_factor {n x y z w : ℕ} (h7 : n%8=7) (hz : z.Prime)
    (he : n=x^2+y^2+z^2+w^2) (hs : IsSquare (x^4+1680*y^3*z)) :
    ∃ d : ℕ, d ∣ 420*y^3 ∧ x^2 = Nat.dist d (420*y^3/d*z) := by
  have hy := (sun_seven_witness_positive h7 he.symm).2.1
  obtain ⟨d,Q,m,t,hd,hm,hmt,hz',hcase⟩ := sun_branches hy hz.pos hs
  have hm1 : m=1 := by
    rcases (Nat.dvd_prime hz).mp (show m ∣ z from ⟨t,hz'.symm⟩) with h|h
    · exact h
    · have hh := Nat.eq_of_mul_eq_mul_left hm (show m*t=m*1 by omega)
      omega
  have hp : 0 < 420*y^3 := by positivity
  have hd' : 0 < d := Nat.pos_of_mul_pos_right (hd.symm ▸ hp : 0 < d*Q)
  refine ⟨d,⟨Q,hd.symm⟩,?_⟩
  rw [← hd,Nat.mul_div_cancel_left _ hd',Nat.dist]
  subst m
  simp only [mul_one,one_mul] at hz' hcase
  subst t
  omega

/-- Completing the square in the larger cofactor produces an integral
circle with specified progressions in the two coordinates. -/
lemma circle_to_witness {n y d m t w : ℕ} (hy : 0 < y)
    (hd : d ∣ 420*y^3) (hm : 0 < m) (e : ℤ) (he : e=1 ∨ e= -1)
    (hs : IsSquare (e*(((420*y^3/d:ℕ):ℤ)*t-(d:ℤ)*m)))
    (hc : (2*(m:ℤ)^2*t+e*((420*y^3/d:ℕ):ℤ))^2+(2*(m:ℤ)*w)^2 =
      ((420*y^3/d:ℕ):ℤ)^2+4*(m:ℤ)^2*((n:ℤ)-y^2+e*d*m)) : A n := by
  let Q := 420*y^3/d
  obtain ⟨x,hx⟩ := hs
  change e*((Q:ℤ)*t-d*m)=x*x at hx
  have he2 : e^2=1 := by rcases he with rfl|rfl <;> norm_num
  have hn : (n:ℤ)=x^2+(y:ℤ)^2+((m:ℤ)*t)^2+(w:ℤ)^2 := by
    apply mul_left_cancel₀ (show 4*(m:ℤ)^2≠0 by positivity)
    change (2*(m:ℤ)^2*t+e*Q)^2+(2*(m:ℤ)*w)^2 =
      (Q:ℤ)^2+4*(m:ℤ)^2*((n:ℤ)-y^2+e*d*m) at hc
    linear_combination -hc + (Q:ℤ)^2*he2 + 4*(m:ℤ)^2*hx
  refine ⟨x.natAbs,y,m*t,w,?_,(sun_split_iff _ _ _ hy).mpr ?_⟩
  · exact_mod_cast (show (n:ℤ)=(x.natAbs:ℤ)^2+(y:ℤ)^2+((m:ℤ)*t)^2+(w:ℤ)^2 by
      simpa only [Int.natAbs_pow_two] using hn)
  · rcases he with rfl|rfl
    · refine ⟨d,Q,m,t,Nat.mul_div_cancel' hd,rfl,?_⟩
      exact_mod_cast (show (d:ℤ)*m+(x.natAbs:ℤ)^2=(Q:ℤ)*t by
        rw [Int.natAbs_pow_two]; linear_combination -hx)
    · refine ⟨Q,d,t,m,Nat.div_mul_cancel hd,mul_comm _ _,?_⟩
      exact_mod_cast (show (Q:ℤ)*t+(x.natAbs:ℤ)^2=(d:ℤ)*m by
        rw [Int.natAbs_pow_two]; linear_combination -hx)

/-- The bounded circle problem is exact after the one-cofactor family is
removed. In particular none of the residual hypotheses asks for a
stronger representation than the original conjecture. -/
theorem circle_iff {n : ℕ} (h7 : n%8=7) (h1 : ¬ ∃ y d z w : ℕ, 0 < y ∧ d ∣ 420*y^3 ∧
      IsSquare (Nat.dist d (420*y^3/d*z)) ∧
      n=y^2+z^2+w^2+Nat.dist d (420*y^3/d*z)) :
    A n ↔ ∃ y d m t w : ℕ, 0 < y ∧ y ≤ n.sqrt ∧ d ∣ 420*y^3 ∧
      2 ≤ m ∧ m ≤ n.sqrt.sqrt ∧ m ≤ t ∧ m*t ≤ n.sqrt ∧ w ≤ n.sqrt ∧
      ∃ e : ℤ, (e=1 ∨ e= -1) ∧
        let Q : ℤ := ((420*y^3/d:ℕ):ℤ)
        IsSquare (e*(Q*t-(d:ℤ)*m)) ∧
        (2*(m:ℤ)^2*t+e*Q)^2+(2*(m:ℤ)*w)^2 =
          Q^2+4*(m:ℤ)^2*((n:ℤ)-y^2+e*d*m) := by
  constructor
  · rintro ⟨x,y,z,w,he,hs⟩
    obtain ⟨_,hy,hz,_⟩ := sun_seven_witness_positive h7 he.symm
    obtain ⟨d,Q,m,t,hd,hm,hmt,hprod,hcases⟩ := sun_branches hy hz hs
    have hp : 0 < 420*y^3 := by positivity
    have hd' : 0 < d := Nat.pos_of_mul_pos_right (hd.symm ▸ hp : 0 < d*Q)
    have hQ : 420*y^3/d=Q := by rw [← hd,Nat.mul_div_cancel_left _ hd']
    have hm2 : 2 ≤ m := by
      by_contra! hh
      have hm' : m=1 := by omega
      subst m
      simp only [mul_one,one_mul] at hcases hprod
      subst t
      have hdif : Nat.dist d (420*y^3/d*z) = x^2 := by rw [hQ,Nat.dist]; omega
      exact h1 ⟨y,d,z,w,hy,⟨Q,hd.symm⟩,by rw [hdif]; exact ⟨x,pow_two x⟩,by rw [hdif,he]; ring⟩
    have hy' : y ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hw' : w ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have ht' : m*t ≤ n.sqrt := hprod.le.trans (Nat.le_sqrt'.mpr (by omega))
    have hm' : m ≤ n.sqrt.sqrt := Nat.le_sqrt'.mpr
      (by rw [pow_two]; exact (Nat.mul_le_mul_left m hmt).trans ht')
    refine ⟨y,d,m,t,w,hy,hy',⟨Q,hd.symm⟩,hm2,hm',hmt,ht',hw',?_⟩
    rw [hQ]
    have hn : (n:ℤ)=(x:ℤ)^2+y^2+((m:ℤ)*t)^2+w^2 := by
      exact_mod_cast (show n=x^2+y^2+(m*t)^2+w^2 by rw [hprod,he])
    rcases hcases with h|h
    · have hh : (x:ℤ)^2+(d:ℤ)*m=(Q:ℤ)*t := by exact_mod_cast h
      refine ⟨1,Or.inl rfl,⟨x,?_⟩,?_⟩
      · linear_combination -hh
      · linear_combination -4*(m:ℤ)^2*(hn+hh)
    · have hh : (x:ℤ)^2+(Q:ℤ)*t=(d:ℤ)*m := by exact_mod_cast h
      refine ⟨-1,Or.inr rfl,⟨x,?_⟩,?_⟩
      · linear_combination -hh
      · linear_combination -4*(m:ℤ)^2*(hn+hh)
  · rintro ⟨y,d,m,t,w,hy,_,hd,hm,_,_,_,_,e,he,hs,hc⟩
    exact circle_to_witness (t:=t) (w:=w) hy hd (by omega : 0 < m) e he hs hc

set_option maxHeartbeats 1200000 in
/-- The one-cofactor shortcut really can fail. At 1239 all square
witnesses avoid both divisibilities. -/
theorem no_one_at_1239 : ¬ ∃ y d z w : ℕ, 0 < y ∧ d ∣ 420*y^3 ∧
      IsSquare (Nat.dist d (420*y^3/d*z)) ∧
      1239=y^2+z^2+w^2+Nat.dist d (420*y^3/d*z) := by
  have table : ∀ i j k : Fin 36,
      let x := i.val
      let y := j.val
      let z := k.val
      let a := x^2+y^2+z^2
      let c := x^4+1680*y^3*z
      a+(1239-a).sqrt^2=1239 → c.sqrt^2=c →
        (c.sqrt+x^2)%(2*z)≠0 ∧ (c.sqrt-x^2)%(2*z)≠0 := by decide +kernel
  rintro ⟨y,d,z,w,hy,hd,⟨x,hx⟩,hn⟩
  let Q := 420*y^3/d
  have hM : d*Q=420*y^3 := Nat.mul_div_cancel' hd
  rw [← pow_two] at hx
  rw [hx] at hn
  change Nat.dist d (Q*z) = x^2 at hx
  rw [Nat.dist] at hx
  have case' : x^2+d=Q*z ∨ x^2+Q*z=d := by omega
  have hr : (d+Q*z)^2=x^4+1680*y^3*z := by
    have h : (d:ℤ)*(Q:ℤ)=420*y^3 := by exact_mod_cast hM
    rcases case' with h1|h1
    · have h2 : (x:ℤ)^2+d=(Q:ℤ)*z := by exact_mod_cast h1
      exact_mod_cast (show ((d:ℤ)+Q*z)^2=x^4+1680*y^3*z by
        linear_combination 4*(z:ℤ)*h - ((x:ℤ)^2+(Q:ℤ)*z-d)*h2)
    · have h2 : (x:ℤ)^2+(Q:ℤ)*z=d := by exact_mod_cast h1
      exact_mod_cast (show ((d:ℤ)+Q*z)^2=x^4+1680*y^3*z by
        linear_combination 4*(z:ℤ)*h - ((x:ℤ)^2+d-(Q:ℤ)*z)*h2)
  have bound (t : ℕ) (ht : t^2 ≤ 1239) : t < 36 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h := table ⟨x,bound x (by omega)⟩ ⟨y,bound y (by omega)⟩ ⟨z,bound z (by omega)⟩
  dsimp only at h
  have hw : 1239-(x^2+y^2+z^2)=w^2 := by omega
  rw [hw,Nat.sqrt_eq',← hr,Nat.sqrt_eq'] at h
  obtain ⟨h1,h2⟩ := h (by omega) rfl
  have hdv : (2*(Q*z))%(2*z)=0 := Nat.mod_eq_zero_of_dvd ⟨Q,by ring⟩
  rcases case' with hc|hc
  · exact h1 (by rw [show d+Q*z+x^2=2*(Q*z) by omega]; exact hdv)
  · exact h2 (by rw [show d+Q*z-x^2=2*(Q*z) by omega]; exact hdv)

/-- Square roots in the same gcd fibre are separated by at least sqrt Q.
This includes nonunits, even moduli and prime powers. -/
lemma residue_spacing {Q a x y : ℕ} (hq : 0 < Q) (ha : a ≤ y) (hy : y < x)
    (hx : Q ∣ x^2-a^2) (hy' : Q ∣ y^2-a^2)
    (hg : (x-a).gcd Q = (y-a).gcd Q) :
    Q.sqrt ≤ x-y := by
  have fact (z : ℕ) (hz : a ≤ z) (h : Q ∣ z^2-a^2) :
      Q/(z-a).gcd Q ∣ z+a := by
    apply quotient_dvd hq
    have he : (z-a)*(z+a) = z^2-a^2 := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hz
      rw [Nat.add_sub_cancel_left]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [he]
    exact h
  have h1 := fact x (ha.trans hy.le) hx
  have h2 := fact y ha hy'
  rw [hg] at h1
  have ha' := Nat.gcd_dvd_left (x-a) Q
  rw [hg] at ha'
  have hd : (y-a).gcd Q ∣ x-y := by
    simpa only [show x-a-(y-a)=x-y by omega] using Nat.dvd_sub ha' (Nat.gcd_dvd_left (y-a) Q)
  have he : Q/(y-a).gcd Q ∣ x-y := by
    simpa only [show x+a-(y+a)=x-y by omega] using Nat.dvd_sub h1 h2
  have hh := Nat.mul_dvd_mul hd he
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at hh
  have hbd := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hy) (Nat.sub_pos_of_lt hy)) hh
  by_contra! hlt
  have hsq := Nat.mul_self_lt_mul_self hlt
  exact hsq.not_ge ((Nat.sqrt_le Q).trans hbd)

lemma residue_inj {Q a x y : ℕ} (hq : 0 < Q) (ha : a ≤ x) (hb : a ≤ y)
    (hx : Q ∣ x^2-a^2) (hy : Q ∣ y^2-a^2)
    (hg : (x-a).gcd Q = (y-a).gcd Q)
    (he : (x-a)/Q.sqrt = (y-a)/Q.sqrt) : x=y := by
  have hp := Nat.sqrt_pos.mpr hq
  have h1 := Nat.lt_mul_div_succ (x-a) hp
  have h2 := Nat.lt_mul_div_succ (y-a) hp
  have h3 := Nat.mul_div_le (x-a) Q.sqrt
  have h4 := Nat.mul_div_le (y-a) Q.sqrt
  rw [he, Nat.mul_add,Nat.mul_one] at h1
  rw [Nat.mul_add,Nat.mul_one] at h2
  rw [he] at h3
  rcases lt_trichotomy x y with h|h|h
  · have := residue_spacing hq ha h hy hx hg.symm
    omega
  · exact h
  · have := residue_spacing hq hb h hx hy hg
    omega

/-- The possible small factors m are grouped by floor sqrt(m). Encode
the offset in that group and the bucket of x in one integer of size O(B²). -/
lemma encode_bound {Q B m x a : ℕ} (hq : 0 < Q) (hb : 0 < B)
    (hm : 0 < m) (hm' : m ≤ B^2) (h : (x-a)^2*m ≤ Q*B^4) :
    m-m.sqrt^2+(2*m.sqrt+1)*((x-a)/Q.sqrt) < 9*B^2 := by
  let s := m.sqrt
  let T := Q.sqrt
  let k := (x-a)/T
  have hs : 0 < s := Nat.sqrt_pos.mpr hm
  have hs' : s ≤ B := by
    by_contra! hh
    have h1 := Nat.sqrt_le' m
    have h2 := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
    exact h2.not_ge (h1.trans hm')
  have ht : 0 < T := Nat.sqrt_pos.mpr hq
  have hq' : Q ≤ (2*T)^2 := (Nat.lt_succ_sqrt' Q).le.trans
    (Nat.pow_le_pow_left (by change T+1 ≤ 2*T; omega) _)
  have hle : T*k ≤ x-a := Nat.mul_div_le _ _
  have hmain : (T*(s*k))^2 ≤ (T*(2*B^2))^2 := by
    calc (T*(s*k))^2 = (T*k)^2*s^2 := by ring
         _ ≤ (x-a)^2*m := Nat.mul_le_mul (Nat.pow_le_pow_left hle _) (Nat.sqrt_le' m)
         _ ≤ Q*B^4 := h
         _ ≤ (2*T)^2*B^4 := Nat.mul_le_mul_right _ hq'
         _ = (T*(2*B^2))^2 := by ring
  have hsk : s*k ≤ 2*B^2 := by
    apply Nat.le_of_mul_le_mul_left _ ht
    by_contra! hh
    exact hmain.not_gt (Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0))
  have hmk : k ≤ s*k := Nat.le_mul_of_pos_left _ hs
  change m-s^2+(2*s+1)*k < 9*B^2
  have ho : m ≤ s^2+2*s := by simpa [s,pow_two,two_mul,add_assoc] using Nat.sqrt_le_add m
  have hB : B ≤ B^2 := by nlinarith
  rw [add_mul,one_mul,mul_assoc]
  omega

lemma branch_distance {Q d B m t u x a : ℕ} (o : Bool) (hq : 0 < Q) (ha : a ≤ x)
    (ht : m*t ≤ B^4) (hu : m*u ≤ B^4)
    (hx : if o then x^2+d*m=Q*t else x^2+Q*t=d*m)
    (ha' : if o then a^2+d*m=Q*u else a^2+Q*u=d*m) :
    Q ∣ x^2-a^2 ∧ (x-a)^2*m ≤ Q*B^4 := by
  have hs := Nat.pow_le_pow_left ha 2
  have he : ∃ v : ℕ, x^2 = a^2 + Q*v ∧ m*v ≤ B^4 := by
    cases o <;> simp only [Bool.false_eq_true,if_true,if_false] at hx ha'
    · have htu : t ≤ u := Nat.le_of_mul_le_mul_left (by omega) hq
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le htu
      rw [mul_add] at ha' hu
      exact ⟨v,by omega,by omega⟩
    · have hut : u ≤ t := Nat.le_of_mul_le_mul_left (by omega) hq
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hut
      rw [mul_add] at hx ht
      exact ⟨v,by omega,by omega⟩
  obtain ⟨v,hv,hv'⟩ := he
  refine ⟨⟨v,by omega⟩,?_⟩
  have hdiff : (x-a)^2 ≤ Q*v := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_sub_cancel_left]
    nlinarith [Nat.zero_le (2*a*r)]
  calc (x-a)^2*m ≤ Q*v*m := Nat.mul_le_mul_right _ hdiff
       _ = Q*(m*v) := by ring
       _ ≤ Q*B^4 := Nat.mul_le_mul_left _ hv'

lemma decode_offset {m n i j : ℕ} (hs : m.sqrt=n.sqrt)
    (he : m-m.sqrt^2+(2*m.sqrt+1)*i = n-n.sqrt^2+(2*n.sqrt+1)*j) :
    m=n ∧ i=j := by
  have hm := Nat.sqrt_le' m
  have hn := Nat.sqrt_le' n
  have hm' : m-m.sqrt^2 < 2*m.sqrt+1 := by nlinarith [Nat.sub_add_cancel hm, Nat.lt_succ_sqrt' m]
  have hn' : n-n.sqrt^2 < 2*n.sqrt+1 := by nlinarith [Nat.sub_add_cancel hn, Nat.lt_succ_sqrt' n]
  rw [hs] at he hm hm'
  have h := congrArg (· / (2*n.sqrt+1)) he
  have hp : 0 < 2*n.sqrt+1 := by omega
  rw [Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hm',Nat.div_eq_of_lt hn'] at h
  have hij : i=j := by omega
  rw [hij] at he
  omega

/-- Uniform count in one orientation for one divisor d. -/
lemma branch_count {B Q d : ℕ} (hb : 0 < B) (hq : 0 < Q)
    (o : Bool) (S : Finset (ℕ × ℕ × ℕ))
    (hs : ∀ m t x, (m,t,x) ∈ S → 0 < m ∧ m ≤ t ∧ m*t ≤ B^4 ∧
      (if o then x^2+d*m=Q*t else x^2+Q*t=d*m)) :
    S.card ≤ 9*B^3*Q.divisors.card := by
  let F := fun m x => ∃ t, (m,t,x) ∈ S
  let a := fun m => if h : ∃ x, F m x then Nat.find h else 0
  have lower (m t x) (hx : (m,t,x) ∈ S) : a m ≤ x ∧ F m (a m) := by
    have h : ∃ y, F m y := ⟨x,t,hx⟩
    simp only [a,dif_pos h]
    exact ⟨Nat.find_min' h ⟨t,hx⟩,Nat.find_spec h⟩
  have bounds (m t x) (hx : (m,t,x) ∈ S) :
      Q ∣ x^2-(a m)^2 ∧ (x-a m)^2*m ≤ Q*B^4 := by
    obtain ⟨hl,u,hu⟩ := lower m t x hx
    obtain ⟨_,_,ht,hx'⟩ := hs _ _ _ hx
    obtain ⟨_,_,hu',ha'⟩ := hs _ _ _ hu
    exact branch_distance o hq hl ht hu' hx' ha'
  let enc := fun p : ℕ × ℕ × ℕ =>
    let m := p.1
    let x := p.2.2
    ((x-a m).gcd Q, m.sqrt, m-m.sqrt^2+(2*m.sqrt+1)*((x-a m)/Q.sqrt))
  let T := Q.divisors ×ˢ (Icc 1 B ×ˢ range (9*B^2))
  have hc : T.card = 9*B^3*Q.divisors.card := by
    simp only [T,card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range]
    ring
  rw [← hc]
  apply card_le_card_of_injOn enc
  · rintro ⟨m,t,x⟩ hx
    obtain ⟨hm,hmt,ht,_⟩ := hs m t x hx
    have hm' : m ≤ B^2 := by
      by_contra! h
      have hh := Nat.mul_self_lt_mul_self h
      nlinarith only [hh, Nat.mul_le_mul_left m hmt,ht]
    have hl : m.sqrt ≤ B := by
      by_contra! h
      exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge ((Nat.sqrt_le' m).trans hm')
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.sqrt_pos.mpr hm,hl⟩,
        mem_range.mpr (encode_bound hq hb hm hm' (bounds m t x hx).2)⟩⟩
  · rintro ⟨m,t,x⟩ hx ⟨n,u,y⟩ hy he
    simp only [enc,Prod.mk.injEq] at he
    obtain ⟨hg,hg',he⟩ := he
    obtain ⟨rfl,hk⟩ := decode_offset hg' he
    have hxy := residue_inj hq (lower _ _ _ hx).1 (lower _ _ _ hy).1
      (bounds _ _ _ hx).1 (bounds _ _ _ hy).1 hg hk
    subst y
    have ht := (hs _ _ _ hx).2.2.2
    have hu := (hs _ _ _ hy).2.2.2
    have ht' : Q*t=Q*u := by cases o <;> simp at ht hu <;> omega
    have heq := Nat.eq_of_mul_eq_mul_left hq ht'
    rw [heq]

/-- Uniform in y. The multiplier 36 allows both orientations and w=0.
Each individual fibre contributes only B⁷, compared with B⁸ possible inputs. -/
theorem fixed_y_cover (B y : ℕ) (hb : 0 < B) (hy : 0 < y) :
    ∃ T : Finset ℕ, T.card ≤ 36*B^7*(420*y^3).divisors.card^2 ∧
      ∀ n : ℕ, n ≤ B^8 → n%8=7 → ∀ x z w : ℕ,
        n=x^2+y^2+z^2+w^2 → IsSquare (x^4+1680*y^3*z) → n ∈ T := by
  let M := 420*y^3
  have hp : 0 < M := by dsimp [M]; positivity
  let U := range (B^4+1)
  let S := fun d (o : Bool) => (U ×ˢ U ×ˢ U).filter fun p =>
    let m := p.1
    let t := p.2.1
    let x := p.2.2
    0 < m ∧ m ≤ t ∧ m*t ≤ B^4 ∧
      (if o then x^2+d*m=(M/d)*t else x^2+(M/d)*t=d*m)
  let val := fun p : (ℕ × ℕ × ℕ) × ℕ =>
    p.1.2.2^2 + y^2 + (p.1.1*p.1.2.1)^2 + p.2^2
  let V := fun d o => ((S d o) ×ˢ U).image val
  let T := M.divisors.biUnion (fun d => V d true ∪ V d false)
  have hv (d : ℕ) (hd : d ∈ M.divisors) (o : Bool) :
      (V d o).card ≤ 18*B^7*M.divisors.card := by
    have hdiv := (Nat.mem_divisors.mp hd).1
    have he := Nat.mul_div_cancel' hdiv
    have hq : 0 < M/d := Nat.pos_of_mul_pos_left (he.symm ▸ hp : 0 < d*(M/d))
    have hsub : (M/d).divisors ⊆ M.divisors := by
      intro a ha
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans
        (Nat.div_dvd_of_dvd hdiv),hp.ne'⟩
    have hc : (S d o).card ≤ 9*B^3*(M/d).divisors.card :=
      branch_count (d:=d) hb hq o _ (fun _ _ _ h => (mem_filter.mp h).2)
    have hu : U.card ≤ 2*B^4 := by
      rw [show U = range (B^4+1) from rfl,card_range]
      have : 0 < B^4 := by positivity
      omega
    refine card_image_le.trans ?_
    rw [card_product]
    refine (Nat.mul_le_mul (hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub))) hu).trans_eq ?_
    ring
  refine ⟨T,?_,?_⟩
  · apply card_biUnion_le.trans
    calc (∑ d ∈ M.divisors, (V d true ∪ V d false).card)
        ≤ ∑ _ ∈ M.divisors, (18*B^7*M.divisors.card + 18*B^7*M.divisors.card) :=
          sum_le_sum (fun d hd => (card_union_le _ _).trans
            (Nat.add_le_add (hv d hd true) (hv d hd false)))
      _ = 36*B^7*M.divisors.card^2 := by rw [sum_const,smul_eq_mul]; ring
  · intro n hn h7 x z w he hs
    have hz := (sun_seven_witness_positive h7 he.symm).2.2.1
    obtain ⟨d,Q,m,t,hM,hm,hmt,hz',hcase⟩ := sun_branches hy hz hs
    change d*Q=M at hM
    have hd : d ∈ M.divisors := Nat.mem_divisors.mpr ⟨⟨Q,hM.symm⟩,hp.ne'⟩
    have hd' : 0 < d := Nat.pos_of_mul_pos_right (hM.symm ▸ hp : 0<d*Q)
    have hQ : M/d=Q := Nat.eq_of_mul_eq_mul_left hd'
      ((Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).trans hM.symm)
    have small (a : ℕ) (ha : a^2 ≤ n) : a ≤ B^4 := by
      by_contra! h
      have h' := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      rw [← pow_mul] at h'
      exact h'.not_ge (ha.trans hn)
    have hx : x ≤ B^4 := small x (by omega)
    have hw : w ≤ B^4 := small w (by omega)
    have hprod : m*t ≤ B^4 := hz'.le.trans (small z (by omega))
    have ht : t ≤ B^4 := (Nat.le_mul_of_pos_left _ hm).trans hprod
    have hu : (m,t,x) ∈ U ×ˢ U ×ˢ U := by
      simp only [U,mem_product,mem_range]
      omega
    have inside (o : Bool)
        (h : if o then x^2+d*m=Q*t else x^2+Q*t=d*m) : n ∈ V d o := by
      apply mem_image.mpr
      refine ⟨((m,t,x),w),mem_product.mpr ⟨mem_filter.mpr ⟨hu,hm,hmt,hprod,?_⟩,
        mem_range.mpr (by omega)⟩,?_⟩
      · simpa only [hQ] using h
      · dsimp [val]
        rw [hz',he]
    apply mem_biUnion.mpr
    refine ⟨d,hd,mem_union.mpr ?_⟩
    rcases hcase with h|h
    · exact Or.inl (inside true (by simpa using h))
    · exact Or.inr (inside false (by simpa using h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a357062.R1.lean#L158-L207 (via LTS Wiki)
-- Adapt the prime-factor cutoff to natural powers. The small factors need
-- only the elementary inequality e+1 ≤ k*2^(e/k).
lemma divisor_power_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, n.divisors.card^k ≤ C*n := by
  let W := fun p : ℕ => if p < 2^k then k^k else 1
  refine ⟨(k^k)^(2^k),by positivity,?_⟩
  intro n
  by_cases hn : n=0
  · simp [hn,zero_pow hk.ne']
  have local_bound (p : ℕ) (hp : p ∈ n.primeFactors) (e : ℕ) :
      (e+1)^k ≤ W p * p^e := by
    have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases h : p < 2^k
    · simp only [W,if_pos h]
      have h1 : e+1 ≤ k*(2^(e/k)) :=
        (Nat.lt_mul_div_succ e hk).trans_le (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
      calc (e+1)^k ≤ (k*2^(e/k))^k := Nat.pow_le_pow_left h1 _
           _ = k^k*2^(e/k*k) := by rw [mul_pow,pow_mul]
           _ ≤ k^k*p^e := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp' _).trans
              (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self e k)))
    · simp only [W,if_neg h,one_mul]
      calc (e+1)^k ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
           _ = (2^k)^e := by rw [← pow_mul,← pow_mul,mul_comm]
           _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  have hw : (∏ p ∈ n.primeFactors, W p) ≤ (k^k)^(2^k) := by
    have hsub : n.primeFactors.filter (fun p => p < 2^k) ⊆ range (2^k) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    unfold W
    rw [← prod_filter,prod_const]
    exact Nat.pow_le_pow_right (by positivity) (by simpa using card_le_card hsub)
  rw [Nat.card_divisors hn,← prod_pow]
  calc (∏ p ∈ n.primeFactors, (n.factorization p+1)^k)
      ≤ ∏ p ∈ n.primeFactors, W p * p^n.factorization p :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => local_bound p hp _)
    _ ≤ (k^k)^(2^k)*n := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
      exact Nat.mul_le_mul_right _ hw

/-- Uniform form of the divisor estimate at polynomial height. -/
lemma divisor_at_scale (k A : ℕ) (hk : 0 < k) (hA : 0 < A) :
    ∃ D : ℕ, 0 < D ∧ ∀ t n : ℕ, n ≤ A*t^k → n.divisors.card ≤ D*t := by
  obtain ⟨C,hC,h⟩ := divisor_power_bound k hk
  refine ⟨C*A,by positivity,?_⟩
  intro t n hn
  have hp : C*A ≤ (C*A)^k := by
    simpa using Nat.pow_le_pow_right (show 0 < C*A by positivity) (show 1 ≤ k from hk)
  by_contra! hbad
  have hl := Nat.pow_lt_pow_left hbad hk.ne'
  rw [mul_pow] at hl
  exact hl.not_ge ((h n).trans ((Nat.mul_le_mul_left C hn).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hp)))

/-- An arbitrary finite menu of positive y-values, with no requirement that
its elements be consecutive or small relative to each other. -/
theorem thin_cover (B D : ℕ) (hb : 0 < B) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, 0 < y ∧ (420*y^3).divisors.card ≤ D) :
    ∃ T : Finset ℕ, T.card ≤ Y.card*(36*B^7*D^2) ∧
      ∀ n : ℕ, n ≤ B^8 → n%8=7 → ∀ x y z w : ℕ, y ∈ Y →
        n=x^2+y^2+z^2+w^2 → IsSquare (x^4+1680*y^3*z) → n ∈ T := by
  have all (y : ℕ) (hy : y ∈ Y) := fixed_y_cover B y hb (hY y hy).1
  choose! V hv using all
  refine ⟨Y.biUnion V,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    calc (∑ y ∈ Y, (V y).card) ≤ ∑ _y ∈ Y, 36*B^7*D^2 :=
            sum_le_sum (fun y hy => (hv y hy).1.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hY y hy).2 _)))
         _ = _ := by rw [sum_const,smul_eq_mul]
  · intro n hn h7 x y z w hy he hs
    exact mem_biUnion.mpr ⟨y,hy,(hv y hy).2 n hn h7 x z w he hs⟩

/-- Each common value of two translates of the squares determines a divisor
of the shift. A difference and a sum determine both roots. -/
lemma translate_intersection {a b : ℕ} (hab : a < b) (S : Finset ℕ)
    (ha : ∀ n ∈ S, ∃ x : ℕ, n=a+x^2) (hb : ∀ n ∈ S, ∃ y : ℕ, n=b+y^2) :
    S.card ≤ (b-a).divisors.card := by
  choose! x hx using ha
  choose! y hy using hb
  have eq (n) (hn : n ∈ S) : (x n-y n)*(x n+y n) = b-a := by
    have h1 := hx n hn
    have h2 := hy n hn
    have hxy : y n ≤ x n := by
      by_contra! h
      have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      omega
    have h := Nat.sub_add_cancel hxy
    apply Nat.eq_sub_of_add_eq
    nlinarith [congrArg (fun z : ℕ => z*(x n+y n)) h]
  have hp := Nat.sub_pos_of_lt hab
  apply card_le_card_of_injOn (fun n => x n-y n)
  · intro n hn
    exact Nat.mem_divisors.mpr ⟨⟨x n+y n,(eq n hn).symm⟩,hp.ne'⟩
  · intro n hn m hm he
    change x n-y n=x m-y m at he
    have h1 := eq n hn
    have h2 := eq m hm
    have h3 : 0 < x n-y n := Nat.pos_of_mul_pos_right (h1.symm ▸ hp : 0 < (x n-y n)*(x n+y n))
    rw [← he] at h2
    have hsum := Nat.eq_of_mul_eq_mul_left h3 (h1.trans h2.symm)
    have hx' : x n = x m := by omega
    rw [hx n hn,hx m hm,hx']

/-- A second moment argument on translates. -/
lemma overlap_bound (U D : ℕ) (hu : 0 < U) (T : Finset ℕ) (V : ℕ → Finset ℕ)
    (hsub : ∀ i ∈ range U, V i ⊆ T)
    (hcard : ∀ i ∈ range U, (V i).card=U)
    (hint : ∀ i ∈ range U, ∀ j ∈ range U, i ≠ j → (V i ∩ V j).card ≤ D) :
    U^2 ≤ T.card*(D+1) := by
  let f := fun i n => if n ∈ V i then (1:ℕ) else 0
  let r := fun n => ∑ i ∈ range U, f i n
  have h1 (i) (hi : i ∈ range U) : ∑ n ∈ T, f i n = U := by
    have h : T.filter (fun n => n ∈ V i)=V i := by
      ext n
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hn => hsub i hi hn)
    unfold f
    rw [sum_boole,h,hcard i hi,Nat.cast_id]
  have htot : ∑ n ∈ T, r n=U^2 := by
    unfold r
    rw [sum_comm]
    exact (sum_congr rfl h1).trans (by simp [pow_two])
  have h2 (i) (hi : i ∈ range U) (j) (hj : j ∈ range U) :
      ∑ n ∈ T, f i n * f j n ≤ D+(if i=j then U else 0) := by
    have h : T.filter (fun n => n ∈ V i ∩ V j) = V i ∩ V j := by
      ext n
      simp only [mem_filter,mem_inter]
      exact and_iff_right_of_imp (fun hn => hsub i hi hn.1)
    have he (n : ℕ) : f i n*f j n = if n ∈ V i ∩ V j then 1 else 0 := by
      by_cases h1 : n ∈ V i <;> by_cases h2 : n ∈ V j <;> simp [f,h1,h2]
    simp_rw [he]
    rw [sum_boole,h,Nat.cast_id]
    by_cases hij : i=j
    · subst j
      simp [hcard i hi]
    · simpa [hij] using hint i hi j hj hij
  have hs : ∑ n ∈ T, r n^2 ≤ U^2*(D+1) := by
    have he (n : ℕ) : r n^2=∑ i ∈ range U, ∑ j ∈ range U, f i n*f j n := by
      simp only [r,pow_two,sum_mul,mul_sum]
      rw [sum_comm]
    simp_rw [he]
    rw [sum_comm]
    calc (∑ i ∈ range U, ∑ n ∈ T, ∑ j ∈ range U, f i n*f j n)
        ≤ ∑ _i ∈ range U, (U*D+U) := by
          apply sum_le_sum
          intro i hi
          rw [sum_comm]
          refine (sum_le_sum (h2 i hi)).trans_eq ?_
          simp [sum_add_distrib,hi]
      _ = U^2*(D+1) := by rw [sum_const,smul_eq_mul,card_range]; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s:=T) (f:=r)
  rw [htot,Nat.cast_id] at hcs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < U^2 by positivity)
  nlinarith only [hcs,Nat.mul_le_mul_left T.card hs]

/-- A second-moment supply of distinct values in a prescribed progression
inside any one positive ray. The coefficient H controls the height. -/
lemma progression_supply (D w L H : ℕ) (hd : 0 < D) (hl : 0 < L)
    (hh : D*(1+2*L)^2+(w+L)^2 ≤ H) (U E N : ℕ) (hu : 0 < U) (hn : N ≤ U)
    (hE : ∀ n : ℕ, n ≤ H*U^2 → n.divisors.card ≤ E)
    (T : Finset ℕ)
    (hc : ∀ n : ℕ, N ≤ n → n ≤ H*U^2 → n ≡ D+w^2 [MOD L] →
      (∃ a b : ℕ, n=D*a^2+b^2) → n ∈ T) :
    U^2 ≤ T.card*(E+1) := by
  let a := fun i : ℕ => 1+L*(N+i)
  let b := fun j : ℕ => w+L*j
  let c := fun i => D*(a i)^2
  let V := fun i => (range U).image (fun j => c i+(b j)^2)
  have hca (i) (hi : i ∈ range U) : c i ≤ D*(1+2*L)^2*U^2 := by
    have hai : a i ≤ (1+2*L)*U := by
      have h := Nat.mul_le_mul_left L (show N+i ≤ 2*U by have := mem_range.mp hi; omega)
      dsimp [a]
      nlinarith only [h,hu]
    dsimp [c]
    rw [mul_assoc D,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hai _)
  have hlt (i j : ℕ) (hij : i < j) : c i < c j := by
    have hai : a i < a j := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left hij N) hl) _
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hai (by decide : 2 ≠ 0)) hd
  have ht (i) (n) (hn' : n ∈ V i) : ∃ x : ℕ, n=c i+x^2 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn'
    exact ⟨b j,rfl⟩
  have hdiff (i) (_hi : i ∈ range U) (j) (hj : j ∈ range U) (hij : i < j) :
      (V i ∩ V j).card ≤ E := by
    apply le_trans (translate_intersection (hlt i j hij) _
      (fun n h => ht i n (mem_inter.mp h).1) (fun n h => ht j n (mem_inter.mp h).2))
    exact hE _ (((Nat.sub_le _ _).trans (hca j hj)).trans
      (Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) hh)))
  apply overlap_bound U E hu T V
  · intro i hi n h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hb : b j ≤ (w+L)*U := by
      dsimp [b]
      rw [add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hu) (Nat.mul_le_mul_left _ (mem_range.mp hj).le)
    apply hc
    · have h1 : N ≤ a i := (Nat.le_add_right N i).trans ((Nat.le_mul_of_pos_left _ hl).trans
        (Nat.le_add_left _ _))
      have h2 : a i ≤ (a i)^2 := by rw [pow_two]; exact Nat.le_mul_self _
      exact ((h1.trans h2).trans (Nat.le_mul_of_pos_left _ hd)).trans (Nat.le_add_right _ _)
    · have h2 := Nat.pow_le_pow_left hb 2
      rw [mul_pow] at h2
      exact (Nat.add_le_add (hca i hi) h2).trans
        (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hh)
    · have ha' : a i ≡ 1 [MOD L] := Nat.add_mul_mod_self_left _ _ _
      have hb' : b j ≡ w [MOD L] := Nat.add_mul_mod_self_left _ _ _
      simpa [c] using ((ha'.pow 2).mul_left D).add (hb'.pow 2)
    · exact ⟨a i,b j,rfl⟩
  · intro i hi
    have hinj : Function.Injective (fun j => c i+(b j)^2) := by
      intro j k h
      have he := Nat.add_left_cancel h
      have h1 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp he.le
      have h2 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp he.ge
      exact Nat.eq_of_mul_eq_mul_left hl (Nat.add_left_cancel (le_antisymm h1 h2))
    exact (card_image_of_injective _ hinj).trans (card_range U)
  · intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hdiff i hi j hj h
    · rw [inter_comm]
      exact hdiff j hj i hi h

set_option maxHeartbeats 1400000 in
/-- Every positive ray supports arbitrarily large values requiring a
large second coordinate in *every* representation. We can simultaneously
prescribe the original residue class of the ray. -/
theorem large_y_on_ray (d w l : ℕ) (hd : 0 < d) (hl : 0 < l) (hl8 : 8 ∣ l)
    (h7 : (d+w^2)%8=7) (s N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n ≡ d+w^2 [MOD l] ∧ (∃ a b : ℕ, n=d*a^2+b^2) ∧
      ∀ x y z b : ℕ, n=x^2+y^2+z^2+b^2 → IsSquare (x^4+1680*y^3*z) →
        n^s < y^(8*s+32) := by
  obtain ⟨H,hH,hbound⟩ : ∃ H : ℕ, 0 < H ∧ d*(1+2*l)^2+(w+l)^2 ≤ H :=
    ⟨d*(1+2*l)^2+(w+l)^2+1,by omega,by omega⟩
  let P := 8*s+32
  let L := H^s
  let K := 420*L^3+H
  have hp : 0 < P := by dsimp [P]; omega
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; omega
  obtain ⟨D,hD,hdiv⟩ := divisor_at_scale P K hp hK
  let C := L*36*H^7*D^2*(D+1)
  obtain ⟨t,htC,htN⟩ : ∃ t : ℕ, C < t ∧ N < t := ⟨C+N+1,by omega,by omega⟩
  let U := t^(4*s+16)
  let B := H*t^(s+4)
  have ht : 0 < t := by omega
  have hu : 0 < U := Nat.pow_pos ht
  have hb : 0 < B := Nat.mul_pos hH (Nat.pow_pos ht)
  have hnU : N ≤ U := by
    have hh : t ≤ U := by
      simpa [U] using Nat.pow_le_pow_right ht (show 1 ≤ 4*s+16 by omega)
    exact htN.le.trans hh
  have he : U^2=t^P := by
    dsimp [U,P]
    rw [← pow_mul]
    ring
  have hheight : H*U^2 ≤ B^8 := by
    rw [he]
    dsimp [B,P]
    rw [mul_pow,← pow_mul,show (s+4)*8=8*s+32 by ring]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hH (show 1 ≤ 8 by decide))
  let Y := Icc 1 (L*t^s)
  have hY (y) (hy : y ∈ Y) : 0 < y ∧ (420*y^3).divisors.card ≤ D*t := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hy
    refine ⟨h1,hdiv t _ ?_⟩
    calc 420*y^3 ≤ 420*(L*t^s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
         _ = 420*L^3*t^(s*3) := by rw [mul_pow,← pow_mul t,mul_assoc]
         _ ≤ K*t^P := Nat.mul_le_mul (by dsimp [K]; omega)
           (Nat.pow_le_pow_right ht (by dsimp [P]; omega))
  obtain ⟨T,hT,hcov⟩ := thin_cover B (D*t) hb Y hY
  have hsmall : T.card*(D*t+1) < U^2 := by
    have hY' : Y.card = L*t^s := by simp [Y]
    rw [hY'] at hT
    calc T.card*(D*t+1) ≤ L*t^s*(36*B^7*(D*t)^2)*((D+1)*t) :=
           Nat.mul_le_mul hT (by nlinarith)
         _ = C*t^(8*s+31) := by dsimp [B,C]; ring
         _ < t*t^(8*s+31) := Nat.mul_lt_mul_of_pos_right htC (Nat.pow_pos ht)
         _ = U^2 := by rw [he]; dsimp [P]; ring
  have hD' (n : ℕ) (hn : n ≤ H*U^2) : n.divisors.card ≤ D*t := by
    apply hdiv
    rw [← he]
    exact hn.trans (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
  have hout : ∃ n : ℕ, N ≤ n ∧ n ≤ H*U^2 ∧ n ≡ d+w^2 [MOD l] ∧
      (∃ a b : ℕ, n=d*a^2+b^2) ∧ n ∉ T := by
    by_contra! h
    apply hsmall.not_ge
    apply progression_supply d w l H hd hl hbound U (D*t) N hu hnU hD' T
    exact h
  obtain ⟨n,hN,hn,hr,hab,hnt⟩ := hout
  have hn7 : n%8=7 := (show n%8 = (d+w^2)%8 from hr.of_dvd hl8).trans h7
  refine ⟨n,hN,hr,hab,?_⟩
  intro x y z w hsum hsq
  by_contra! h
  have hy := (sun_seven_witness_positive hn7 hsum.symm).2.1
  have hy' : y ≤ L*t^s := by
    apply (Nat.pow_le_pow_iff_left hp.ne').mp
    calc y^P ≤ n^s := h
         _ ≤ (H*U^2)^s := Nat.pow_le_pow_left hn _
         _ = L*(t^s)^P := by rw [he,mul_pow,← pow_mul,← pow_mul,mul_comm P]
         _ ≤ (L*t^s)^P := by
           rw [mul_pow]
           exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hL (show 1 ≤ P from hp))
  exact hnt (hcov n (hn.trans hheight) hn7 x y z w (mem_Icc.mpr ⟨hy,hy'⟩) hsum hsq)

namespace LocalSupply
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L117-L123 (via LTS Wiki)
private theorem residue_neg_one {p m : ℕ} (hm : 0 < m) (h : m ∣ p+1) :
    p % m = m-1 := by
  have ha : p+1 ≡ (m-1)+1 [MOD m] := by
    rw [Nat.sub_add_cancel hm]
    exact (Nat.modEq_zero_iff_dvd.mpr h).trans Nat.modulus_modEq_zero.symm
  have hb := Nat.ModEq.add_right_cancel' 1 ha
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (show m-1 < m by omega)] using hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L125-L144 (via LTS Wiki)
private theorem inert {D p : ℕ} (hD : 0 < D) (h4 : p % 4 = 3)
    (h : 4*D ∣ p+1) : jacobiSym (-(D:ℤ)) p = -1 := by
  have hodd : Odd p := by exact Nat.odd_iff.mpr (by omega)
  let b := 4*D-1
  have h4D : 4*(D:ℤ) = (b:ℤ)+1 := by
    exact_mod_cast (show 4*D=b+1 by dsimp [b]; omega)
  have hfour : jacobiSym 4 b = 1 := by
    change jacobiSym ((2:ℤ)^2) b = 1
    apply jacobiSym.sq_one'
    change Nat.gcd 2 b = 1
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    dsimp [b]
    omega
  have hj : jacobiSym (4*(D:ℤ)) b = 1 := by
    rw [jacobiSym.mod_left' (a₂ := 1) (by rw [h4D]; simp)]
    exact jacobiSym.one_left _
  rw [jacobiSym.mul_left, hfour, one_mul] at hj
  rw [jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four h4,
    jacobiSym.mod_right' D hodd, residue_neg_one (by omega) h, hj]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L146-L158 (via LTS Wiki)
private theorem prime_square_dvd {p D w t : ℕ} (hp : p.Prime)
    (hD : D = 0 ∨ jacobiSym (-(D:ℤ)) p = -1)
    (h : p ∣ w^2 + D*t^2) : p^2 ∣ w^2 + D*t^2 := by
  rcases hD with rfl | hD
  · simp only [zero_mul, add_zero] at h ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2
  have : Fact p.Prime := ⟨hp⟩
  have hi : (p:ℤ) ∣ (w:ℤ)^2 - (-(D:ℤ))*(t:ℤ)^2 := by
    simp only [neg_mul, sub_neg_eq_add]
    exact_mod_cast h
  obtain ⟨hw, ht⟩ := jacobiSym.prime_dvd_of_eq_neg_one hD hi
  exact dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mp hw) 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mp ht) 2) D)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L162-L200 (via LTS Wiki)
theorem finite_ray_progression (S : Finset ℕ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p % 8 = 7 ∧ ∀ k : ℕ,
      (p*(1+8*p*k)) % 8 = 7 ∧
        ∀ D ∈ S, ∀ w t : ℕ, p*(1+8*p*k) ≠ w^2 + D*t^2 := by
  let F := (S.sup id).factorial
  let M := 8*F
  have hF : 0 < F := Nat.factorial_pos _
  have hM : 0 < M := by dsimp [M]; omega
  have hcop : (M-1).Coprime M := (Nat.coprime_self_sub_left hM).mpr (by simp)
  obtain ⟨p,hB,hp,hres⟩ := Nat.forall_exists_prime_gt_and_modEq B hM.ne' hcop
  have hMp : M ∣ p+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hh := hres.add_right 1
    rw [Nat.sub_add_cancel hM] at hh
    exact hh.trans Nat.modulus_modEq_zero
  have h8 : 8 ∣ p+1 := (dvd_mul_right 8 F).trans hMp
  have hp8 : p % 8 = 7 := residue_neg_one (by decide) h8
  have hp4 : p % 4 = 3 := by omega
  refine ⟨p, hB, hp, hp8, ?_⟩
  intro k
  constructor
  · simp [Nat.mul_mod, Nat.add_mod, hp8]
  intro D hDS w t heq
  have hinert : D = 0 ∨ jacobiSym (-(D:ℤ)) p = -1 := by
    rcases Nat.eq_zero_or_pos D with hz | hpos
    · exact Or.inl hz
    right
    apply inert hpos hp4
    have hdF : D ∣ F := Nat.dvd_factorial hpos (Finset.le_sup (f:=id) hDS)
    apply Dvd.dvd.trans _ hMp
    change 4*D ∣ 8*F
    exact Nat.mul_dvd_mul (by decide) hdF
  have hdiv : p ∣ w^2+D*t^2 := heq ▸ dvd_mul_right p _
  have hpow := prime_square_dvd hp hinert hdiv
  rw [← heq, pow_two] at hpow
  have hbad : p ∣ 1+8*p*k := (Nat.dvd_of_mul_dvd_mul_left hp.pos hpow)
  have hL : p ∣ 8*p*k := dvd_mul_of_dvd_left (dvd_mul_left p 8) k
  have := (Nat.dvd_add_iff_left hL).mpr hbad
  exact hp.not_dvd_one this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L212-L229 (via LTS Wiki)
theorem odd_prime_power_square_lift {p : ℕ} (hp : p.Prime) (odd : Odd p) {t : ℤ}
    (root : t ≡ 1 [ZMOD (p:ℤ)]) (e : ℕ) :
    ∃ z : ℤ, z ≡ 1 [ZMOD (p:ℤ)] ∧ z^2 ≡ t [ZMOD ((p:ℤ)^e)] := by
  have ph : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have dt : (p:ℤ) ∣ t-1 := Int.modEq_iff_dvd.mp root.symm
  have unit : ¬ (p:ℤ) ∣ t := fun h => ph.not_dvd_one ((dvd_iff_dvd_of_dvd_sub dt).mp h)
  have high : (p:ℤ)^e ∣ t^(p^e)-1 := by
    rw [pow_dvd_iff_le_emultiplicity]
    have val := emultiplicity_pow_prime_pow_sub_pow_prime_pow ph odd dt unit e
    simp only [one_pow] at val
    rw [val]
    exact le_add_self
  have lifted : 1 ≡ t^(p^e) [ZMOD ((p:ℤ)^e)] := Int.modEq_iff_dvd.mpr high
  obtain ⟨h,hh⟩ := (show Odd (p^e) from odd.pow)
  refine ⟨t^(h+1),by simpa using root.pow (h+1),?_⟩
  calc
    (t^(h+1))^2 = t^(p^e)*t := by rw [←pow_mul,←pow_succ]; congr 1; omega
    _ ≡ t [ZMOD ((p:ℤ)^e)] := by simpa using lifted.symm.mul_right t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L231-L251 (via LTS Wiki)
theorem odd_prime_power_three_squares (n p : ℕ) (hp : p.Prime) (odd : Odd p) :
    ∃ x z : ℕ, x≤p/2 ∧ z≤p/2 ∧ ∀ e : ℕ, ∃ w : ℕ, ¬p∣w ∧
      x^2+z^2+w^2 ≡ n [MOD p^e] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,z,hx,hz,rep⟩ := Nat.sq_add_sq_zmodEq p ((n:ℤ)-1)
  let t : ℤ := n-((x:ℤ)^2+(z:ℤ)^2)
  have root : t ≡ 1 [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd] at rep ⊢
    simpa [t,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using (dvd_neg.mpr rep)
  refine ⟨x,z,hx,hz,?_⟩
  intro e
  obtain ⟨w,unit,w2⟩ := odd_prime_power_square_lift hp odd root e
  refine ⟨w.natAbs,?_,?_⟩
  · intro div
    have dw : (p:ℤ) ∣ w := by simpa using (Int.natCast_dvd_natCast.mpr div)
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (unit.dvd_iff.mp dw)
  · rw [← Int.natCast_modEq_iff]
    push_cast
    rw [sq_abs]
    have eq : (x:ℤ)^2+(z:ℤ)^2+t=n := by dsimp [t]; ring
    exact eq ▸ w2.add_left ((x:ℤ)^2+(z:ℤ)^2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L255-L270 (via LTS Wiki)
lemma sun_dyadic_root_step {n B t : ℕ} (ht : Odd t) (h : 3*t^2+4 ≡ n [MOD 8*B]) :
    ∃ v : ℕ, Odd v ∧ 3*v^2+4 ≡ n [MOD 16*B] := by
  obtain ⟨d,hd⟩ := h.dvd
  push_cast at hd
  rcases Int.even_or_odd' d with ⟨q,hq|hq⟩
  · refine ⟨t,ht,Nat.modEq_iff_dvd.mpr ⟨q,?_⟩⟩
    push_cast
    rw [hq] at hd
    linear_combination hd
  · obtain ⟨u,hu⟩ := ht
    have ov : Odd (t+4*B) := ⟨u+2*B,by omega⟩
    refine ⟨t+4*B,ov,Nat.modEq_iff_dvd.mpr ⟨q-1-3*(u:ℤ)-3*(B:ℤ),?_⟩⟩
    rw [hq,hu] at hd
    rw [hu]
    push_cast at hd ⊢
    linear_combination hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L274-L283 (via LTS Wiki)
lemma sun_dyadic_root (n : ℕ) (hn : n%8=7) (e : ℕ) :
    ∃ t : ℕ, Odd t ∧ 3*t^2+4 ≡ n [MOD 2^e] := by
  have lift (j : ℕ) : ∃ t : ℕ, Odd t ∧ 3*t^2+4 ≡ n [MOD 8*2^j] := by
    induction j with
    | zero => exact ⟨1,by decide,show 3*1^2+4 ≡ n [MOD 8*2^0] from hn.symm⟩
    | succ j ih =>
      obtain ⟨t,ht,h⟩ := ih
      simpa only [pow_succ,show 8*(2^j*2)=16*2^j by ring] using sun_dyadic_root_step ht h
  obtain ⟨t,ht,h⟩ := lift e
  exact ⟨t,ht,h.of_dvd (dvd_mul_left ..)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L291-L295 (via LTS Wiki)
lemma sun_unit_inverse {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) :
    ∃ b : ℕ, a*b ≡ 1 [MOD m] := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hm).ne'
  use a^k
  simpa only [hk, pow_succ'] using Nat.ModEq.pow_totient ha

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L297-L303 (via LTS Wiki)
lemma sun_parameter_transport {m x y s w X Y S W : ℕ}
    (hx : X ≡ x [MOD m]) (hy : Y ≡ y [MOD m]) (hs : S ≡ s [MOD m])
    (hw : W ≡ w [MOD m]) :
    X^2+Y^2+(S*X^2+420*Y^3*S^2)^2+W^2 ≡
      x^2+y^2+(s*x^2+420*y^3*s^2)^2+w^2 [MOD m] := by
  have hz := (hs.mul (hx.pow 2)).add (((hy.pow 3).mul_left 420).mul (hs.pow 2))
  exact (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).add (hw.pow 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L305-L357 (via LTS Wiki)
theorem sun_every_modulus_exact_quartic (n : ℕ)
    (dyadic : ∀ e : ℕ, ∃ t : ℕ, Odd t ∧ 3*t^2+4 ≡ n [MOD 2^e])
    (odd_local : ∀ p : ℕ, p.Prime → Odd p → ∃ x z : ℕ, x≤p/2 ∧ z≤p/2 ∧
       ∀ e : ℕ, ∃ w : ℕ, ¬p∣w ∧ x^2+z^2+w^2 ≡ n [MOD p^e])
    (M : ℕ) (hM : 0 < M) :
    ∃ x y z w r : ℕ, x^2+y^2+z^2+w^2 ≡ n [MOD M] ∧ x^4+1680*y^3*z=r^2 := by
  let Good (m : ℕ) := ∃ x y s w : ℕ, x^2+y^2+(s*x^2+420*y^3*s^2)^2+w^2 ≡ n [MOD m]
  have atM : ∀ m : ℕ, 0 < m → Good m := by
    refine Nat.recOnPrimeCoprime (by omega) ?_ ?_
    · intro p e hp _
      by_cases two : p = 2
      · subst p
        obtain ⟨t,odd,rep⟩ := dyadic e
        have unit : (21*t).Coprime (2^e) :=
          ((show Odd (21*t) from (by decide : Odd 21).mul odd).coprime_two_right).pow_right e
        obtain ⟨s,hs⟩ := sun_unit_inverse (by positivity) unit
        have hz : s*t^2+420*t^3*s^2 ≡ t [MOD 2^e] := by
          obtain ⟨d,hd⟩ := hs.dvd
          refine Nat.modEq_iff_dvd.mpr ⟨d*(t:ℤ)*(20*t*s+1),?_⟩
          push_cast at hd ⊢
          linear_combination (t:ℤ)*(20*t*s+1)*hd
        refine ⟨t,t,s,2,?_⟩
        calc
          _ ≡ t^2+t^2+t^2+2^2 [MOD 2^e] :=
            ((hz.pow 2).add_left (t^2+t^2)).add_right _
          _ = 3*t^2+4 := by ring
          _ ≡ n [MOD 2^e] := rep
      · obtain ⟨a,z,_,_,lift⟩ := odd_local p hp (hp.odd_of_ne_two two)
        obtain ⟨x,unit,rep⟩ := lift e
        have cop : (x^2).Coprime (p^e) :=
          (((hp.coprime_iff_not_dvd.mpr unit).symm).pow_left 2).pow_right e
        obtain ⟨u,hu⟩ := sun_unit_inverse (pow_pos hp.pos _) cop
        have hz : (u*z)*x^2 ≡ z [MOD p^e] := by
          simpa only [one_mul,show x^2*u*z=(u*z)*x^2 by ring] using hu.mul_right z
        refine ⟨x,0,u*z,a,?_⟩
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_mul, add_zero]
        calc
          x^2+((u*z)*x^2)^2+a^2 ≡ x^2+z^2+a^2 [MOD p^e] :=
            ((hz.pow 2).add_left _).add_right _
          _ = a^2+z^2+x^2 := by ring
          _ ≡ n [MOD p^e] := rep
    · intro a b ha hb cop ih jh _
      obtain ⟨x,y,s,w,h⟩ := ih (by omega)
      obtain ⟨X,Y,S,W,H⟩ := jh (by omega)
      let f (u v : ℕ) := (Nat.chineseRemainder cop u v).val
      have spec (u v : ℕ) : f u v ≡ u [MOD a] ∧ f u v ≡ v [MOD b] :=
        (Nat.chineseRemainder cop u v).property
      refine ⟨f x X,f y Y,f s S,f w W,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨?_,?_⟩⟩
      · exact (sun_parameter_transport (spec x X).1 (spec y Y).1 (spec s S).1 (spec w W).1).trans h
      · exact (sun_parameter_transport (spec x X).2 (spec y Y).2 (spec s S).2 (spec w W).2).trans H
  obtain ⟨x,y,s,w,h⟩ := atM M hM
  exact ⟨x,y,s*x^2+420*y^3*s^2,w,x^2+840*y^3*s,h,by ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L750-L752 (via LTS Wiki)
theorem locally_represented (n : ℕ) (hn : n%8=7) (M : ℕ) (hM : 0<M) :
  ∃ x y z w r : ℕ, x^2+y^2+z^2+w^2 ≡ n [MOD M] ∧ x^4+1680*y^3*z=r^2 :=
  sun_every_modulus_exact_quartic n (sun_dyadic_root n hn) (odd_prime_power_three_squares n) M hM

end LocalSupply

/-- In every congruence class compatible with 7 mod 8, there are arbitrarily
large represented n all of whose representations have y > n^(s/(8*s+32)).
This conclusion does not assume the 1680 conjecture. -/
theorem large_y_progression (r M : ℕ) (hr : r%8=7) (hM : 0 < M) (s N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n ≡ r [MOD M] ∧ n%8=7 ∧ A n ∧
      ∀ x y z w : ℕ, n=x^2+y^2+z^2+w^2 → IsSquare (x^4+1680*y^3*z) →
        n^s < y^(8*s+32) := by
  have hp : 0 < 8*M := by positivity
  obtain ⟨x,y,z,w,t,hc,he⟩ := LocalSupply.locally_represented r hr (8*M) hp
  let d := x^2+y^2+z^2
  have h7 : (d+w^2)%8=7 := (show (d+w^2)%8=r%8 from hc.of_dvd (dvd_mul_right 8 M)).trans hr
  have hd : 0 < d := by
    have hy := (sun_seven_witness_positive h7 rfl).2.1
    dsimp [d]
    positivity
  obtain ⟨n,hn,hcon,⟨a,b,hrep⟩,hbig⟩ :=
    large_y_on_ray d w (8*M) hd hp (dvd_mul_right _ _) h7 s N
  have hnr := hcon.trans hc
  refine ⟨n,hn,hnr.of_dvd (dvd_mul_left _ _),?_,?_,hbig⟩
  · exact (show n%8=r%8 from hnr.of_dvd (dvd_mul_right _ _)).trans hr
  · refine ⟨a*x,a*y,a*z,b,?_,a^2*t,?_⟩
    · rw [hrep]
      dsimp [d]
      ring
    · calc (a*x)^4+1680*(a*y)^3*(a*z) = a^4*(x^4+1680*y^3*z) := by ring
           _ = a^2*t*(a^2*t) := by rw [he]; ring

/-- Simultaneous escape from every prescribed finite ray catalogue and
from the entire small-y range, on genuine solutions rather than merely
locally represented inputs. -/
theorem joint_escape (S : Finset ℕ) (s N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n%8=7 ∧ A n ∧
      (∀ d ∈ S, ∀ b a : ℕ, n ≠ b^2+d*a^2) ∧
      ∀ x y z w : ℕ, n=x^2+y^2+z^2+w^2 → IsSquare (x^4+1680*y^3*z) →
        n^s < y^(8*s+32) := by
  obtain ⟨p,hp,_,h7,hmiss⟩ := LocalSupply.finite_ray_progression S N
  obtain ⟨n,hn,he,hn7,hnA,hbig⟩ := large_y_progression p (8*p^2) h7
    (by have : 0 < p := by omega
        positivity) s p
  refine ⟨n,hp.le.trans hn,hn7,hnA,?_,hbig⟩
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hn).mp he.symm
  have hw : n=p*(1+8*p*k) := by
    calc n = p+(n-p) := (Nat.add_sub_of_le hn).symm
         _ = p*(1+8*p*k) := by rw [hk]; ring
  rw [hw]
  exact (hmiss k).2

/-- The exact two-adic sign required by the other reduced form 2X²+23Y². -/
lemma form46_sign (u v n : ℕ) (he : n=2*u^2+23*v^2) (h7 : n%8=7) :
    u%2=0 ∧ v%2=1 ∧
    (if n%16=15 then (1:ℤ) else -1) * (if v%4=3 then -1 else 1) *
      (if v%8=1 ∨ v%8=7 then 1 else -1) =
      -(if (u+v)%4=3 then -1 else 1) := by
  have table : ∀ i j : Fin 16,
      (2*i.val^2+23*j.val^2)%8=7 →
      i.val%2=0 ∧ j.val%2=1 ∧
      (if (2*i.val^2+23*j.val^2)%16=15 then (1:ℤ) else -1) *
        (if j.val%4=3 then -1 else 1) * (if j.val%8=1 ∨ j.val%8=7 then 1 else -1) =
        -(if (i.val+j.val)%4=3 then -1 else 1) := by decide +kernel
  have hmod : (2*(u%16)^2+23*(v%16)^2)%16=n%16 := by
    rw [he]
    exact (((Nat.mod_modEq u 16).pow 2).mul_left 2).add
      (((Nat.mod_modEq v 16).pow 2).mul_left 23)
  have hmod8 : (2*(u%16)^2+23*(v%16)^2)%8=7 := by omega
  have h := table ⟨u%16,Nat.mod_lt _ (by decide)⟩ ⟨v%16,Nat.mod_lt _ (by decide)⟩ hmod8
  dsimp only at h
  rw [hmod,show u%16%2=u%2 by omega,show v%16%2=v%2 by omega,
    show v%16%4=v%4 by omega,show v%16%8=v%8 by omega,
    show (u%16+v%16)%4=(u+v)%4 by omega] at h
  exact h

lemma jacobi_swap (a n : ℕ) (ha : a%2=1) (hn : n%4=3) :
    jacobiSym a n = (if a%4=3 then -1 else 1) * jacobiSym n a := by
  rw [← jacobiSym.quadratic_reciprocity_if ha (by omega : n%2=1)]
  by_cases h : a%4=3 <;> simp [h,hn]

/-- For a squarefree n represented by the nonprincipal diagonal form,
a root tied to that representation has the opposite Jacobi sign.
Reduction keeps track of this root, even if n has several prime factors. -/
lemma form46_obstruction {n u v : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    (he : n=2*u^2+23*v^2) (r : ℤ) (hr : (n:ℤ) ∣ r*v-2*u)
    (hj : jacobiSym (2+r) n = if n%16=15 then 1 else -1) : False := by
  obtain ⟨hu,hv,hsg⟩ := form46_sign u v n he h7
  have hn : n%4=3 := by omega
  have hc : u.gcd v=1 := by
    apply Nat.isUnit_iff.mp
    apply hs
    rw [he,pow_two,pow_two]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _)
      (Nat.gcd_dvd_left _ _)) _) (dvd_mul_of_dvd_right (Nat.mul_dvd_mul
        (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) _)
  have hc' : (u:ℤ).gcd v=1 := by simpa [Int.gcd] using hc
  have he' : (n:ℤ)=2*(u:ℤ)^2+23*(v:ℤ)^2 := by exact_mod_cast he
  have hleft : jacobiSym n v = if v%8=1 ∨ v%8=7 then 1 else -1 := by
    have hm : (n:ℤ) % v = (2*(u:ℤ)^2) % v := by
      rw [he',show (23:ℤ)*v^2=23*v*v by ring,Int.add_mul_emod_self_right]
    rw [jacobiSym.mod_left' hm,jacobiSym.mul_left,jacobiSym.sq_one' hc',mul_one,
      jacobiSym.at_two (Nat.odd_iff.mpr hv),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hv]
  have hright : jacobiSym n (u+v) = jacobiSym (5*v) (u+v)^2 := by
    have hm : (n:ℤ) % ((u+v:ℕ):ℤ) = (5*(v:ℤ))^2 % ((u+v:ℕ):ℤ) := by
      rw [he',Nat.cast_add,show 2*(u:ℤ)^2+23*(v:ℤ)^2 =
        (5*(v:ℤ))^2+2*(u-v : ℤ)*(u+v) by ring,Int.add_mul_emod_self_right]
    rw [jacobiSym.mod_left' hm,jacobiSym.pow_left]
  have hm : (2+r)*(v:ℤ) % n = 2*((u+v:ℕ):ℤ) % n := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    convert hr using 1
    push_cast
    ring
  have ht : jacobiSym 2 n=1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h7,show n%2=1 by omega]
  have h := jacobiSym.mod_left' hm
  rw [jacobiSym.mul_left,jacobiSym.mul_left,ht,one_mul,hj,
    jacobi_swap _ _ hv hn, jacobi_swap _ _ (by omega : (u+v)%2=1) hn,
    hleft,hright,← mul_assoc,hsg] at h
  split at h <;> nlinarith [sq_nonneg (jacobiSym (5*v) (u+v))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L15-L43 (via LTS Wiki)
-- Keep both linear congruences attached to the original root throughout.
private theorem reduce_oriented (d n r : ℤ) (hd : 0 < d)
    (a b c x y : ℤ) (ha : 0 < a) (hdet : a*c = b^2+d)
    (hrep : n = a*x^2+2*b*x*y+c*y^2)
    (u v : ℤ) (h1 : a*x+b*y+r*y=n*u) (h2 : b*x+c*y-r*x=n*v) :
    ∃ A B C X Y : ℤ, 0 < A ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧ A ≤ C ∧
      A*C = B^2+d ∧ n = A*X^2+2*B*X*Y+C*Y^2 ∧ n ∣ A*X+B*Y+r*Y := by
  let k := (b + a/2) / a
  let B := b - a*k
  let C := c - 2*b*k + a*k^2
  have hr : B = (b + a/2) % a - a/2 := by
    dsimp [B,k]
    have := Int.mul_ediv_add_emod (b+a/2) a
    omega
  have hr₀ := Int.emod_nonneg (b+a/2) (by omega : a ≠ 0)
  have hr₁ := Int.emod_lt_of_pos (b+a/2) ha
  have hB₁ : -a ≤ 2*B := by omega
  have hB₂ : 2*B ≤ a := by omega
  have hD : a*C = B^2+d := by dsimp [B,C]; linear_combination hdet
  have hC : 0 < C := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg B]
  have hN : n = a*(x+k*y)^2 + 2*B*(x+k*y)*y + C*y^2 := by
    dsimp [B,C]
    linear_combination hrep
  have hU : a*(x+k*y)+B*y+r*y=n*u := by dsimp [B]; linear_combination h1
  have hV : B*(x+k*y)+C*y-r*(x+k*y)=n*(v-k*u) := by
    dsimp [B,C]
    linear_combination h2 - k*h1
  by_cases h : a ≤ C
  · exact ⟨a,B,C,x+k*y,y,ha,hB₁,hB₂,h,hD,hN,u,hU⟩
  · exact reduce_oriented d n r hd C (-B) a y (-(x+k*y)) hC
      (by rw [neg_sq,mul_comm]; exact hD) (by linear_combination hN)
      (v-k*u) (-u) (by linear_combination hV) (by linear_combination -hU)
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr (lt_of_not_ge h)

lemma exclude_balanced (x y : ℤ) (b : ℤ) (hb : b=2 ∨ b= -2) :
    (5*x^2+2*b*x*y+10*y^2)%8 ≠ 7 := by
  have table : ∀ i j : Fin 8,
      (5*(i.val:ℤ)^2+4*i.val*j.val+10*(j.val:ℤ)^2)%8 ≠ 7 ∧
      (5*(i.val:ℤ)^2-4*i.val*j.val+10*(j.val:ℤ)^2)%8 ≠ 7 := by decide +kernel
  have hxy (u : ℤ) : ∃ i : Fin 8, u ≡ (i.val:ℤ) [ZMOD 8] := by
    have h1 := Int.emod_nonneg u (show (8:ℤ)≠0 by decide)
    have h2 := Int.emod_lt_of_pos u (show (0:ℤ)<8 by decide)
    refine ⟨⟨(u%8).toNat,by omega⟩,?_⟩
    change u%8 = ((u%8).toNat:ℤ)%8
    rw [Int.toNat_of_nonneg h1,Int.emod_emod]
  obtain ⟨i,hi⟩ := hxy x
  obtain ⟨j,hj⟩ := hxy y
  have h := (((hi.pow 2).mul_left 5).add (((hi.mul_left (2*b)).mul hj))).add
    ((hj.pow 2).mul_left 10)
  rw [show (5*x^2+2*b*x*y+10*y^2)%8 =
    (5*(i.val:ℤ)^2+2*b*i.val*j.val+10*(j.val:ℤ)^2)%8 from h]
  rcases hb with rfl|rfl
  · simpa using (table i j).1
  · convert (table i j).2 using 2
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L53-L74 (via LTS Wiki)
-- At determinant 46 only the two diagonal forms can contribute to 7 mod 8.
lemma classify46 (n a b c x y : ℤ) (hn : n%8=7)
    (ha : 0<a) (hl : -a ≤ 2*b) (hu : 2*b ≤ a) (hc : a ≤ c)
    (hdet : a*c=b^2+46) (hrep : n=a*x^2+2*b*x*y+c*y^2) :
    (a=1 ∧ b=0 ∧ c=46) ∨ (a=2 ∧ b=0 ∧ c=23) := by
  have hbound : 3*a^2 ≤ 4*46 := by
    nlinarith [mul_nonneg (show 0 ≤ a+2*b by omega) (show 0 ≤ a-2*b by omega),
      mul_nonneg ha.le (sub_nonneg.mpr hc)]
  have ha7 : a ≤ 7 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a-8 by omega) (show 0 ≤ a+8 by omega)]
  have hb₁ : -3 ≤ b := by omega
  have hb₂ : b ≤ 3 := by omega
  have classes : ((a=1 ∧ b=0 ∧ c=46) ∨ (a=2 ∧ b=0 ∧ c=23)) ∨
      (a=5 ∧ (b=2 ∨ b= -2) ∧ c=10) := by
    clear hrep hn
    interval_cases a <;> interval_cases b <;> norm_num at hdet ⊢ <;> omega
  rcases classes with h|⟨rfl,hb,rfl⟩
  · exact h
  · exact (exclude_balanced x y b hb (hrep ▸ hn)).elim

/-- A root condition that works for composite squarefree inputs as well.
It goes beyond splitting of -46 by detecting which form represents n. -/
theorem from46 {n : ℕ} (hs : Squarefree n) (h7 : n%8=7) (r : ℤ)
    (hr : (n:ℤ) ∣ r^2+46)
    (hplus : jacobiSym (2+r) n = if n%16=15 then 1 else -1)
    (hminus : jacobiSym (2-r) n = if n%16=15 then 1 else -1) : A n := by
  obtain ⟨c,hc⟩ := hr
  have hn : 0 < (n:ℤ) := by omega
  obtain ⟨a,b,C,x,y,ha,hl,hu,hC,hdet,hrep,hcon⟩ :=
    reduce_oriented 46 n r (by decide) n r c 1 0 hn hc.symm (by ring)
      1 0 (by ring) (by ring)
  have h7' : (n:ℤ)%8=7 := by exact_mod_cast h7
  rcases classify46 n a b C x y h7' ha hl hu hC hdet hrep with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have he : n=x.natAbs^2+46*y.natAbs^2 := by
      exact_mod_cast (show (n:ℤ)=(x.natAbs:ℤ)^2+46*(y.natAbs:ℤ)^2 by
        simpa [Int.natAbs_pow_two] using hrep)
    exact ⟨6*y.natAbs,3*y.natAbs,y.natAbs,x.natAbs,by rw [he]; ring,216*y.natAbs^2,by ring⟩
  · have he : n=2*x.natAbs^2+23*y.natAbs^2 := by
      exact_mod_cast (show (n:ℤ)=2*(x.natAbs:ℤ)^2+23*(y.natAbs:ℤ)^2 by
        simpa [Int.natAbs_pow_two] using hrep)
    exfalso
    obtain ⟨u,hu⟩ := hcon
    have hminus' : jacobiSym (2+ -r) n = if n%16=15 then 1 else -1 := by
      simpa [sub_eq_add_neg] using hminus
    rcases Int.natAbs_eq x with hx|hx <;> rcases Int.natAbs_eq y with hy|hy <;>
      rw [hx,hy] at hu
    · exact form46_obstruction hs h7 he (-r) ⟨-u,by linear_combination -hu⟩ hminus'
    · exact form46_obstruction hs h7 he r ⟨-u,by linear_combination -hu⟩ hplus
    · exact form46_obstruction hs h7 he r ⟨u,by linear_combination hu⟩ hplus
    · exact form46_obstruction hs h7 he (-r) ⟨u,by linear_combination hu⟩ hminus'

namespace OldForms
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L15-L43 (via LTS Wiki)
private theorem reduce_form (d n : ℤ) (hd : 0 < d)
    (a b c x y : ℤ) (ha : 0 < a) (hdet : a*c = b^2+d)
    (hrep : n = a*x^2+2*b*x*y+c*y^2) :
    ∃ A B C X Y : ℤ, 0 < A ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧ A ≤ C ∧
      A*C = B^2+d ∧ n = A*X^2+2*B*X*Y+C*Y^2 := by
  let k := (b + a/2) / a
  let B := b - a*k
  let C := c - 2*b*k + a*k^2
  have hr : B = (b + a/2) % a - a/2 := by
    dsimp [B,k]
    have := Int.mul_ediv_add_emod (b+a/2) a
    omega
  have hr₀ := Int.emod_nonneg (b+a/2) (by omega : a ≠ 0)
  have hr₁ := Int.emod_lt_of_pos (b+a/2) ha
  have hB₁ : -a ≤ 2*B := by omega
  have hB₂ : 2*B ≤ a := by omega
  have hD : a*C = B^2+d := by dsimp [B,C]; linear_combination hdet
  have hC : 0 < C := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg B]
  have hN : n = a*(x+k*y)^2 + 2*B*(x+k*y)*y + C*y^2 := by
    dsimp [B,C]
    linear_combination hrep
  by_cases h : a ≤ C
  · exact ⟨a,B,C,x+k*y,y,ha,hB₁,hB₂,h,hD,hN⟩
  · exact reduce_form d n hd C B a y (x+k*y) hC (by rw [mul_comm]; exact hD)
      (by linear_combination hN)
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr (lt_of_not_ge h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L45-L51 (via LTS Wiki)
private theorem sq_mod_eight (x : ℤ) :
    x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  simp only [pow_two]
  rw [Int.mul_emod x x]
  have h₁ := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  interval_cases x % 8 <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L53-L74 (via LTS Wiki)
private theorem reduced_rep (d n : ℤ) (hd : d = 3 ∨ d = 22) (hn : n%8=7)
    (a b c x y : ℤ) (ha : 0<a) (hl : -a ≤ 2*b) (hu : 2*b ≤ a)
    (hc : a≤c) (hdet : a*c=b^2+d) (hrep : n=a*x^2+2*b*x*y+c*y^2) :
    ∃ u v : ℤ, n=u^2+d*v^2 := by
  have hbound : 3*a^2 ≤ 4*d := by
    nlinarith [mul_nonneg (show 0 ≤ a+2*b by omega) (show 0 ≤ a-2*b by omega),
      mul_nonneg ha.le (sub_nonneg.mpr hc)]
  have ha5 : a ≤ 5 := by
    by_contra! h
    rcases hd with rfl | rfl <;> nlinarith [mul_nonneg (show 0 ≤ a-6 by omega) (show 0 ≤ a+6 by omega)]
  have hb₁ : -2 ≤ b := by omega
  have hb₂ : b ≤ 2 := by omega
  have classes : (a=1 ∧ b=0 ∧ c=d) ∨ (a=2 ∧ c=2) ∨
      (a=2 ∧ b=0 ∧ c=11) := by
    rcases hd with rfl | rfl <;> interval_cases a <;> interval_cases b <;>
      (try norm_num at hdet ⊢) <;> omega
  rcases classes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨x,y,by linear_combination hrep⟩
  · have he : n = 2 * (x^2+b*x*y+y^2) := by linear_combination hrep
    omega
  · have he : n = 2*x^2 + 11*y^2 := by linear_combination hrep
    rcases sq_mod_eight x with h|h|h <;> rcases sq_mod_eight y with j|j|j <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L76-L89 (via LTS Wiki)
private theorem combine_roots (d : ℤ) (n : ℕ) (hn : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → IsSquare (d : ZMod p)) :
    IsSquare (d : ZMod n) := by
  induction n using Nat.recOnMul with
  | zero => exact (hn.ne_zero rfl).elim
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ia ib =>
    obtain ⟨r,hr⟩ := ia hn.of_mul_left (fun p hp hv => h p hp (dvd_mul_of_dvd_left hv b))
    obtain ⟨s,hs⟩ := ib hn.of_mul_right (fun p hp hv => h p hp (dvd_mul_of_dvd_right hv a))
    let e := ZMod.chineseRemainder (Nat.coprime_of_squarefree_mul hn)
    refine ⟨e.symm (r,s), e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply, map_intCast]
    exact Prod.ext hr hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L91-L102 (via LTS Wiki)
private theorem prime_recip {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p%4=3) (hq : q%4=3) (hne : p ≠ q) (h : IsSquare (p : ZMod q)) :
    IsSquare (-(q : ZMod p)) := by
  have hq0 := ZMod.prime_ne_zero p q hne
  have hp0 := ZMod.prime_ne_zero q p hne.symm
  have hleg := (legendreSym.eq_one_iff' q hp0).mpr h
  have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p:=q) (q:=p) hq hp
  have hneg := legendreSym.at_neg (p:=p) (a:=(q:ℤ)) (by omega : p≠2)
  have hchar := ZMod.χ₄_nat_three_mod_four hp
  have hz : (((-(q : ℤ)) : ℤ) : ZMod p) ≠ 0 := by simpa using hq0
  have hs := (legendreSym.eq_one_iff p hz).mp (by rw [hneg,hchar,hrec,hleg]; norm_num)
  simpa using hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L104-L132 (via LTS Wiki)
private theorem prime_classes {p : ℕ} (hp : p.Prime) (h7 : p%8=7)
    (h3 : ¬ IsSquare (-3 : ZMod p)) (h22 : ¬ IsSquare (-22 : ZMod p)) :
    p%3=2 ∧ p%11 ∈ ([2,6,7,8,10] : List ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h4 : p%4=3 := by omega
  have hP3 : ¬IsSquare (p : ZMod 3) := fun h => h3 (by
    simpa using prime_recip h4 (by decide : 3%4=3) (by omega) h)
  have hP11 : ¬IsSquare (p : ZMod 11) := by
    intro h
    have hh := prime_recip h4 (by decide : 11%4=3) (by omega) h
    have htwo := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr h7)
    apply h22
    rw [show (-22 : ZMod p) = 2 * (-11) by ring]
    exact htwo.mul (by simpa using hh)
  have h₃ : IsSquare ((p%3 : ℕ) : ZMod 3) ↔ IsSquare (p : ZMod 3) := by simp
  have h₁₁ : IsSquare ((p%11 : ℕ) : ZMod 11) ↔ IsSquare (p : ZMod 11) := by simp
  constructor
  · by_contra hz
    apply hP3
    apply h₃.mp
    have hh : p%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases p%3 <;> first | decide +kernel | omega
  · by_contra hz
    apply hP11
    apply h₁₁.mp
    have hh : p%11 < 11 := Nat.mod_lt _ (by decide)
    interval_cases p%11 <;> first | decide +kernel | simp_all

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L134-L153 (via LTS Wiki)
private theorem from_root (n d : ℕ) (h7 : n%8=7) (hd : d=3 ∨ d=22)
    (hs : IsSquare (-(d : ZMod n))) : OeisA280831.A n := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective s
  have hdiv : (n : ℤ) ∣ r^2+d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination -hs
  obtain ⟨c,hc⟩ := hdiv
  have hd' : (d : ℤ) = 3 ∨ (d : ℤ) = 22 := by exact_mod_cast hd
  have hn' : (n : ℤ)%8=7 := by exact_mod_cast h7
  obtain ⟨a,b,c',x,y,ha,hl,hu,hle,hD,hN⟩ := reduce_form d n (by omega)
    n r c 1 0 (by omega) hc.symm (by ring)
  obtain ⟨u,v,h⟩ := reduced_rep d n hd' hn' a b c' x y ha hl hu hle hD hN
  have hn : n = u.natAbs^2 + d*v.natAbs^2 := by
    exact_mod_cast (show (n:ℤ) = (u.natAbs:ℤ)^2 + (d:ℤ)*(v.natAbs:ℤ)^2 by
      simpa only [Int.natAbs_pow_two] using h)
  rcases hd with rfl | rfl
  · exact ⟨v.natAbs,v.natAbs,v.natAbs,u.natAbs,by rw [hn]; ring,41*v.natAbs^2,by ring⟩
  · exact ⟨3*v.natAbs,2*v.natAbs,3*v.natAbs,u.natAbs,by rw [hn]; ring,201*v.natAbs^2,by ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R2.lean#L754-L774 (via LTS Wiki)
theorem catalogue_ray (D s w : ℕ) (hD : D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ)) : A (w^2+D*s^2) := by
  have ray (d x y z r : ℕ) (h : x^2+y^2+z^2=d) (hr : x^4+1680*y^3*z=r^2) : A (w^2+d*s^2) := by
    refine ⟨s*x,s*y,s*z,w,?_,s^2*r,?_⟩
    · rw [←h];ring
    · calc
        _ = s^4*(x^4+1680*y^3*z) := by ring
        _ = _ := by rw [hr];ring
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ray 3 1 1 1 41 (by decide) (by decide)
  · exact ray 11 1 1 3 71 (by decide) (by decide)
  · exact ray 22 3 2 3 201 (by decide) (by decide)
  · exact ray 46 6 3 1 216 (by decide) (by decide)
  · exact ray 51 5 1 5 95 (by decide) (by decide)
  · exact ray 118 9 1 6 129 (by decide) (by decide)
  · exact ray 126 2 1 11 136 (by decide) (by decide)
  · exact ray 131 5 5 9 1375 (by decide) (by decide)
  · exact ray 134 10 5 3 800 (by decide) (by decide)
  · exact ray 182 11 5 6 1129 (by decide) (by decide)
  · exact ray 211 9 3 11 711 (by decide) (by decide)
  · exact ray 235 3 1 15 159 (by decide) (by decide)

end OldForms

/-- Each record stores four 9-bit coordinates and a 24-bit root.
The kernel verifies both identities for each record. -/
lemma certified_block (a C : ℕ)
    (h : ∀ i : Fin 256,
      let v := C >>> (60*i.val)
      let x := v % 512
      let y := (v >>> 9) % 512
      let z := (v >>> 18) % 512
      let w := (v >>> 27) % 512
      let r := (v >>> 36) % 16777216
      8*(a+i.val)+7=x^2+y^2+z^2+w^2 ∧ x^4+1680*y^3*z=r*r) :
    ∀ i : ℕ, i < 256 → A (8*(a+i)+7) := by
  intro i hi
  have hh := h ⟨i,hi⟩
  exact ⟨_,_,_,_,hh.1,_,hh.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_0 : ∀ i : ℕ, i < 256 → A (8*(0+i)+7) :=
  certified_block 0 0x0000d11286802010006ef1503c0a05000469158180a0b0003e7138580603000f6f038ac0c0900a8c90183c54030000ef0e88802010000d81186c02060091900985c42020000881582c02020001000a89c0202002edf0509c1a0d001b11130341a0d000b491285c0c03000b090a8980a050000a11483802070013a11283c140f0001c11483c04010000d111868020100055f150240a050000ef0d8880201000961148280e070000c91580c040300027f150240603000b09098980a050091900785c4202000401150140a0500248f1184c1c070003d01285406020001000889c02020000881482c0202000b491185c0c030091900685c42020000ef0c88802010000471500c02010000291500402010004c80c88406060001c11383c04010012c1138141c010000a91304402010003e71185806030006ef1303c0a050016770f00436090091900485c42020001000689c02020000ef0b88802010003d01185406020091900385c4202000b491085c0c030000f90b08402090000881382c02020000d10f86802010091900185c42020091900085c4202000b09058980a050001000489c02020000ef0a88802010012c1128141c010005100689406060001000389c02020000d8138040606000f810d0042a150001000289c02020003d01085406020001000189c02020001000089c02020000d10e8680201001109090840e07000b09018980a050000881282c0202000081128180209000d610c8081e190001711300c06030003e70f85806030000471300c02010000291300402010005100289406060006ef1103c0a050004c80888406060003d00f85406020000d10d8680201000f1f0c8680e0700009f1103c02030000ef0788802010003211083806090000f90708402090004c80788406060000881182c02020003e70e85806030000a11083802070000ef0688802010001c11083c04010012c1108141c010000d10c86802010003d00e854060200055f110240a050000ef0588802010000d81180406060013610f02c160b00027f1102406030000c91180c04030000ef0488802010003e70d8580603001109030840e070000881082c02020000d10b8680201000b490c85c0c030000a90f04402010000ef0288802010006ef0f03c0a050000471100c0201000029110040201002ba1098581e090004c801884060600009f0f03c02030003e70c85806030000d10a86802010000c91080c0403000b490b85c0c030003200f80c0a0a0000880f82c02020003d00c85406020001c10e83c04010012c10e8141c010000d80886c02060007d90f01c0e070000d10986802010003e70b8580603000d970b0540e07000b490a85c0c030000d80f804060600027f0f02406030000d80786c02060003d00b85406020004010f0140a050000a90d04402010001c10d83c04010012c10d8141c010003e70a8580603000b490985c0c030001710f00c06030012d80a84c12060000470f00c02010000290f00402010003d00a85406020000d80586c02060008980785c0a0a0000a10c83802070000c90e80c04030001c10c83c04010000d10686802010012d80984c120600248f0784c1c070007d90d01c0e070003d009854060200055f0d0240a050000d10586802010003e7088580603000f1f018680e070000a90b04402010000d80086c02060000d10486802010012c10b8141c010003d0088540602000d97070540e070000d103868020100009f0b03c02030007d00784c0a0a0000d1028680201000b490585c0c030000470d00c02010000290d00402010001c10a83c04010012c10a8141c010000880b82c02020000c90c80c04030009610a8280e070007d90b01c0e070003d00685406020000a90904402010000a1098380207000b490285c0c030001c10983c04010012c1098141c010003d00585406020000880a82c020200009f0903c02030000c90b80c0403000d97010540e070003d00485406020003e70285806030001c10883c04010012c1088141c010003d00385406020000470b00c02010000290b00402010003d00285406020006ef0703c0a050003d00185406020001c10783c04010012c1078141c01000cf907024120900009f0703c020300027f0902406030000880882c02020000d80980406060001c10683c04010000a90504402010000c90980c040300005f0901402050000a10583802070003200780c0a0a0001c10583c04010012c1058141c010000470900c0201000029090040201000961058280e070001c10483c04010012c1048141c010000a90104402010000810681802090001c10383c04010012c1038141c01000469048180a0b0001c10283c04010012c1028141c010001c10183c04010001c10083c04010012c1008141c010000d80680406060000470700c02010000290700402010000c90680c04030007d90301c0e070000880382c020200055f030240a050003200280c0a0a0000880282c02020000c90580c04030000880182c02020000880082c02020000810081802090000470500c02010000290500402010000d803804060600005f030140205000401010140a050000c90380c04030001710300c060300005f0101402050000470300c02010000290300402010000c90180c04030000c90080c04030000470100c0201000029010040201 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_1 : ∀ i : ℕ, i < 256 → A (8*(256+i)+7) :=
  certified_block 256 0x0000881f82c0202002250008fc120600009f1f03c020300641f050e426130005f1130cc0603000b491d85c0c030004a01289c0222002ba11c8581e090013a11d83c140f0091901885c42020000d81c86c02060003211e83806090039d11b04c26130001300f8dc02020003e71d8580603000119150bc02010000ef1a88802010012d81d84c12060001c11e83c04010012c11e8141c010003d01d85406020000d11c8680201000fc9158b40c030003291689c0413000d971d0540e0700005f1f01402050026791a8541c15000597150b406090001300e8dc020200036f0b8e404090000471f00c02010000291f00402010000811e81802090091901785c4202000b491c85c0c030005101889406060016771b06c1209000f1f1b8680e070000d81b86c0206003d0f0d8d41c070005f1110cc06030000d81e80406060000ef1988802010003e71c85806030000c91e80c04030001001789c02020001310d0dc0205000f811906c0e150001c11d83c04010000d11b868020100036f098e40409001109190840e0700a8c91483c54030000f91908402090004691d8180a0b0000a91d04402010091901685c42020006ef1d03c0a0500248f1b84c1c070005101789406060016c7030ec0e070000881d82c020200009f1d03c0203000fc9138b40c03000f1f1a8680e070000d81a86c02060001400a8dc020a0000ef1888802010001001689c02020009b90b074062f0001310b0dc02050003e71b85806030005f10f0cc06030007d91d01c0e070000c91d80c040300055f1d0240a050000d11a86802010001c11c83c04010012c11c8141c0100027f1d0240603000d971b0540e070009611c8280e07000fc9128b40c030004691c8180a0b001b111b0341a0d00005f1d0140205003219170741e0f000a87168280e23000130098dc0202000b491a85c0c030000471d00c02010000291d004020100036f028e40409000140078dc020a000b09158980a0500036f008e404090051590e8184623000130088dc02020003e71a85806030091901485c42020005f10d0cc06030012d81a84c12060000d11986802010000c91c80c04030003d01a85406020001c11b83c04010012c11b8141c01000711028b80621000d48048dc0a0a00a8c91183c5403000d2f038d80a0f0000a91b0440201000130068dc02020006ef1b03c0a050000ef168880201000b491985c0c030000d81886c0206000fc9108b40c030000881b82c02020091901385c4202003d0f048d41c070002c71b02c06090004a00a89c02220001190f0bc02010003e719858060300051014894060600a8c91083c54030000d11886802010000d81b80406060007d91b01c0e07000130028dc02020001001389c02020001c11a83c04010012c11a8141c01008e11008146c0900027f1b02406030000ef158880201002ba1178581e090091901285c42020004c8158840606000b491885c0c0300005f1b014020500a8c90f83c5403001109150840e070001711b00c06030000881a82c02020000471b00c02010000291b0040201000fc90e8b40c030003e71885806030001001289c02020000d11786802010012d81884c1206000199168580213000b09128980a050003d01885406020091901185c42020000ef1488802010001c11983c04010012c1198141c010005f1070cc0603000f6f0e8ac0c09000fc90d8b40c030000a9190440201000b491785c0c030006ef1903c0a05000191098b80211002edf0f09c1a0d0001001189c0202000cf919024120900009f1903c02030000881982c02020005f1050cc06030091901085c42020000d11686802010001190b0bc02010012d81784c12060000ef138880201003e67070b41e0f0003d01785406020005f1030cc06030000d81980406060005101189406060001c11883c04010012c1188141c010001001089c02020001af11084021300027f190240603000f6f0c8ac0c090091900f85c4202000401190140a05000240178140612000c40168440e0e00005f190140205000e070e88c0c15000119090bc02010000d11586802010000811881802090000471900c02010000291900402010003211783806090001000f89c02020003d0168540602002ba1148581e090091900e85c4202000b090f8980a050000d81486c02060001c11783c04010012c1178141c010000c91880c0403000191018b802110000a91704402010013a11583c140f0006ef1703c0a050000ef1188802010005100f89406060001000e89c02020000d11486802010091900d85c4202001109110840e070000881782c02020012d81584c12060013e8038b40e0e000119050bc02010003d0158540602000fc9078b40c0300a8c90883c54030013e8018b40e0e0000a11683802070007d91701c0e070001c11683c04010000ef108880201000fc9068b40c030000c91780c040300a8c90783c5403000119010bc0201000469168180a0b0000d1138680201000fc9058b40c030003e71485806030008981385c0a0a00a8c90683c54030012d81484c12060000881682c02020001711700c06030003d01485406020000471700c02010000291700402010003290789c0413000a870d8280e23000b491385c0c030011090f0840e070001c11583c04010012c1158141c010091900a85c42020000a9150440201 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_2 : ∀ i : ℕ, i < 256 → A (8*(512+i)+7) :=
  certified_block 512 0x01e24f0b0c4720300005f2701402050003e72585806030025ef0513412030091902185c42020007590093806030000472700c02010000292700402010003d02585406020000f92308402090003202680c0a0a0001191f0bc0201000081268180209000fc91f8b40c030074c11f06c361b0025ef0113412030001002189c02020000d1248680201002f812183c241f01d4d90a8648c050005f11d0cc0603002bd90792c140500a8c91f83c5403000ea71310c0a010000c92680c04030006f81190406160003a7149040405000e072088c0c150000ef22888020101d4d9098648c05000b492485c0c030004c822884060600231f12908120900b0df118f83609002bd90592c1405003d0f1a8d41c070001c12583c04010012c1258141c010001301a8dc02020003e7248580603000961258280e07000f1f238680e070000d82386c0206002bd90392c1405000fc91e8b40c030003d02485406020003a71390404050000a925044020101e24f050c472030000882582c020200008125818020900036f188e40409000140198dc020a0000d123868020100009f2503c02030006b812904060a01e24f030c472030002c72502c0609005027190cc2211000ea71110c0a0101e24f010c47203003d0f198d41c070000ef218880201000510208940606000130198dc02020003a7129040405000b492385c0c0300055f250240a0501d4d9038648c050091901f85c4202001729150f40e070001191d0bc0201000d2f188d80a0f0001c12483c04010012c1248141c010003e72385806030005f11b0cc060300005f2501402050012d82384c1206000469248180a0b0001712500c06030001001f89c02020000472500c02010000292500402010006b7111040609000b091f8980a050000882482c02020000812481802090000d1228680201000130188dc0202008e11188146c09000ea70f10c0a01001b11230341a0d000240238140612007c390d1042a070000ef2088802010000d824804060600248f2284c1c070004c82088406060000c92480c04030091901e85c4202000b492285c0c03000321238380609000fc91c8b40c03002250118fc1206002679208541c150006b80f904060a0000a1238380207002ba1218581e090001c12383c04010012c1238141c010000d82186c02060001001e89c0202000130178dc0202008e11178146c09000469238180a0b0003d022854060200153f170cc0e15007c390b1042a070000a923044020100036f158e404090006ef2303c0a050000d1218680201000081238180209000140168dc020a000cf923024120900009f2303c02030000ef1f88802010005f1190cc06030002c72302c06090091901d85c4202000fc91b8b40c030000d8238040606003d0f168d41c070001992085802130000c92380c0403000130168dc02020022500f8fc1206007c39091042a0700055f230240a0500a8c91b83c54030000f91f08402090001001d89c0202000ea70b10c0a010001c12283c04010012c1228141c01000401230140a050012d82184c1206000961228280e0700005f2301402050003d0218540602000d61128d80a190001712300c06030001490f0fc02070000472300c02010000292300402010005101d89406060000882282c02020000ef1e88802010091901c85c42020006b80b904060a0004c81e8840606000d2f148d80a0f000ea70910c0a0100248f2084c1c0700b0df068f83609000131150dc020500a8c91a83c5403000b492085c0c030001191e878020d0000c92280c04030001001c89c02020006f8039040616002ba11f8581e09007c39031042a07000b091c8980a050005f1170cc06030003e72085806030001c12183c0401000119190bc02010012d82084c12060003a70a9040405000961218280e070003d0208540602000fc9198b40c030005101c89406060016771f00436090000a92104402010000ef1d88802010006ef2103c0a050006b808904060a000ea70510c0a0100008121818020900a8c91983c540300009f2103c020300024020814061200248f1f84c1c070002c72102c060900036f118e40409000ea70310c0a01000b491f85c0c030000d82180406060022500a8fc1206000ea70110c0a010000c92180c04030001490b0fc0207000131130dc020500055f210240a050003a70790404050003e71f8580603014b59010bc5a0f0001c12083c04010012c1208141c010005101b89406060091901a85c42020003d01f85406020006b70510406090000ef1c88802010000d11e8680201008e11128146c090001712100c06030003a70590404050000472100c02010000292100402010000882082c0202000149090fc02070001001a89c0202000119170bc02010006b7011040609002250078fc12060003a7039040405000b491e85c0c030003291889c0413000fc9178b40c030000d82080406060003a7019040405000130118dc02020000c92080c0403000d48108dc0a0a000597170b406090091901985c42020000a11f838020700a8c91783c54030001c11f83c04010012c11f8141c010000ef1b88802010003d01e8540602002250048fc12060000d11d86802010004691f8180a0b001729090f40e070000a91f04402010001001989c0202000130108dc0202002250028fc12060011091b0840e07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_3 : ∀ i : ℕ, i < 256 → A (8*(768+i)+7) :=
  certified_block 768 0x0057c0019641e060091902885c42020004012d0140a050000a12c838020701e24f190c472030001c12c83c04010012c12c8141c010025ef1713412030001712d00c06030009612c8280e070000472d00c02010000292d00402010005f1250cc06030001002889c0202007c391d1042a07000130238dc0202008e11238146c09000b09288980a050000ef2988802010000812c8180209000191258b802110003d02b85406020001711314402030002b7210dc0219000fc9268b40c030000d82a86c0206000ab82b8340e0e0003a71e90404050001800995c0206002bd91792c14050007591593806030000c92c80c0403000d972b0540e0700a8c92683c54030026b00a93c1222001109290840e070000d12a86802010001800895c0206000140228dc020a000ea71d10c0a01003f99208046c1b0091902785c42020003212b83806090003a82a844061200104f0f14c0a050001800795c020600036f218e404090000a12b83802070022501e8fc12060001c12b83c04010012c12b8141c0100075914938060301e24f170c472030001002789c02020010810b1540a050004692b8180a0b00aaff1512432050003a71d90404050001711114402030000ef2888802010007d02a84c0a0a0012d82a84c12060000882b82c02020000a92b04402010003d02a85406020006ef2b03c0a05000f1f298680e070000d82986c02060000d12b024020d000cf92b024120900009f2b03c020300075913938060300104f0d14c0a050001800095c0206001081091540a050000c92b80c04030006b81c904060a01d4d9168648c050000d129868020100036f208e404090091902685c42020007d92b01c0e0700167729004360900055f2b0240a05000130218dc02020003212a83806090003a71c904040500027f2b02406030074c107004a21b014907168e454150001710f1440203000b492985c0c030001c12a83c04010012c12a8141c010013a12983c140f000ea71b10c0a010001712b00c060300218f27084160b0000472b00c02010000292b00402010003e72985806030001491d0fc0207001081051540a050012d82984c12060006b81b904060a0000882a82c02020003d02985406020022501c8fc1206000759119380603000f871312c0a0f001081031540a0500036f1f8e40409000f6f248ac0c09000f4f151240a0d0003a71b9040405002bd91392c140500104f0914c0a05000130208dc02020091902585c42020000d128868020101d4d9148648c050134d00881ca212007c39191042a070001df1d0ec021300ad570912c32190007591093806030017291d0f40e070025ef11134120300248f2884c1c070134d00781ca2120001002589c02020006b81a904060a000b492885c0c03003f991d8046c1b0001c12983c0401000119230bc020101e24f130c472030001401f8dc020a0000ef268880201001518268141e1e01d4d9138648c050003e72885806030001710b14402030007d02884c0a0a00a8c92383c5403002ba1278581e09003d0f1f8d41c070000a92904402010000d82786c02060001301f8dc0202008e111f8146c090003392900c0a0f0005f1210cc0603000cf929024120900009f2903c02030091902485c42020007590e93806030000d82980406060001af2508402130000d12786802010000c92980c0403001a080d9340e0e000171091440203000d2f1e8d80a0f00aaff0f12432050007d92901c0e0700b0df178f836090001002489c020200248f2784c1c07002bd91092c14050007590d938060300027f290240603000b492785c0c030000a1288380207000401290140a050001c12883c04010000ef25888020100005f29014020500017107144020300a8c92283c54030001301e8dc02020003e72785806030000472900c02010000292900402010012d82784c1206002bd90f92c1405000f1f268680e070003d02785406020000882882c02020000812881802090001710514402030091902385c42020003a71890404050000f925084020901d4d9108648c05000ea71710c0a01000d97270540e07001a080a9340e0e0000d1268680201000240278140612002bd90e92c14050000c92880c0403000171011440203000119210bc0201000fc9218b40c03000f870d12c0a0f0007590a9380603000b09238980a05000321278380609000149190fc02070001301d8dc0202000b492685c0c030016c71b0ec0e070000ef248880201002bd90d92c14050001c12783c04010012c1278141c010005102389406060013612702c160b000961278280e070003e7268580603000469278180a0b0001311d0dc02050012d82684c1206000f1f258680e070007590893806030003d02685406020000a92704402010000882782c02020006ef2703c0a050001af2308402130025ef09134120301e24f0d0c4720300075907938060300009f2703c02030015212085812270000d1258680201000fc9208b40c030001002289c0202000ea71510c0a010007590693806030000c92780c0403000b09228980a0500010f2308c020b0013e81f8b40e0e0007d92701c0e070007590593806030025ef07134120300038f03124021d0000ef238880201002bd90a92c140500027f27024060300aaff0712432050006301b8d406120001c12683c04010012c1268141c01 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_4 : ∀ i : ℕ, i < 256 → A (8*(1024+i)+7) :=
  certified_block 1024 0x002bd92192c1405000f872112c0a0f0000c93280c04030005972d0b406090001801995c0206002ba1308581e090010811b1540a050000ef2f88802010001002e89c020200218f2f084160b0004c82f88406060018b1231140e15000b092e8980a0500018721928020d0032192f0741e0f0005770c974041d001b11310341a0d000149270fc02070001192f878020d0000d130868020100432f2f04c2a150007591f93806030005102e8940606000d2f298d80a0f0001871516c020101d4d9218648c050001c13183c04010012c1318141c010005f12b0cc06030001801895c0206000961318280e07000ea72510c0a01000b493085c0c03002bd92092c140500c7a71b13c36090006b825904060a0005d80796c0226003d0f298d41c070001711d14402030000883182c0202000130298dc02020003e73085806030091902d85c42020000a93104402010012d83084c12060003a725904040500018720928020d0003d030854060200104f1b14c0a050000d831804060600009f3103c02030030890796c14230000c93180c04030001801795c02060000ef2e8880201000f1f2f8680e070000d82f86c02060004c82e8840606000131290dc02050002403081406120006f82390406160007d93101c0e070134d01a81ca21200055f310240a050001871316c0201002bd91f92c1405002250258fc12060000d12f86802010005102d8940606000140288dc020a000401310140a0502a89711888a21b0016c7270ec0e0700005f3101402050016772f00436090001c13083c04010012c1308141c01000e072c88c0c150000473100c0201000029310040201000b492f85c0c03000130288dc02020007591d938060300036f278e4040900a8c92b83c540300231f2390812090057c0129641e060091902c85c42020000883082c02020003e72f858060301d4d91f8648c050005972b0b4060901e24f1f0c47203000149250fc02070001711b14402030003d02f8540602002bd91e92c1405000257290bc02170001801595c02060001002c89c02020000ef2d88802010000c93080c0403000f1f2e8680e07000ea72310c0a010057c0119641e060004ff258d4041f001081171540a050025ef1d1341203000d972f0540e07000140278dc020a014b59230bc5a0f0007591c93806030005f1290cc06030005102c89406060000d12e8680201001ce70717c0e070003212f83806090008982e85c0a0a000fc92a8b40c030001801495c020600231f229081209000130278dc020200036f268e404090001c12f83c04010012c12f8141c01000f871d12c0a0f002bd91d92c1405000b492e85c0c030006b72310406090004692f8180a0b0001212b0a4020b0091902b85c42020001870f16c02010007772e8180e1500c7a71713c3609001ce70317c0e070000882f82c02020057c00f9641e06000131270dc02050000a92f0440201017c911b8f85a0f0006ef2f03c0a050003d02e85406020001002b89c02020000d12f024020d0000ef2c888020100009f2f03c0203000b092b8980a0500104f1714c0a050000c92f80c0403001081151540a0501d4d91d8648c0501e24f1d0c472030003a722904040500231f219081209002bd91c92c14050016772d06c12090005102b89406060001801295c020600055f2f0240a050000d12d8680201008e11268146c090006f8209040616000119290bc0201030411098c49c09000149230fc02070007591a9380603001149011740a0f00aaff1b124320500a8c92983c54030001c12e83c0401000ea72110c0a010001712f00c0603000b492d85c0c030000472f00c02010000292f00402010001801195c02060006b821904060a00c7a71513c36090057c00c9641e0601d4d91c8648c05030411078c49c090003e72d85806030000882e82c02020001870b16c02010012d82d84c12060001002a89c02020003a72190404050003d02d85406020000ef2b8880201000b092a8980a050057c00b9641e060005f1270cc06030001801095c0206000171171440203003d0f258d41c070000c92e80c040300036f248e40409000130258dc02020065911d91424090005102a8940606000fc9288b40c030057c00a9641e06030411038c49c090001870916c02010000d12c8680201030411028c49c090011092b0840e0701e24f1b0c472030001800f95c020600a8c92883c54030002b7230dc02190057c0099641e060004ff228d4041f000131250dc02050025ef1913412030001c12d83c04010012c12d8141c01000b492c85c0c0300231f1f90812090001870716c02010057c0089641e060004692d8180a0b000140248dc020a0001800e95c0206000f4f1b1240a0d001081111540a050003e72c85806030001002989c02020000882d82c02020012d82c84c12060000a92d04402010000ef2a88802010003d02c85406020001910d15c020b000ea71f10c0a01002bd91992c1405000f1f2b8680e0700009f2d03c02030000d82d80406060001870316c02010007591793806030000c92d80c0403000119270bc02010001870116c02010002402c814061200a9981f8e436120057c0049641e06000ebf1c9080a190000d12b868020100a8c92783c540300055f2d0240a050003a71f9040405007a4f1d0fc2a150057c0029641e0600027f2d0240603 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_5 : ∀ i : ℕ, i < 256 → A (8*(1280+i)+7) :=
  certified_block 1280 0x0304111e8c49c09006419330643219000867159980603002edf3309c1a0d0006b82c904060a0007d93701c0e07002ba1358581e090091903385c42020005f1310cc06030000d83586c0206000121330a4020b00027f370240603005f500e9a41e0a0000ef3488802010003a72c90404050003213683806090004c834884060600005f3701402050002610d1a402150001003389c02020000d13586802010001492d0fc02070000473700c02010000293700402010001802195c020600231f2b90812090001a80c9ac02020013e8318b40e0e00aaff2712432050001302f8dc0202000171251440203001ce71b17c0e07000759269380603000b493585c0c030003203680c0a0a0000883682c02020055f10d9a41c07002bd92792c14050001a01299c0202005f500c9a41e0a0396f11088cc407000f872712c0a0f0003e73585806030008671399806030007d03584c0a0a0000d83680406060017292d0f40e07000ea72b10c0a010003d03585406020001a80a9ac02020001312f0dc020500b0df2a8f83609000fc9318b40c03000ab8358340e0e003057310045a0f009ad9111942a070001a01199c02020001802095c02060091903285c4202000119310bc020100024035814061200a8c93183c540300086712998060300c570179343636000d97350540e070000ef338880201001518338141e1e00010f3308c020b0001a8089ac02020003213583806090001003289c02020396f10e88cc4070055f10a9a41c070000d1348680201000b09328980a050003293189c04130001c13583c04010012c1358141c010057c01d9641e060022502b8fc12060001871d16c0201005f50089a41e0a001081211540a050001a8069ac02020005103289406060396f10d88cc407000b493485c0c03001109330840e070003203580c0a0a0000883582c02020000813581802090055f1089a41c07000777348180e1500b0df298f836090001a8049ac02020000a9350440201005f50069a41e0a0008671099806030001a8039ac02020025ef2513412030000d135024020d0001a8029ac020200009f3503c02030001a8019ac02020001a00e99c02020002c73502c06090055f1069a41c070007592493806030091903185c42020001492b0fc020700a8c93083c5403002ba1338581e090055f1059a41c070008670f9980603002bd92592c140500055f350240a050000ef3288802010055f1049a41c070001a00d99c020200027f3502406030001003189c02020055f1039a41c070001302d8dc0202008e112d8146c09000b09318980a050000d13386802010055f1019a41c070000a13483802070001713500c06030001c13483c04010000473500c02010000293500402010003a8338440612000961348280e070005103189406060057c01b9641e060001871b16c020100a998298e43612000b493385c0c0301d4d9258648c050396f10888cc4070003203480c0a0a0000883482c02020001a00b99c020201e24f250c472030030891396c14230010811f1540a050003e73385806030396f10788cc407000fc92f8b40c030001801d95c0206002bd92492c14050000d83480406060003d03385406020001a00a99c02020001192f0bc02010006b72910406090091903085c420200a8c92f83c5403009ad9091942a070099510918c2a150396f10588cc4070057c01a9641e060099e92d07c3e1f0001a00999c02020000d83286c02060000ef3188802010001302c8dc0202000d97330540e070001003089c02020001712114402030025ef231341203001b11330341a0d0001a00899c0202000321338380609001ce71517c0e070000d132868020100011931878020d0007592293806030001801c95c020600081f1716c06150001c13383c04010012c1338141c010005103089406060003a7289040405000961338280e07007c39271042a07002bd92392c14050001871916c0201000b493285c0c030013613302c160b00231f2790812090013a13283c140f000149290fc02070000883382c0202009ad9031942a070005f12d0cc06030008670899806030003e73285806030000a93304402010007d03284c0a0a0006ef3303c0a050086472b0b432190001a00399c02020003d03285406020091902f85c42020001a00299c02020000c93380c04030001a00199c02020001a00099c02020001911b15c020b000ea72710c0a010007592193806030057c0189641e06000f1f318680e070000ef30888020101e24f230c472030001002f89c020200086705998060300055f330240a0500038f21124021d000b092f8980a05002bd92292c140500027f3302406030003a72790404050003213283806090000d131868020100086703998060300cf3f0b154362d00005f3301402050008670299806030005102f89406060001c13283c04010012c1328141c010000473300c02010000293300402010001871716c02010057c0179641e06000469328180a0b000b493185c0c030006302a8d406120188a91c9085a1b000fc92d8b40c03001149131740a0f00aaff2112432050000883282c02020000813281802090001192d0bc02010003e731858060302a89715888a21b0007d03184c0a0a00a8c92d83c54030091902e85c42020006b826904060a0001302a8dc02020000d8328040606 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_6 : ∀ i : ℕ, i < 256 → A (8*(1536+i)+7) :=
  certified_block 1536 0x0001a01e99c020200218f39084160b00a8c93783c5403000119370bc02010008d8139c406020001003889c0202001387051dc0a010000813b8180209000551039d404170001a81a9ac02020049e73905c2a11002d90139bc12120013a13a83c140f00618f149b81e0f001387031dc0a010000a93b04402010000d83b80406060006ef3b03c0a05001387011dc0a010000c93b80c04030009000a9d406060001802895c020600009f3b03c02030008d8129c406020003d03a85406020002c73b02c06090396f11c88cc407000ea73110c0a010057c0269641e06000ab83a8340e0e0001a01d99c02020018b12f1140e1500aaff2d12432050007d93b01c0e0700b0df308f83609000130348dc0202008e11348146c090026b02893c1222002bd92d92c140500027f3b0240603002ba1398581e090008d8119c406020004013b0140a050000d83986c02060016c7330ec0e0700005f3b01402050001712b1440203000900079d406060001713b00c06030091903785c42020000473b00c02010000293b00402010001c13a83c04010012c13a8141c010000d1398680201030411248c49c09002250318fc120600a8c93683c54030008d8109c406020001a01c99c02020001a8189ac02020001003789c020200011938878020d01d4d92d8648c050003203a80c0a0a0000883a82c02020057c0259641e06000b493985c0c0301ad972313c5a19000900039d4060600c7a72913c36090003293689c04130001872516c0201005f50189a41e0a0008d80f9c406020000d83a80406060003e73985806030013e8358b40e0e0000c93a80c04030012d83984c12060001c11b19c020d0396f11a88cc4070003d03985406020007592b93806030001a8179ac02020008f7071cc060f000307390040a19000130338dc0202008e11338146c090008d80e9c40602006351069c81e0f009ad91b1942a070099511b18c2a1502532925868a21b005027330cc221100641f310e426130001b7179a8020b002ba1388581e09007c392f1042a07000f1f388680e070000d83886c0206006351049c81e0f000fc9358b40c030008d80d9c406020091903685c4202002250308fc1206003057350045a0f0000ef37888020101d4d92c8648c050008f7011cc060f0001c13983c04010000d1388680201003840218641e5a00218f37084160b0001a01a99c02020025ef2b13412030001003689c0202001a082a9340e0e00011937878020d0001b7169a8020b000b09368980a05000d2f328d80a0f001081271540a05000ea72f10c0a01000b493885c0c030003293589c04130007592a9380603002bd92b92c14050008d80b9c406020001a8159ac02020001712914402030000a93904402010003a72f90404050003e73885806030072a72b0dc2a31003d0f328d41c070000c93980c0403000cf9390241209000130328dc02020003d03885406020001a01999c02020002c73902c0609005f50159a41e0a009ad9191942a070001872316c020100618f0c9b81e0f00231f2e9081209000f270518c06390006b72f10406090008d8099c406020001a8149ac020200055f390240a0501d4d92b8648c050022502f8fc120600510036834361200027f3902406030000d83786c020600618f0b9b81e0f0008d8089c40602001249358980e0b01e24f2b0c4720300005f3901402050000ef368880201005f50149a41e0a0001713900c06030001a01899c02020000473900c02010000293900402010012c1388141c010006b82e904060a0001003589c0202000961388280e07001e6f131a40e150008d8069c40602000b09358980a050001802495c020600248f3784c1c07000f4f2b1240a0d0016773700436090008d8059c406020000883882c02020000813881802090001b7139a8020b005f50139a41e0a0008d8049c406020001492f0fc0207002d90059bc12120012df091bc0a0d000130318dc02020001a01799c02020000d83880406060008d8029c406020012d83784c12060008d8019c406020008d8009c406020003d037854060202e6770f9587e15004e203083c3232001081251540a050025ef2913412030022502e8fc12060396f11588cc407005f50129a41e0a0012df071bc0a0d00aaff29124320500153f310cc0e150001af3508402130001a8119ac02020057c0219641e060007592893806030001712714402030091903485c42020001872116c0201000867179980603000261111a40215000119330bc02010000ef358880201000f872912c0a0f0001912315c020b0004c8358840606000f6f338ac0c090000a13783802070000d13686802010001c13783c04010012c1378141c010003a72d904040500c7a72513c3609000b09348980a05000947350640a19000469378180a0b0055f1119a41c07001ce71d17c0e0700432f3504c2a150013e8328b40e0e0001a01599c0202000b493685c0c030000883782c0202000130308dc0202008e11308146c09001109350840e070001a80f9ac02020057c0209641e060396f11388cc4070000a93704402010003e73685806030006ef3703c0a050001802295c02060012d83684c12060000d137024020d0000c93780c04030003d03685406020005d81996c02260001b70f9a8020b002bd92892c1405000d61358081e190001a01499c0202 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_7 : ∀ i : ℕ, i < 256 → A (8*(1792+i)+7) :=
  certified_block 1792 0x0001872d16c02010000a13f838020704341919154a2090001c13f83c04010012c13f8141c01003827109ec1405000900199d406060009613f8280e070006ff370ec061b0055f1239a41c070000d13e86802010011492b1740a0f0000ef3d8880201051e1014914c60600618f1e9b81e0f0008d81d9c406020000883f82c02020000813f81802090001a02599c0202000fc93b8b40c030092b7331142e170001a8229ac02020396f12488cc407000b493e85c0c0300659134914240900a998368e436120001713114402030000a93f044020100a8c93b83c54030000c93f80c04030049e73d05c2a110001193b0bc02010003e73e8580603051e1013914c60600009f3f03c02030012d83e84c12060038270e9ec14050002c73f02c06090003d03e85406020011093d0840e0701e24f330c472030005103c89406060008672599806030005973b0b406090008d81c9c406020007d93f01c0e070008c12518c061b00055f3f0240a05006e413587832370088172f9382a150038270d9ec140500027f3f0240603002250368fc12060013e83a8b40e0e001387151dc0a010001a02499c0202000d2f388d80a0f00005f3f0140205001729370f40e070003213e83806090001713f00c06030000d83d86c02060000473f00c02010000293f00402010000a13e83802070051003c83436120001c13e83c04010012c13e8141c01005f50219a41e0a002b082598c1212051e1011914c606000bc7149b8062d0000d13d86802010000ef3c88802010001c80c9ec02060091903b85c420200104f2f14c0a05000f813d0042a15000fc93a8b40c03000ea73510c0a010000813e818020900248f3d84c1c070001213b0a4020b011a21129cc3c0f0001193c878020d000b493d85c0c030038270a9ec14050001003b89c02020001872b16c02010000d83e8040606000c403d8440e0e0001a02399c02020000c93e80c04030396f12288cc407001387131dc0a010025ef3113412030005f1390cc06030001c80a9ec02060084b13689c34270008d81a9c406020003d03d85406020005103b8940606006e0f3902c4623051e100f914c606002bd93192c1405003827089ec1405002250358fc12060001802c95c0206000371390a4021d000759309380603017c91308f85a0f0055f1209a41c07000d2f378d80a0f003827079ec1405000d48378dc0a0a0008672399806030001c8089ec0206000140378dc020a051e100e914c606002ba13c8581e090001a81f9ac0202000900149d406060001712f144020300ca2f2d00ca21b0001c8079ec02060008d8199c406020001a02299c02020396f12188cc4070001c13d83c04010012c13d8141c01001387111dc0a01003827049ec1405051e100d914c6060000d13c86802010091903a85c4202003827039ec1405000fc9398b40c030001c8059ec02060003a734904040500010f3b08c020b01e24f310c472030000883d82c02020001c8049ec02060055f11f9a41c070001193b878020d00a8c93983c54030001003a89c0202000119390bc0201001a082f9340e0e0001c8029ec02060008d8189c406020000a93d04402010001c8009ec02060006ef3d03c0a050000c93d80c04030003e73c85806030000d13d024020d0007592f938060300009f3d03c0203002250348fc12060001a02199c02020003d03c85406020013870f1dc0a010001b71e9a8020b0057c0299641e060005510e9d40417001729350f40e07009ad9211942a0700104f2d14c0a050007d93d01c0e0704341911154a20900055f3d0240a050001872916c02010002403c81406120008d8179c4060200027f3d0240603011a210c9cc3c0f0065913191424090004013d0140a05002ba13b8581e090006b833904060a0001a81d9ac02020000d83b86c0206000ea73310c0a01000130368dc0202008e11368146c090000473d00c02010000293d0040201011a210b9cc3c0f0001c13c83c04010013870d1dc0a010025ef2f13412030000ef3a88802010000d13b86802010001802a95c02060004c83a884060600aaff2f12432050008d8169c40602000121390a4020b011a210a9cc3c0f00036f358e40409002bd92f92c14050000883c82c02020000813c81802090001003989c02020057c0289641e06000b493b85c0c030013880a9dc0a0a0005f1370cc0603000f872f12c0a0f0001a81c9ac02020009000f9d406060000d83c8040606051e1004914c6060013870b1dc0a010000c93c80c04030003293889c04130008672099806030005103989406060008d8159c40602051e1002914c6060003d03b8540602051e1001914c606051e1000914c6060013e8378b40e0e0001a01f99c020201d4d92f8648c05004640338e41e160004a03689c0222005469388782a150434190d154a209009ad91f1942a070099511f18c2a150055f11c9a41c07001387091dc0a01003d0f358d41c0701e24f2f0c472030005d82296c0226000130358dc0202008e11358146c090008d8149c406020003a73290404050003213b838060904690f108e8be1f001b113b0341a0d0057c0279641e060001912915c020b0000a13b8380207002bd92e92c14050001c13b83c04010000ef398880201005f501b9a41e0a0000d13a86802010004c83988406060434190b154a2090008983a85c0a0a (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_8 : ∀ i : ℕ, i < 256 → A (8*(2048+i)+7) :=
  certified_block 2048 0x003057191f4120f0007593793806030003a73b90404050008d8259c406020013e83f8b40e0e0065913991424090057c0329641e060011ef2d1840a1d0000d14286802010003204380c0a0a0000884382c02020001a8299ac02020009a00aa14060e000f014180c1c1f0000ef4188802010003a84284406120004a03e89c02220004c841884060600c7a73513c36090038271b9ec14050000d84380406060091904085c42020001403d8dc020a0000a94304402010006b73b10406090006ef4303c0a05000900219d406060001803395c020600231f3a9081209000fc93f8b40c0300009f4303c02030001a02b99c020200104f3514c0a050001004089c02020001303d8dc02020009870f20c06090003d0428540602000b09408980a0500a8c93f83c54030025ef3713412030008d8249c406020007d94301c0e07000f6f3f8ac0c090001193f0bc020100aaff371243205002bd93792c14050038271a9ec140500027f430240603003057171f4120f00146910a080a050013871f1dc0a010006b83a904060a0001a8289ac020200005f4301402050030601a97c124e0008672b99806030001714300c06030001c81a9ec02060000474300c0201000029430040201002ba1418581e090003a73a90404050001313d0dc02050000d84186c02060001c14283c04010012c1428141c010009a001a14060e0009a000a14060e0001873116c020100b0df398f8360901d4d9378648c05005100408343612003827199ec1405051e101c914c6060000d14186802010055f1289a41c070008d8239c406020000884282c02020001713514402030000ef4088802010014690ea080a050003a84184406120004c84088406060001c8199ec020601e24f370c472030091903f85c42020017293b0f40e07000b494185c0c030021b00ea040e0e002679408541c150000c94280c04030009001f9d406060001a8279ac0202000777418180e15001081331540a050001303c8dc02020003e74185806030001003f89c02020008672a99806030012d84184c1206002bd93692c140500a8c93e83c54030003d04185406020038773b8b41c230001b7279a8020b0057c0309641e06001661309340c2f0014690ca080a050001c8189ec02060006b839904060a0013871d1dc0a010008d8229c406020013881c9dc0a0a00018736928020d000240418140612000ea73910c0a010001a02999c020200036f3b8e404090065913791424090003a7399040405000b914101c1215003827179ec14050009001e9d40606000321418380609000d97410540e0701d4d9368648c0500b0df388f83609000f1f408680e070000d84086c02060013e83d8b40e0e0001c14183c04010012c1418141c010001c8179ec02060011f83191c0a32000961418280e070009870520c060900104f3314c0a05014907368e454150021b00aa040e0e0000d14086802010008672999806030008f71f1cc060f0003204180c0a0a0000ef3f8880201003827169ec14050008d8219c406020004c83f88406060025ef3513412030091903e85c420200146908a080a050434191d154a209001ce72d17c0e07000b494085c0c030000d8418040606000fc93d8b40c030000a94104402010000c94180c04030001a02899c02020032193f0741e0f0003394100c0a0f0001003e89c02020003e740858060300009f4103c02030007593493806030001872f16c02010002c74102c06090013871b1dc0a010001193d0bc02010001e109204020b0001a8259ac020200146905a080a050011093f0840e07000ab8408340e0e0007d94101c0e070005103e894060600055f410240a050003a73890404050001803095c02060008d8209c4060200027f410240603001e6f251a40e150008672899806030001713314402030021b004a040e0e00146901a080a0500005f410140205000261251a40215003827149ec14050001714100c0603002ba13f8581e090000474100c020100002941004020101e24f350c472030000a1408380207001081311540a050001c14083c04010012c1408141c010001a02799c02020001c8149ec0206000961408280e070057c02e9641e06000469408180a0b001729390f40e070000d13f86802010001e103204020b000d61398d80a190000ef3e8880201002bd93492c14050000884082c02020004c83e88406060008d81f9c40602003d0f3a8d41c0700248f3f84c1c07004640388e41e160001303a8dc0202000759339380603000b493f85c0c030001193e878020d001387191dc0a01005f50249a41e0a00018734928020d0000c94080c04030001003d89c02020002b7390dc021900a8c93c83c54030003e73f8580603000b093d8980a05000ea73710c0a010012d83f84c12060055f1249a41c0701d2d7348887e150003d03f85406020003a73790404050001913b8b8021100036f398e404090024093f03c1e0f0001a02699c02020001c8129ec02060001912f15c020b001ce72b17c0e07002007370d412270008d81e9c406020001a8239ac02020304112c8c49c09003827119ec14050063511b9c81e0f0057c02d9641e060002980e9ec0216051e1015914c60601d7182197c5a1e0013e83b8b40e0e0025ef331341203000d973f0540e07002250378fc1206000f1f3e8680e070000d83e86c0206 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_9 : ∀ i : ℕ, i < 256 → A (8*(2304+i)+7) :=
  certified_block 2304 0x0000ef4588802010000c94780c0403006ed703a381e050000a9470440201030411368c49c090006ef4703c0a050014691da080a05006ed701a381e050001a03199c0202000cf947024120900009f4703c0203000ea73f10c0a010001873716c02010001803895c02060007d04684c0a0a0012d84684c12060008d82b9c40602002059271dc0e070003d0468540602000d2f418d80a0f000947450640a190007d94701c0e070049e74505c2a110001004489c02020396f13088cc40700b0df3e8f83609001387271dc0a0100027f470240603017c913b8f85a0f00233805a340e0e0009cf0f22c0603001109450840e0700086731998060300005f4701402050001c8239ec02060014691ca080a05000130418dc02020005104489406060000474700c02010000294700402010134d03981ca212008e1113a1c240900231f3e90812090021b01ca040e0e0000a146838020700618f2b9b81e0f0001c14683c04010012c1468141c010009e10723406030000d84586c0206000961468280e07000597430b406090057c0369641e06001661369340c2f00c7a73913c36090133ef08a243c09002647330340e610001a03099c02020009cf0d22c06030000884682c02020000d145868020100510044834361200db413f0944a250014691ba080a050500910e8690e0f0006b83e904060a000131410dc02050025ef3b13412030009e10323406030000ef4488802010055f12e9a41c07002bd93b92c14050000c94680c0403000b494585c0c030015df092140a2b0003a73e90404050133ef05a243c09001a083a9340e0e008e1111a1c24090091904385c4202001249438980e0b0008673099806030003e7458580603002edf4309c1a0d0065913c91424090012d84584c12060007593a938060300b0df3d8f836090003d0458540602000140408dc020a000fc9428b40c030001004389c0202003827219ec14050001a82d9ac020201d2d73b8887e15000b09438980a0501d4d93b8648c050134d03881ca2120017293f0f40e0700a8c94283c54030001e11b204020b000130408dc0202001387251dc0a010001c8219ec020600231f3d90812090001a02f99c02020057c0359641e06000d61448081e19001388249dc0a0a000321458380609007c393d1042a07008e110fa1c240901e24f3b0c472030009a014a14060e000171391440203002ba1448581e090001c14583c04010012c1458141c010009cf0722c0603001ce73317c0e070001873516c02010002400fa1c021205ef11138b4fc09002e313694c14190001803695c0206003827209ec1405008e110ea1c240900036f3f8e404090016c73f0ec0e070000d14486802010009cf0522c06030013e8418b40e0e0008984485c0a0a0032c906a28120b0013614502c160b000ea73d10c0a010001c8209ec02060000ef4388802010001a82c9ac02020000d84580406060004c843884060600146918a080a050008d8289c406020000a94504402010007593993806030006ef4503c0a050091904285c420200010f4308c020b00b0df3c8f83609000cf945024120900009f4503c02030003e74485806030001a02e99c02020002c74502c06090012d84484c120601d4d93a8648c05000fc9418b40c030003d04485406020001004289c02020057c0349641e060006b73d10406090007d94501c0e07000b09428980a0500055f450240a050003071b1f402190001303f8dc020200c7a73713c360900027f4502406030001c81f9ec02060000f9430840209000401450140a05000119410bc020100051042894060600005f450140205001387231dc0a010002400ba1c02120001714500c0603000900249d406060000474500c020100002945004020100104f3714c0a0502e6772a9587e150001a82b9ac02020025ef39134120300117f311740a1b0001c14483c04010012c1448141c010009a010a14060e00146916a080a05000961448280e0700036f3e8e40409000469448180a0b05ef110f8b4fc090008f7251cc060f0001313f0dc0205008e1108a1c24090013e8408b40e0e0000d14386802010000884482c02020001c81e9ec02060008984385c0a0a000759389380603017c91388f85a0f0065913a91424090000ef4288802010055f12b9a41c0700248f4384c1c070004c84288406060000d84480406060004a03f89c0222000b494385c0c030000c94480c04030091904185c420201d4d9398648c0500167743004360900011942878020d008e1105a1c240900087033954061e0038271d9ec14050003e743858060300024006a1c02120008d8269c406020008672d99806030009871320c06090001873316c02010001a82a9ac020200017137144020300217f151f40e230001303e8dc02020001c81d9ec020600a8c94083c540300146914a080a050009a00da14060e002059211dc0e07000f6f408ac0c090012df271bc0a0d01d237051ec52290001b72a9a8020b000510418940606051e101f914c60600024001a1c021200024000a1c0212001387211dc0a010001a02c99c02020001e115204020b002bd93892c1405001081351540a050038271c9ec14050005f13f0cc0603006351239c81e0f002ba1428581e0900146913a080a05000f1f428680e070001c14383c04010012c1438141c01000ea73b10c0a01 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_10 : ∀ i : ℕ, i < 256 → A (8*(2560+i)+7) :=
  certified_block 2560 0x0001714b00c0603000fc9478b40c030000474b00c02010000294b00402010001a03699c02020000f94908402090001a8349ac0202000ea74310c0a0100923714a3c24030001994985802130001713f1440203006ed716a381e050001c14a83c04010012c14a8141c01000f6f478ac0c090006f84290406160009e1192340603002bd94092c14050009002e9d40606000119470bc020100bad005a4c2a0e0020592d1dc0e07000130458dc02020057c03b9641e060003204a80c0a0a0000884a82c02020000814a8180209002250438fc12060008673699806030055f1349a41c070000d149868020100146924a080a050006b7431040609006ed715a381e050009cf1b22c06030001803c95c02060001e125204020b0007593f93806030000c94a80c040300248f4984c1c070001873b16c0201000f81490042a150008d8309c406020000ef488880201000298289ec0216051e102b914c6060010813d1540a0500923712a3c2403003827299ec1405002d90309bc1212001677490043609001ce73917c0e070003e749858060300036f448e40409000131450dc02050012d84984c120600cf3f37154362d0091904785c42020001a03599c02020001c8299ec020600038f3f124021d0064194706432190002401da1c02120006b842904060a0009e117234060300923711a3c24030004ff438d4041f00146923a080a05000711448b806210001004789c02020434192d154a2090133ef17a243c09000fc9468b40c030003a7429040405006ed713a381e05009ad9351942a07000d48448dc0a0a000630448d406120396f13488cc4070025ef3f1341203000b914901c121500a8c94683c540300086735998060300051047894060600aaff3f1243205000f6f468ac0c090001c14983c04010012c1498141c0100104f3d14c0a05003827289ec14050008d82f9c40602000130448dc02020000d84886c0206006ed712a381e05002250428fc12060001803b95c020600ad573d12c3219000f873f12c0a0f0092370fa3c24030000884982c02020007593e9380603017c913e8f85a0f00146922a080a050000d148868020101d2d73f8887e1506b6c0048ecfa3201d4d93f8648c050051004783436120005f1450cc06030001a8329ac02020032c918a28120b0001a03499c02020000c94980c04030092370ea3c2403007c39411042a070000a9490440201000b494885c0c030006ef4903c0a050013872b1dc0a010003394900c0a0f0000d149024020d00036f438e4040900009f4903c0203000298269ec021601e24f3f0c472030003e748858060300011947878020d0092370da3c24030091904685c4202003827279ec1405051e1029914c6060003d04885406020055f1329a41c070007d94901c0e070001713d144020300086734998060300146921a080a050008d82e9c406020049e74705c2a11000ea74110c0a010001004689c0202000f4f3f1240a0d000fc9458b40c03000240488140612000b09468980a0500005f490140205014b59410bc5a0f001109470840e070001714900c06030000f94708402090000474900c02010000294900402010092370ba3c24030009002b9d406060001803a95c0206000f6f458ac0c090001873916c02010000a14883802070434192b154a209000119450bc02010012c1488141c01002ba1478581e090007593d93806030001a03399c02020000d84786c0206000469488180a0b0010813b1540a0501d2d73e8887e15003827269ec140500146920a080a050026b03a93c1222051e1028914c6060000884882c020200923709a3c2403005027430cc22110000d14786802010133ef12a243c090021b020a040e0e0009cf1522c06030001c8269ec02060023380fa340e0e0396f13288cc40700923708a3c24030008d82d9c406020009e11123406030000c94880c04030000ef468880201000867339980603000b494785c0c030004c846884060600923707a3c2403001149371740a0f01ad973713c5a19002059291dc0e070016774700436090023380ea340e0e0009002a9d406060003e74785806030091904585c42020007d04784c0a0a0012d84784c12060014691fa080a05001387291dc0a010003d04785406020003a7409040405030411378c49c09002bd93d92c140500641f410e426130001a8309ac0202006ed70aa381e050001004589c0202000fc9448b40c0300923703a3c24030200cf0b204562b0001a03299c020200923702a3c24030009e10f234060300923701a3c24030009cf1322c0603006ed709a381e0500a8c94483c5403005f50309a41e0a0023380ca340e0e0007593c9380603000510458940606002250408fc1206000130428dc02020133ef0fa243c090008d82c9c406020000a14783802070001913915c020b0001c14783c04010012c1478141c010030e71d1fc1221000f1f468680e070000d84686c0206006ed707a381e05000469478180a0b0008673299806030009871d20c06090001e11f204020b004640408e41e16007c393f1042a07003827249ec14050000884782c02020000814781802090000d1468680201005469448782a1501e24f3d0c47203006ed705a381e05051e1026914c60600057734974041d00b32804a1c2a2a0057c0379641e060001713b144020300248f4684c1c07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_11 : ∀ i : ℕ, i < 256 → A (8*(2816+i)+7) :=
  certified_block 2816 0x0001c8309ec02060000ef4c8880201008e1126a1c24090116c102a6836090004c84c8840606002250478fc12060001714314402030014692ba080a050133ef22a243c090092371ea3c24030001ff0da6802070065914591424090003d04d85406020035790f2641209000261391a402150009a028a14060e00e0e7468b84623000ab84d8340e0e00618f369b81e0f0091904b85c420200020808a6c020a000a29172540609051e1031914c6060001ff0ca680207006ed71fa381e050064194b0643219000131490dc020500036f488e4040900020807a6c020a000900339d4060600351f1325c12030001004b89c020201d4d9448648c050057c03f9641e060001a03a99c0202000b094b8980a050032c923a28120b0038272f9ec1405000fc94a8b40c030092371da3c24030001c14d83c04010012c14d8141c010009cf2322c06030008d8359c406020001a8389ac02020005104b89406060001ff0aa68020700a8c94a83c54030001c82f9ec0206000149470fc0207001081411540a05000f6f4a8ac0c090001873f16c02010000884d82c02020000814d81802090003a74690404050001ff09a680207005f50389a41e0a0008673a99806030396f13988cc4070023381fa340e0e0000d14c8680201003d0f488d41c070000d84d80406060008984c85c0a0a000130488dc02020000c94d80c04030055f1389a41c070092371ca3c24030051004b834361200248f4c84c1c070000a94d044020100618f359b81e0f0006ef4d03c0a05000b494c85c0c030025ef431341203002250468fc12060000ef4b888020100009f4d03c0203000c404c8440e0e0005f1490cc06030002c74d02c0609001537271fc0a290003e74c85806030038272e9ec1405006ed71da381e050012d84c84c12060013e8498b40e0e0001194b878020d0003d04c8540602001329448dc0c2d00055f4d0240a050001a03999c020200218f4b084160b0091904a85c420200027f4d02406030008d8349c406020290b70f23c6207001387311dc0a0100036f478e404090001a8379ac020200005f4d0140205007c39451042a070012df351bc0a0d0001714d00c06030001803f95c02060000474d00c02010000294d0040201002f814a83c241f0004a04889c02220009cf2122c06030011094b0840e07000fc9498b40c030000f94b0840209006ed71ca381e050000a14c83802070008673999806030001c14c83c04010012c14c8141c01051e102f914c60601e24f430c4720300a8c94983c5403000d48478dc0a0a0092371aa3c24030039d14b04c26130003a745904040500351f0d25c1203000ea74510c0a0104690f328e8be1f0003204c80c0a0a0000884c82c0202000119490bc02010009a025a14060e00146928a080a05003d0f478d41c070003294989c04130001e129204020b0000d14b868020100017141144020300181f12a280a370000d84c80406060001c82d9ec0206002bd94292c14050000c94c80c040300b0df448f836090005d83a96c0226002250458fc1206018831430cc62150008d8339c406020001a03899c0202000b494b85c0c03002e494b04422110000ef4a88802010013a14b83c140f005027470cc22110001a8369ac02020030572b1f4120f0059c816a3c1a1a0057c03d9641e060003e74b85806030013e8488b40e0e00231f4490812090012d84b84c12060001194a878020d0007594193806030003d04b8540602051e102e914c60601d4d9428648c050091904985c4202006ed71aa381e0500351f0925c12030304113c8c49c090396f13788cc4070008673899806030009cf1f22c06030038272c9ec14050001873d16c020100618f339b81e0f0010813f1540a05000900309d406060001004989c02020021b027a040e0e008e1121a1c2409005f01478842c21000b09498980a05000fc9488b40c0300351f0725c12030153bf311a4462300a998448e43612000149450fc0207000d614a8081e190000a14b8380207000d974b0540e070001c14b83c04010013872f1dc0a01006ed719a381e05000140468dc020a0009614b8280e0700351f0525c12030008d8329c40602000f1f4a8680e070000d84a86c02060000ef4b044020d000a29291ec06210006f84390406160001a03799c02020000884b82c02020025ef411341203000130468dc02020001a8359ac020200351f0125c12030001df450ec02130000d14a868020100bad00ca4c2a0e001729450f40e07002250448fc12060000d84b80406060002982a9ec02160051004983436120000c94b80c04030009e11b234060300923716a3c2403005f50359a41e0a0000a94b04402010005f1470cc0603000b494a85c0c030000ef4988802010009002f9d406060000d14b024020d00075940938060300009f4b03c02030009872520c06090055f1359a41c0701d4d9418648c050003e74a85806030002b7450dc02190007d04a84c0a0a0012d84a84c1206007c39431042a0700010f4908c020b0003d04a85406020091904885c4202001249488980e0b00923715a3c2403006ed717a381e05000a2909254060900bad009a4c2a0e00027f4b0240603001159488880e130008d8319c406020004014b0140a050013882d9dc0a0a01e24f410c472030001004889c02020004b04980c0a1e00bad008a4c2a0e (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_12 : ∀ i : ℕ, i < 256 → A (8*(3072+i)+7) :=
  certified_block 3072 0x0009e12923406030001c8359ec0206001388379dc0a0a0000d15086802010000c95180c04030001a83d9ac020201d4d9488648c05009ad93f1942a07000d484c8dc0a0a0005bf0ca8404010009a02ea14060e0000a951044020100248f5084c1c070006ef5103c0a050051594d8184623000900389d40606000b495085c0c03000cf951024120900009f5103c02030008d83a9c40602003d0f4c8d41c070005bf0ba84040101df2f1525c4e130000ef4f8880201008e114c8146c090003e75085806030004c84f884060600923725a3c24030012d85084c12060007d95101c0e07002e314494c14190003d05085406020005bf0aa84040100146930a080a050001194f878020d00027f5102406030005f14d0cc0603001de104a840c11000401510140a050133ef28a243c0900117f411740a1b00005f5101402050005bf09a840401003827349ec14050091904e85c42020290b71d23c62070000475100c02010000295100402010001874316c0201011a21369cc3c0f0049e74f05c2a110005bf08a840401000321508380609002bd94792c14050001c8349ec02060025ef4713412030001004e89c02020000a15083802070046404a8e41e160001c15083c04010012c1508141c010000f94f084020900231f499081209000961508280e0700923724a3c2403000469508180a0b0005bf06a8404010009872f20c06090016c74b0ec0e070035791926412090009cf2922c0603000900379d406060005bf05a840401006ed725a381e05007c39491042a0700a8c94d83c5403050091298690e0f0005bf04a84040101d4d9478648c05000f6f4d8ac0c090007594693806030005bf03a8404010000d85080406060000d14f86802010005bf02a8404010000c95080c04030005bf01a8404010001194d0bc020100ad574512c32190055f13c9a41c0705ef112c8b4fc090116c112a68360900248f4f84c1c070188a9449085a1b0057c0429641e060003a7499040405000b494f85c0c03000f814f0042a1501df2f1125c4e13000ea74910c0a0100923723a3c24030290b71b23c62070000ef4e8880201001149411740a0f0001ff16a6802070003e74f85806030001c8339ec02060007d04f84c0a0a0012d84f84c12060116c111a6836090001a03d99c02020003d04f8540602030411418c49c090001194e878020d0004894e848061b0134d04481ca212002250498fc120600357917264120900b0df488f83609000551359d404170001c13d19c020d000a291d25406090091904d85c42020012494d8980e0b002bd94692c1405051e1034914c6060001a83b9ac0202018831470cc62150014692ea080a050011594d8880e1301df2f0f25c4e13009ad93d1942a070003214f83806090008f7371cc060f0001004d89c020200923722a3c240300036f4a8e404090000a14f8380207000b094d8980a050001c14f83c04010012c14f8141c01002059351dc0e070116c10fa683609000fc94c8b40c03001b114f0341a0d0004694f8180a0b003827329ec14050001ff14a6802070005104d894060601d4d9468648c05001387351dc0a010000d84e86c02060000884f82c02020290b71923c620700351f1925c12030002814493802170009e12523406030001c8329ec02060006b848904060a0009872d20c06090057c0419641e06000149490fc02070000d14e868020100618f389b81e0f001388349dc0a0a0000c94f80c04030001804295c02060001ff13a6802070003a748904040500923721a3c24030001674f00406110000a94f04402010051004d83436120006ef4f03c0a050001304a8dc0202000b494e85c0c0300020810a6c020a051e1033914c60600009f4f03c0203008e1128a1c24090000ef4d8880201006ed722a381e050021b02da040e0e0004c84d88406060003e74e85806030001a83a9ac02020001ff12a6802070012d84e84c12060005f14b0cc0603002250488fc12060003d04e854060200055f4f0240a050002080fa6c020a0133ef24a243c09002bd94592c140500027f4f0240603003827319ec14050065914691424090004014f0140a050091904c85c420200aaff45124320500005f4f014020500351f1725c1203001ce73f17c0e070001714f00c0603004640488e41e160000474f00c02010000294f00402010055f13a9a41c0700217f4b004462300036f498e404090001004c89c02020091ff3b8743c5f000f874512c0a0f0072a7450dc2a31000b094c8980a0500104f4314c0a050000f94d08402090001c14e83c04010012c14e8141c010001e12d204020b0001ff10a6802070009614e8280e070002814393802170004694e8180a0b0005104c89406060009cf2522c06030021b02ca040e0e0009e12323406030000d84d86c02060006b847904060a0000884e82c02020001804195c0206000900349d406060092371fa3c24030084b14889c3427000140498dc020a0001ff0fa68020701df2f0325c4e130001194b0bc02010000d14d86802010000d84e80406060003294b89c0413000ea74710c0a010000c94e80c04030008d8369c4060200351f1525c12030009872b20c0609000130498dc020200248f4d84c1c07014b59470bc5a0f009ad93b1942a070001ff0ea680207000b494d85c0c03001387331dc0a010008673b9980603 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_13 : ∀ i : ℕ, i < 256 → A (8*(3328+i)+7) :=
  certified_block 3328 0x00d4390ea942c0b000f1f538680e070000d85386c0206000867439980603000fc9518b40c030001804895c0206001661479340c2f0001a8419ac02020000d85480406060004a05089c0222001081491540a050000c95480c04030065914c91424090000d153868020100d4390da942c0b002bd94b92c14050016c74f0ec0e07000f6f518ac0c090005bf19a8404010025ef4b1341203005f50419a41e0a0009a033a14060e000ab011a9406060009873520c0609003827399ec1405003579232641209000b495385c0c03000119510bc02010001874716c02010013a15383c140f0055f1419a41c07000c40538440e0e000777538180e150008d83e9c4060200146935a080a050003e75385806030000ef5288802010009003c9d4060600351f2525c12030004c85288406060092372ba3c24030003d0538540602006ed72ca381e050005bf18a84040100bf371ea682a150001304f8dc02020001a04299c020200011952878020d051e103a914c6060003a74d90404050032c92fa28120b00057744974041d00104f4914c0a050116c11ea6836090086474f0b43219000ea74d10c0a010026170f2940e070225870da7c54150036e115284121500a560389cc2a2a0091905185c42020020593b1dc0e070009cf2f22c0603001ce74517c0e0701e24f4b0c472030500912f8690e0f0050274f0cc22110005bf17a840401000b915301c12150001c15383c04010013873b1dc0a01002edf5109c1a0d0001005189c0202000961538280e0700bf371da682a15000469538180a0b000b09518980a050001804795c0206000121510a4020b0396f14188cc4070006b74d1040609003827389ec14050000885382c02020092372aa3c24030009e12d2340603000fc9508b40c03006ed72ba381e0500146934a080a050065914b914240900024030a1c02120005bf16a840401000ab90b294060f0001c8389ec020600231f4c908120900a8c95083c54030008d83d9c406020000d15286802010009003b9d406060001714914402030008985285c0a0a00bad025a4c2a0e00064f01a9404190001914715c020b0000a953044020100d43901a942c0b0006ef5303c0a05051e1039914c6060003395300c0a0f0026170b2940e07000b495285c0c0300009f5303c020305ef11318b4fc090005bf15a8404010002c75302c0609000c40528440e0e01d4d94a8648c050006b84c904060a0001494d0fc02070000ef51888020100057743974041d0007594993806030004c85188406060009a031a14060e00055f530240a050001304e8dc020200923729a3c24030003a74c904040500027f530240603002617092940e07006ed72aa381e05000401530140a05000e075088c0c15001de112a840c110005bf14a84040101df2f1b25c4e13009ad9411942a070001a83f9ac0202003827379ec14050000475300c02010000295300402010116c11ba6836090091905085c42020017294d0f40e070032c92da28120b002617072940e070003215283806090057c0459641e06000ab007a9406060001804695c0206005f503f9a41e0a0000a1528380207000ab901294060f0001c15283c04010005bf13a8404010009cf2d22c0603001109510840e070008d83c9c40602000b09508980a05000469528180a0b0055f13f9a41c07000ab005a9406060008f73b1cc060f0002081ca6c020a051e1038914c606002bd94992c14050000885282c020200923728a3c24030025ef4913412030001874516c0201000ab003a940606005f014e8842c21006ed729a381e050005bf12a84040100bad023a4c2a0e00a8c94f83c54030000d85280406060001675106c02110001a04099c02020000d15186802010007114d8b8062106b6c0258ecfa320008985185c0a0a007c394b1042a07001de10fa840c11001a08489340e0e000a29232540609001387391dc0a010001194f0bc02010001e133204020b01d4d9498648c050005bf11a840401000b495185c0c03003827369ec14050007594893806030013a15183c140f002e4951044221100104f4714c0a05000777518180e1508dd39078dd340b0000ef5088802010003e75185806030008674099806030001304d8dc02020001c8369ec020600ad574712c321908dd39068dd340b0003d05185406020005bf10a8404010396f13f88cc407002679508541c1500011950878020d0001b73e9a8020b01e24f490c472030014503c98c0a32000900399d406060057c0449641e060008d83b9c406020035791d26412090001804595c0206051e1037914c606008e112da1c24090091904f85c42020055f13e9a41c070005bf0fa84040100a560359cc2a2a08dd39018dd340b04341939154a209000321518380609002b084098c1212000f4f491240a0d0002402da1c0212002edf4f09c1a0d0000a15183802070001004f89c02020001c15183c04010012c1518141c01000d97510540e07000b094f8980a050005bf0ea840401018831490cc621500146931a080a050001a03f99c020200017147144020300020819a6c020a000fc94e8b40c0300923726a3c2403003827359ec14050000885182c02020000d85086c0206007f3f4885c3c4100018748928020d000aef01284061b0005bf0da84040100a8c94e83c54030133ef29a243c0905ef112e8b4fc09 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_14 : ∀ i : ℕ, i < 256 → A (8*(3584+i)+7) :=
  certified_block 3584 0x002ba1568581e09021ddf3f0649a5b000f1f568680e070000d85686c02060005bf22a8404010001b7459a8020b0000d85780406060009a038a14060e00104f4d14c0a050000c95780c04030014693aa080a05000fc9548b40c0301e24f4f0c4720300021812aac02020000d1568680201000b370faa8061b0055f1459a41c0700923731a3c24030009cf3522c06030000a957044020100a8c95483c54030006ef5703c0a050a46e10b155262300248f5684c1c07000f6f548ac0c09000ab01ca94060600009f5703c0203000b495685c0c030001a04699c02020002c75702c06090013a15683c140f00021811aac0202000c40568440e0e0116c126a68360900021713aa80205001ce74917c0e070003e75685806030007d95701c0e070005bf21a84040100055f570240a050000ef558880201000a292d25406090003d056854060200027f57024060300020827a6c020a0133ef33a243c09000401570140a0508dd391d8dd340b00021810aac020200005f57014020500175712aa80a0500011955878020d0001715700c060300021712aa802050000475700c02010000295700402010032c934a28120b000149510fc0207000130528dc02020009873920c06090026171b2940e0700218f55084160b0001a8449ac0202006ed731a381e050002180faac020201d4d94e8648c0500923730a3c24030091905485c42020005f1530cc060300bad02ca4c2a0e0001c15683c04010005bf20a84040100432f5504c2a150020593f1dc0e070007594d9380603005f50449a41e0a000469568180a0b0005a9538a80615000d61558081e190001005489c0202000ab01aa9406060000f95508402090013873f1dc0a010000885682c020200008156818020900175710aa80a05002ba1558581e090002814c938021700021710aa802050000d85586c020600024035a1c0212001789052ac0a190039d15504c26130002180daac0202001de11ea840c11000fc9538b40c030000c95680c04030008d8419c406020001a04599c020200233831a340e0e0000d15586802010017570faa80a0500036f518e404090005bf1fa84040100a8c95383c5403004640508e41e160002180caac02020009003f9d40606000f6f538ac0c0900248f5584c1c0700b32830a1c2a2a0106ef31224361b006ed730a381e05000b495585c0c030092372fa3c240300231f4f90812090017570eaa80a050051005483436120002180baac0202000119530bc02010001e139204020b00020825a6c020a0003e75585806030025ef4d1341203051e103d914c6060000ef54888020100167755004360900064f15a9404190003d05585406020002180aaac02020001a8439ac0202000ab018a940606000b3702aa8061b0002170daa802050005bf1ea840401002679548541c1500011954878020d003d0f518d41c0700351f2925c120300021809aac02020001874916c0201008e11518146c090001b7439a8020b0017570caa80a050116c123a683609000fb94c9180a230002170caa8020503a92023a247e2a00021808aac0202000321558380609008647510b432190091905385c42020009e13123406030055f1439a41c070000a1558380207000ea74f10c0a010001c15583c04010012c1558141c010002170baa802050032c932a28120b00104f4b14c0a050092372ea3c24030008d8409c406020001005389c02020005bf1da840401002f815383c241f0017570aaa80a050001a04499c020201e24f4d0c472030000885582c02020009003e9d406060009873720c06090009a035a14060e000f1f548680e0700021804aac02020011ef451840a1d00175709aa80a0500051053894060600021803aac020200021709aa802050006b74f104060900021802aac02020000c95580c040300021801aac020200021800aac02020000d1548680201005f01518842c2100a8c95283c540300021708aa802050057c0489641e0600d43912a942c0b0000a95504402010003a85484406120005bf1ca84040100248f5484c1c07002bd94c92c140500021707aa802050001a8429ac020200009f5503c02030099e95107c3e1f00175706aa80a050002c75502c06090396f14388cc40700021706aa80205002617152940e0700064f11a9404190013873d1dc0a010003e754858060300d43911a942c0b0000ef5388802010012d85484c120600055f550240a050004c85388406060003d054854060200021704aa8020500027f550240603011a213c9cc3c0f0001494f0fc020700351f2725c12030018b14d1140e1500175701aa80a050005bf1ba8404010009cf3122c060300021701aa802050001715500c060300d43910a942c0b0000475500c0201000029550040201017c914b8f85a0f00020822a6c020a0046a1530542a15000bd030a14062a0005f1510cc06030001c83a9ec02060091905285c42020001a04399c020200146936a080a0500bf3720a682a150049e75305c2a110000a154838020700432f5304c2a150001c15483c04010012c1548141c010133ef2fa243c09002617132940e07051e103b914c6060001005289c0202001109530840e070005bf1aa8404010000f9530840209000b09528980a0508dd39158dd340b0092372ca3c2403006ed72da381e050000885482c0202000081548180209 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_15 : ∀ i : ℕ, i < 256 → A (8*(3840+i)+7) :=
  certified_block 3840 0x006351459c81e0f007c1f07ac81e190a6ac81c96d220e000510588940606006ed737a381e050002181daac02020000d15986802010002403ba1c021202feff012b4660d000fc9578b40c03008ef8548cc321e00da8f13abc2c070007595193806030008d8469c406020001914f15c020b0002171eaa802050001e13f204020b06b6c0348ecfa320008674a9980603000b495985c0c03002d90469bc1212000ab024a940606000f6f578ac0c09007c1f03ac81e190014693ea080a05000777598180e15007c1f02ac81e19002e495904422110003e75985806030009a03ca14060e00da8f12abc2c070012d85984c1206001388439dc0a0a000900449d406060002181caac02020000ef5888802010001a8489ac02020032c939a28120b0004c8588840606000ab8598340e0e0116c12ca6836090200cf37204562b0017571daa80a0509cf71129ecfc07003827419ec14050002171daa8020500011958878020d000597570b4060900da8f11abc2c07005f50489a41e0a000140558dc020a000ab923294060f050091398690e0f00064f21a9404190009cf3922c06030001c8419ec0206002bd95192c1405000ab023a9406060009cf5782c0c27006ed736a381e05051e1042914c60609cf71119ecfc070001c15983c04010012c1598141c010001804e95c02060091905785c42020010814f1540a0500923735a3c24030001a04999c0202002059431dc0e070057c04d9641e060017571caa80a0508dd39248dd340b000d61588081e190002171caa802050005bf27a8404010000815981802090001005789c0202001387431dc0a010009873d20c06090003073f1f40219000b09578980a05005a87489781e2d0008d8459c406020000d85886c02060000d85980406060014693da080a05000ea75310c0a010000c95980c04030002181aaac02020001ff2da68020700051057894060600086749998060300075950938060309cf710f9ecfc070000d15886802010001874d16c020100153f550cc0e150008985885c0a0a0000a9590440201002007530d412270006ef5903c0a05000131550dc02050003395900c0a0f00248f5884c1c0700a8c95683c540300009f5903c0203000551429d404170001a8479ac0202003827409ec140500da8f0dabc2c0700b0df528f836090006b7531040609006ed735a381e050005bf26a84040100021819aac020200ad574f12c32190003e758858060304341943154a20900055f590240a0500923734a3c2403005f50479a41e0a0961910f1fcf20b0000ef57888020100024039a1c0212000f4f511240a0d000401590140a050116c12aa68360900231f52908120900005f59014020500351f2f25c12030055f1479a41c070001715900c0603000630548d406120000475900c0201000029590040201002617212940e07002bd95092c1405000b3716aa8061b00bad030a4c2a0e00021818aac02020001a04899c02020001804d95c0206001ce74b17c0e07003d0f548d41c0700218f57084160b00da8f0aabc2c07000130548dc020209cf710b9ecfc070000a15883802070032c937a28120b0001c15883c04010005bf25a840401001249568980e0b0001714f144020300021719aa802050005f1550cc0603000469588180a0b0026b04d93c1222000ab020a94060600bf3729a682a150003a752904040501d4d9508648c05001109570840e070000885882c02020008674899806030009cf3722c0603000fb94f9180a23000b09568980a0509cf71099ecfc070001914d15c020b000f1f578680e0700923733a3c24030007594f93806030000d85880406060304114b8c49c090039d15704c26130000c95880c04030005105689406060001a8469ac020200021718aa8020500618f449b81e0f000fc9558b40c030000d15786802010001c83f9ec0206001de123a840c1100da8f05abc2c0700021816aac02020002814e93802170005bf24a8404010003a857844061200a8c95583c540300248f5784c1c0709cf71069ecfc07096191091fcf20b00da8f03abc2c07000b495785c0c030033df528941c3100da8f02abc2c0709cf71059ecfc070026171f2940e0700175717aa80a050055f1469a41c070002393323c02110009e13523406030003e75785806030009a039a14060e000119550bc02010012d85784c120600021815aac02020000ef5688802010003d0578540602044f513314ca6530001a04799c020209cf71009ecfc070021b03ba040e0e000d48538dc0a0a002bd94f92c1405006ed733a381e050001804c95c02060008d8439c406020290b72d23c620700351f2d25c12030025ef4f134120300175716aa80a050005bf23a840401007c39511042a0700021716aa8020500aaff4f12432050228f91aa84541500021814aac0202000130538dc02020003215783806090006b851904060a000900419d406060026b04c93c12220038273e9ec14050008674799806030091905585c42020001c15783c04010012c1578141c01000f874f12c0a0f01d4d94f8648c050003a7519040405000d97570540e07000469578180a0b00175715aa80a050001c83e9ec02060001874b16c02010001a8459ac02020001005589c0202000ea75110c0a010000885782c0202000081578180209000b09558980a05051e103f914c606 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_16 : ∀ i : ℕ, i < 256 → A (8*(4096+i)+7) :=
  certified_block 4096 0x00022f272a4020d0002c75d02c0609000b495c85c0c03000ea75710c0a010009e13d234060309cf711e9ecfc0700022f06ae8020100a8c95a83c54030057c0519641e060007d95d01c0e07000131590dc02050003e75c858060300022f05ae80201002250578fc12060012d85c84c120600027f5d02406030228f928a84541500022f04ae802010004015d0140a05000759549380603017c91548f85a0f0000ef5b88802010001a04d99c02020294513f95c745700022f02ae80201001c29598a8121b0000475d00c02010000295d004020100280112ad80e0700b0df568f836090005bf2ea84040100bad037a4c2a0e01e24f550c4720300021725aa802050a6ac82396d220e09cf711d9ecfc070001875116c02010059c839a3c1a1a0003215c83806090002e00badc021600104f5314c0a050001c8459ec0206051e1046914c6060092373aa3c240302feff152b4660d0001c15c83c04010012c15c8141c010009cf5a82c0c2708dd392b8dd340b0009615c8280e070032195b0741e0f009ad94d1942a070099514d18c2a150008d8499c406020091905a85c42020001ff33a68020700432f5b04c2a15000130588dc0202001387471dc0a010000815c8180209002d90499bc12120116c131a68360900b328548147e2a002bd95492c14050005f1590cc0603000149570fc02070001005a89c020200175724aa80a050000d85c8040606000f1f5b8680e070001a84b9ac02020000c95c80c04030018380cadc0a0a011a21469cc3c0f0009cf3d22c0603007c1f14ac81e190005bf2da8404010002e007adc0216008817529382a150003a75690404050001805195c02060000d15b8680201000ab029a9406060009874120c06090008985b85c0a0a0290b73523c6207000171531440203000798529440612000fc9598b40c03006ed73aa381e05001729570f40e07001ce74f17c0e0709cf711b9ecfc070055f14b9a41c07000b495b85c0c030018380aadc0a0a002617292940e0700a8c95983c540304341947154a2090001a04c99c0202002250568fc120600021822aac02020002e002adc02160003e75b8580603017c91538f85a0f00357933264120900021723aa8020500036f578e404090028010dad80e070003d05b85406020001c8449ec020600020831a6c020a0000ef5a88802010133ef3ba243c0900183808adc0a0a000119590bc02010032c93ca28120b00cb714696c34470074c15906c361b09cf711a9ecfc070016c7570ec0e070005bf2ca84040100183807adc0a0a0008674c99806030009e13b23406030023383aa340e0e0008d8489c40602000597590b40609000d2f578d80a0f00183806adc0a0a0003215b83806090500913c8690e0f00da8f19abc2c070028010bad80e07000e075988c0c1500021821aac02020065915491424090001c15b83c04010012c15b8141c010004ff568d4041f00183804adc0a0a00021722aa80205003d0f578d41c070004695b8180a0b0091905985c4202000130578dc0202008e11578146c09002bd95392c140500022f232a4020d0003205b80c0a0a0000885b82c02020000815b818020902feff0f2b4660d00146940a080a0500280109ad80e070025ef5313412030001005989c020200da8f18abc2c0700923738a3c2403002edf5909c1a0d000b09598980a050000d85a86c0206001081511540a050000c95b80c04030134d05181ca2120005bf2ba840401000121590a4020b003827439ec140500021820aac02020057c04f9641e0600051059894060600280107ad80e070000d15a8680201000f875312c0a0f08dd39288dd340b0000a95b0440201002617272940e07000fc9588b40c030001c8439ec02060003395b00c0a0f0000d15b024020d051e1044914c60600009f5b03c020300233839a340e0e00280105ad80e07000b495a85c0c03000759529380603017c91528f85a0f0013a15a83c140f002059451dc0e0700351f3325c12030500913b8690e0f0001c14b19c020d0007d95b01c0e070003e75a858060300055f5b0240a050001874f16c02010012d85a84c1206001387451dc0a0100027f5b02406030002181faac0202000f015980c1c1f0000ef598880201009ad94b1942a0700104f5114c0a0500005f5b01402050036e129284121500d43924a942c0b0005bf2aa840401010ca13523c361b0000475b00c02010000295b0040201011a21449cc3c0f05ef113d8b4fc0900923737a3c2403000d2f568d80a0f00022f212a4020d0014693fa080a05000630568d406120001a8499ac0202000900459d406060003215a83806090008c14b18c061b00010f5908c020b02feff092b4660d00218f59084160b0000a15a838020700618f479b81e0f0001c15a83c04010012c15a8141c01002bd95292c14050002181eaac0202000130568dc02020091905885c4202003827429ec14050032c93aa28120b00432f5904c2a150017571faa80a0504341945154a20909cf71159ecfc070005f1570cc06030000885a82c02020055f1499a41c07001109590840e070030575906c1e0f0001005889c0202006e0f5702c4623001ce74d17c0e070057c04e9641e06000b09588980a050005bf29a8404010000d85986c0206002617252940e070001ff2fa6802070000c95a80c040301d4d9528648c05 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_17 : ∀ i : ℕ, i < 256 → A (8*(4352+i)+7) :=
  certified_block 4352 0x003827499ec14050004c85e88406060001715714402030002405f814061200146946a080a050290b73b23c62070002182baac02020001195d0bc02010009e14123406030001195e878020d00da8f25abc2c070001c8499ec02060003215f83806090020594b1dc0e0705ef11448b4fc090057c0549641e060001a84f9ac0202000759579380603017c91578f85a0f0001c15f83c04010012c15f8141c0100b0df598f836090013874b1dc0a01000ab030a940606000e075d88c0c150004695f8180a0b004fe1132ec160b0009cf5d82c0c27000d975f0540e07005f504f9a41e0a00022f16ae802010001405b8dc020a0000885f82c02020000815f81802090091905d85c42020012495d8980e0b00618f4d9b81e0f00357939264120900231f5990812090055f14f9a41c07006ed73fa381e050005bf33a8404010000d85f80406060001305b8dc0202002ba15e8581e090000c95f80c04030001005d89c02020000d85e86c020600d4392ea942c0b0002182aaac0202000b095d8980a05030411538c49c0900022f15ae802010005a95c8a806150002614f1a402150018381aadc0a0a000307471f402190092373ea3c24030000d15e86802010000a95f04402010005105d89406060006ef5f03c0a050434194b154a2090003395f00c0a0f0000d15f024020d00086750998060300009f5f03c020300248f5e84c1c07008e1142a1c24090002c75f02c06090050275b0cc2211000b495e85c0c03050091418690e0f00022f14ae8020100146945a080a05000aef31284061b00aaff5712432050007d95f01c0e070009cf4122c060300055f5f0240a050003e75e8580603000a293b2540609051e1049914c606000ea75910c0a010008d84c9c406020002e017adc02160003d05e85406020001805495c02060026172f2940e0700005f5f0140205014b59590bc5a0f00021829aac02020000ef5d888020100022f13ae802010000475f00c02010000295f004020109cf71239ecfc070001ff37a6802070002405e81406120057c0539641e0602feff1d2b4660d00ccff1f2c42a15001de131a840c11006ed73ea381e05000759569380603017c91568f85a0f00183818adc0a0a0003215e83806090006b7591040609017a0740a08462300b0df588f836090116c135a68360900022f12ae802010008f74b1cc060f0001c15e83c04010012c15e8141c0101e24f570c4720300218f5d084160b000ab02ea9406060092373da3c24030004695e8180a0b0001a04f99c020200351f3925c12030133ef3fa243c090009475d0640a190002575b0bc02170003205e80c0a0a0000885e82c02020001875316c020102e6774d9587e1500022f11ae8020100021729aa8020500021828aac0202000f4f571240a0d0001305a8dc02020011095d0840e070009e13f23406030000d85e8040606002ba15d8581e090001005c89c02020000c95e80c04030000d85d86c02060005bf31a840401000b095c8980a0500024041a1c02120008674f9980603004fe10b2ec160b00022f10ae80201002bd95692c14050035793726412090006b858904060a009ad94f1942a070000d15d86802010005105c894060600a998588e43612051e1048914c6060001c8479ec0206000d61598d80a19003e675b0b41e0f0003a85d84406120008d84b9c40602002059491dc0e07000b3726aa8061b00022f0fae80201000ab02da940606000b495d85c0c03004fe1092ec160b0396f14e88cc4070013a15d83c140f00175728aa80a05001387491dc0a010001805395c020600021827aac02020001a84d9ac020200017155144020300183815adc0a0a000f6f5b8ac0c090012d85d84c120600022f0eae8020100280117ad80e070003d05d8540602002250588fc12060057c0529641e0600d4392ba942c0b0003f1092e4021d0000ef5c888020100036f598e40409001ce75117c0e070004c85c884060600618f4b9b81e0f0007595593806030001195b0bc020100022f0dae8020101072f550fc4623001388489dc0a0a0026795c8541c150055f14d9a41c07000a2939254060909cf71209ecfc07008e1140a1c24090001a04e99c02020003215d838060900280116ad80e070005975b0b40609001e6f4d1a40e1500022f0cae802010009cf3f22c06030009874320c06090001c15d83c04010012c15d8141c0104341949154a20900021826aac020200021727aa802050004b05c80c0a1e00020834a6c020a00231f579081209003827469ec140500022f0bae8020104fe992c83d441b0091905b85c42020003205d80c0a0a0000885d82c02020000815d818020900064f2aa940419000130598dc0202008e11598146c09006ed73ca381e050001c8469ec020600022f0aae802010013e85a8b40e0e09cf711f9ecfc070001005b89c02020005d84f96c0226000f1f5c8680e070000c95d80c04030008d84a9c40602003057451f4120f000b8013ad4061a00022f09ae802010005bf2fa8404010092373ba3c2403000298459ec02160001215b0a4020b0025ef55134120300324f3f21c121b0000d15c86802010001675d00406110000a95d04402010003a757904040500021825aac02020001a84c9ac020200021726aa802050000d15d024020d000ab02ba94060600009f5d03c020300022f07ae80201 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_18 : ∀ i : ℕ, i < 256 → A (8*(4608+i)+7) :=
  certified_block 4608 0x0006b75d104060901a26110af842190001ff3da6802070c6169129056c0d00b0df5c8f836090091906085c42020007595a93806030000d862804060600280125ad80e070002575f0bc02170000c96280c040300022f20ae80201002ba1618581e090057c0579641e06000f1f618680e070000d86186c020601e24f5b0c472030001006089c020200351f3f25c12030012df511bc0a0d0001305e8dc0202000b09608980a0500c7a75913c360900021731aa802050005f15f0cc06030012995c8f40c1b0000d16186802010005bf38a8404010116c13ba6836090001a8529ac0202000b91192f406150038274c9ec140500021830aac0202000f4f5b1240a0d006ed743a381e0500248f6184c1c0700104f5914c0a050001495d0fc02070c6169109056c0d000b496185c0c030019000ab0c0a0a0001b7529a8020b0001c84c9ec020600022f1fae802010001875716c0201000fc95f8b40c030036e1372841215000d615d8d80a190003e76185806030133ef44a243c09002bd95a92c14050001a05399c02020055f1529a41c07000b8023ad4061a0003d061854060200923742a3c24030002e021adc02160035793d2641209000f6f5f8ac0c0900190008b0c0a0a05ef11478b4fc090008f74f1cc060f0017295d0f40e070000ef608880201032031550bca21b00738739a681e230009cf4522c060300183822adc0a0a0020df04b0c0c0f00175730aa80a0500233843a340e0e0009a047a14060e00021730aa80205002679608541c1500022f1eae802010001195f0bc020100036f5d8e40409000ab034a9406060002083ba6c020a09cf712a9ecfc070002182faac020200280123ad80e070001c16183c04010005bf37a8404010099515318c2a150001805795c0206000961618280e070005975f0b40609000469618180a0b00190003b0c0a0a0113e10eaf83219000e075f88c0c15000d97610540e07000a293f25406090003206180c0a0a0000886182c0202000759599380603000d2f5d8d80a0f004fe11b2ec160b000d485d8dc0a0a0057c0569641e060091905f85c42020001405d8dc020a0090485a8a4363600022f1dae802010000d86180406060008d84f9c406020038274b9ec14050000c96180c0403002ba1608581e0900d43932a942c0b0001a8519ac02020000d86086c02060001005f89c02020001305d8dc0202008e115d8146c0900280122ad80e07000b095f8980a050001c84b9ec0206002edf5f09c1a0d0002172faa8020500923741a3c24030001676100406110000a9610440201005f50519a41e0a0006ef6103c0a050013874d1dc0a010002182eaac020208dd39348dd340b000ab033a94060600009f6103c020305ef11468b4fc090009e143234060300022f1cae802010001a05299c020200618f4f9b81e0f000b496085c0c030002083aa6c020a0005bf36a840401001149551740a0f000fc95e8b40c030007d96101c0e0700351f3d25c120300055f610240a050009004d9d406060003e76085806030003a75b904040500027f6102406030012d86084c120600a8c95e83c5403000401610140a050003d06085406020013884c9dc0a0a00005f61014020501df2f3925c4e13000b8020ad4061a0001716100c060300064f31a9404190000476100c020100002961004020100d43931a942c0b00022f1bae802010004c85f88406060002406081406120017572eaa80a0501d4d9598648c050434194d154a2090002172eaa8020500022f2f2a4020d00036f5c8e40409001081571540a050c6169029056c0d0001805695c02060002182daac02020c6169009056c0d000c110aaf8061f001a08589340e0e0000a160838020700738737a681e230001c16083c04010012c1608141c010030e7471fc12210038274a9ec1405000961608280e070006b75b10406090008d84e9c4060200923740a3c24030009874720c060900022f1aae8020100146947a080a05000d2f5c8d80a0f0003206080c0a0a0005bf35a8404010001c84a9ec02060049e75f05c2a110001405c8dc020a0091905e85c42020018381eadc0a0a00c7a75713c360900024044a1c0212006e415a878323705ef11458b4fc090009cf4322c06030011095f0840e07003d0f5c8d41c070000c96080c040300064f30a9404190001305c8dc02020001005e89c020200d43930a942c0b0017572daa80a05000298499ec02160005f15d0cc06030002172daa8020500022f19ae802010028011fad80e070001875516c0201000a293d25406090002182caac02020000d15f8680201011a214b9cc3c0f0009004c9d406060005105e8940606030411548c49c090001675f06c021100ccff232c42a150003a85f84406120006b85a904060a00248f5f84c1c07002bd95892c1405000ab031a94060608dd39328dd340b000b495f85c0c03000ebf599080a19000fc95d8b40c030013a15f83c140f0001c15119c020d0003a75a90404050007775f8180e1500022f18ae802010008675199806030003e75f8580603004fe1152ec160b00a8c95d83c54030012d85f84c12060005bf34a8404010017295b0f40e070003d05f8540602002617312940e0700bf3737a682a150092373fa3c240302430710809761d00020838a6c020a00bad03ca4c2a0e0000ef5e88802010017572caa80a05 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_19 : ∀ i : ℕ, i < 256 → A (8*(4864+i)+7) :=
  certified_block 4864 0x0083df093241e030007d96501c0e070057c05a9641e0600055f650240a050001ff41a680207011a21519cc3c0f0e3710099cd4a0a00027f65024060300025913b18020d0065915e9142409000fc9628b40c03000be1053240613006ed747a381e050003d064854060200351f4325c120300022f27ae802010001716500c06030051006383436120000476500c020100002965004020102feff2d2b4660d0028012bad80e0705ef114b8b4fc09000f6f628ac0c0900020840a6c020a0000ef63888020100190019b0c0a0a00025912b18020d0083df053241e03000289033240211002bd95d92c140502258739a7c541501e1415b044a21b0001a8559ac0202000131610dc0205002679638541c150008d8539c4060200923746a3c24030009cf4922c06030000a16483802070083df013241e030001c16483c04010012c1648141c01000ea75f10c0a01030411598c49c09000961648280e07005f50559a41e0a00036f608e4040900aaff5d12432050005bf3ca8404010e3710019cd4a0a00190018b0c0a0a0001a05699c02020038274f9ec140500022f26ae8020101d4d95d8648c050055f1559a41c07002059511dc0e07000ab039a94060602a89759888a21b0001e14d204020b00357941264120909cf71309ecfc07000ab939294060f0001c84f9ec020600618f539b81e0f001387511dc0a010000c96480c04030006b75f10406090001ff40a6802070010815b1540a05001109630840e070030576306c1e0f00021735aa802050000d86386c02060014694ca080a050008675699806030029581aaf40e2a0001006289c02020007595c9380603002617392940e070020df16b0c0c0f000b09628980a05006ed746a381e050039d16304c26130000d163868020100021834aac02020002984e9ec02160005f1610cc0603000a2943254060900231f5e9081209000df75f0ec0a1900022f25ae802010002590eb18020d00248f6384c1c070133ef47a243c090033775f0741e3700da8f2fabc2c07000b496385c0c030ba621032350e2d00024049a1c02120116c13ea683609000551509d404170065915d9142409000777638180e150001495f0fc020700280129ad80e070003e7638580603000fc9618b40c030005bf3ba8404010012d86384c12060012df531bc0a0d0009e14723406030003d0638540602000d615f8d80a19000ab038a94060600510062834361200a8c96183c54030001a8549ac02020008d8529c4060200190015b0c0a0a000f6f618ac0c0900b3285c8147e2a0003a75e90404050000ef62888020101286910b0c340d00021734aa802050004c862884060600bad042a4c2a0e00022f24ae802010017295f0f40e07005f50549a41e0a0038274e9ec14050001ff3fa680207000321638380609051e104f914c6060001875c928020d010ca14323c361b0001a05599c0202000119610bc020101a26116af842190001c16383c04010012c1638141c010001c84e9ec02060022505e8fc1206000961638280e0700351f4125c120300280128ad80e0701d4d95c8648c05029bf809afc5a1e007c1f2aac81e190014694ba080a05000d97630540e07006ed745a381e050000886382c020200008163818020900d43936a942c0b09cf712e9ecfc070001715b14402030021b04ba040e0e0016c75f0ec0e0700190013b0c0a0a000867559980603000900509d406060091906185c420200022f23ae802010133ef46a243c090000c96380c04030005bf3aa8404010001405f8dc020a002ba1628581e090007595b9380603000f1f628680e070000d86286c02060013884f9dc0a0a00175733aa80a050001006189c020200183826adc0a0a00021733aa8020500e93f5715c3a1d000b09618980a050001305f8dc02020009cf4722c06030000a96304402010000d16286802010006ef6303c0a05001de139a840c1100280127ad80e070000d163024020d00021832aac020200009f6303c02030003a8628440612002617372940e0700248f6284c1c0700bad041a4c2a0e001ce75717c0e070001ff3ea680207000b496285c0c0300190011b0c0a0a0c6169159056c0d00022f22ae802010008d8519c406020001a8539ac020200055f630240a050073873ba681e23000fc9608b40c030003e762858060300027f6302406030007d06284c0a0a0012d86284c1206000401630140a0500a9985d8e436120003d062854060200005f63014020500a8c96083c5403002bd95b92c14050001716300c06030003a75d90404050000476300c02010000296300402010c6169149056c0d0001c84d9ec02060000ef6188802010001a05499c02020116c13ca6836090004c86188406060005bf39a8404010025ef5b13412030001875b928020d00021732aa8020500618f519b81e0f000ea75d10c0a0100aaff5b124320500032162838060900022f21ae8020100da8f2cabc2c070133ef45a243c090243071c809761d0022505d8fc120600021831aac02020001c16283c04010012c1628141c01000261531a402150009004f9d4060600923743a3c2403000f875b12c0a0f0019000eb0c0a0a00086754998060309cf712c9ecfc0700218f61084160b001081591540a0501286904b0c340d0009e14523406030000886282c020200008162818020901286903b0c340d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_20 : ∀ i : ℕ, i < 256 → A (8*(5120+i)+7) :=
  certified_block 5120 0x0001e151204020b002bd96092c1405096191371fcf20b0092374aa3c24030000886782c020200008167818020900d4393da942c0b0e3710189cd4a0a0ab9a90ca98f20b0002183aaac020200026813b2c020e0396f15988cc40700190022b0c0a0a01d28115b18461900024814b2c0202001de140a840c110001875d16c02010000c96780c0403000b3739aa8061b0d68e90f8f98605001388549dc0a0a013f4111b2836090091906585c4202001249658980e0b002ba1668581e090021b050a040e0e01d4d9608648c050000d86686c02060001a8589ac020200026812b2c020e04341955154a2090e3710179cd4a0a0083df173241e03000630638d406120001006589c02020000a9670440201002f816583c241f0008d8569c406020000d166868020100bad047a4c2a0e0001b7589a8020b000cf967024120900009f6703c0203002edf6509c1a0d0001a05999c02020002c76702c06090017573aaa80a05000130638dc02020d68e90d8f986050002173aaa8020500da8f35abc2c07000b496685c0c030128691eb0c340d00024812b2c02020001805d95c02060005bf40a8404010c6169239056c0d0133ef4ba243c0900231f61908120900027f6702406030003e766858060300022f2cae80201000401670140a050012d86684c120600026810b2c020e00005f6701402050003d066854060200021839aac02020001716700c0603000a294725406090000476700c02010000296700402010051006583436120d68e90b8f986050065916091424090057c05c9641e060009e14b234060300923749a3c2403005027630cc2211009ad9591942a070000ef6588802010006b861904060a007c39611042a070004c86588406060d68e90a8f986050ab9a901a98f20b0ab9a900a98f20b00032166838060900024810b2c0202000900549d406060001915d15c020b0003a76190404050000a16683802070018382eadc0a0a0001c16683c04010012c1668141c01013f410cb2836090014694fa080a05000961668280e070009874f20c06090026173d2940e07003c6f1d30c121b0253295c868a21b0d68e9088f986050002480fb2c020200022f2bae802010003206680c0a0a000ea76110c0a0100008166818020900218f65084160b096191351fcf20b0025ef5f1341203002250618fc12060134d024af436120002671f30c020f0099e96307c3e1f0001a8579ac02020000d86680406060d68e9068f986050005bf3fa8404010000c96680c0403008e114ca1c240901d4d95f8648c050008d8559c4060200021838aac020205ef114d8b4fc09002ba1658581e090001ff43a680207000f1f658680e070d68e9048f98605002d90559bc1212000d48628dc0a0a0006b76110406090001a05899c020200351f4525c12030001006489c02020d68e9028f98605000ab03ca9406060d68e9018f98605000b09648980a050000d165868020101d7185697c5a1e0010815d1540a05003d0f628d41c0700081f5b16c06150002680ab2c020e000130628dc02020001805c95c020600022f2aae8020100051064894060600923748a3c24030004ff618d4041f0083df113241e03000b496585c0c030e3710119cd4a0a00da8f33abc2c0701e24f5f0c47203000867589980603001387531dc0a010001c8519ec02060001e14f204020b00175738aa80a050003e765858060300103f5d13c0a1d00021738aa802050012d86584c12060128691ab0c340d000fc9638b40c030003d06585406020002480ab2c02020065915f9142409013f4102b2836090019001db0c0a0a000900539d4060600167765004360900641f610e4261300a8c96383c54030002890f32402110006b860904060a00024809b2c020200021837aac02020000ef6488802010005bf3ea8404010188315f0cc62150083df0f3241e0300357943264120900d4393aa942c0b001388529dc0a0a00024808b2c020200032165838060900022f29ae802010024096503c1e0f002bd95e92c140500048964848061b0000a16583802070032c94aa28120b0001c16583c04010012c1658141c0104341953154a209000119630bc02010001875b16c02010019001cb0c0a0a05ef114c8b4fc090001a8569ac0202001de13da840c110001875e928020d00da8f32abc2c070002404ba1c02120008d8549c406020000886582c0202000081658180209000597630b406090083df0d3241e030009a04ca14060e00024804b2c020200020841a6c020a005f50569a41e0a00175737aa80a0500024803b2c02020000d865804060600021737aa802050001a05799c02020000c96580c040300024801b2c020200024800b2c0202004640608e41e160055f1569a41c07002ba1648581e090018382badc0a0a003827509ec14050001715d144020300022f28ae80201000140618dc020a0028012cad80e0700b0df5f8f836090001006389c02020083df0b3241e0300618f549b81e0f0001676500406110000a96504402010001c8509ec02060000d16486802010007595d9380603002edf6309c1a0d0005bf3da84040100086757998060300009f6503c0203001ee734aac0c1b08dd393b8dd340b00051063894060600248f6484c1c0700231f5f90812090e37100a9cd4a0a006b3f511542255000b496485c0c03009ad9571942a07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_21 : ∀ i : ℕ, i < 256 → A (8*(5376+i)+7) :=
  certified_block 5376 0x000130668dc0202008e11668146c0900190029b0c0a0a0133ef4fa243c090003e7698580603002ae010b440e0e0007d06984c0a0a0012d86984c12060083df213241e03001a08629340e0e0003d0698540602002e49690442211000ab042a94060603a92047a247e2a0001a85b9ac02020002481eb2c02020074c161004a21b000fc9678b40c03000759629380603017c91628f85a0f000b8035ad4061a0019e1113440a050002406981406120002183eaac02020009e14f23406030001806095c0206000c071134406010000ef688880201003057551f4120f0008d8599c406020004c86888406060092374da3c240300022f32ae802010001ff48a6802070294f029aec5a1e0e3710209cd4a0a0000a16983802070055f15b9a41c070001c16983c04010012c1698141c010006b864904060a000f4f631240a0d000961698280e0700190028b0c0a0a0d68e91a8f986050005bf44a84040100c7a76113c360900046903344021f00280135ad80e070057c05f9641e060003a7649040405000119670bc0201000d97690540e070019e10f3440a05001729650f40e070086790b3441e0f00022f3f2a4020d001c29668a8121b000c070f34406010002e033adc021600104f6114c0a050000d8698040606002bd96292c14050002173eaa802050000c96980c0403002059571dc0e07051e1056914c6060e37101f9cd4a0a00ad576112c32190002b1173340213003827559ec1405002250648fc12060083df1f3241e030091906785c4202001387571dc0a01000f1f688680e070000d86886c0206006ed74da381e05000ab041a940606013f411ab28360900025923b18020d0019e10d3440a0500022f31ae802010000a96904402010001875f16c02010001006789c0202000c070d34406010000d16886802010000d169024020d000b09678980a0500009f6903c0203008679073441e0f0001e153204020b0002c76902c06090009cf4f22c06030d68e9188f9860500248f6884c1c0709cf71399ecfc070e37101e9cd4a0a000510678940606000b496885c0c030007d96901c0e07000130658dc020200055f690240a05002617412940e070001a85a9ac020200017161144020300027f6902406030092374ca3c24030003e7688580603000c070b34406010007d06884c0a0a0012d86884c12060005bf43a84040104341957154a2090003d06885406020001716900c060300231f6390812090000476900c0201000029690040201000fc9668b40c030001805f95c02060017573daa80a05006351579c81e0f000c1803b4406120002173daa80205004fe12f2ec160b0002406881406120055f15a9a41c070002481ab2c0202000c070934406010000ef6788802010083df1d3241e03000f6f668ac0c090004c867884060600659162914240900032168838060900d4393fa942c0b002ae002b440e0e0106ef4d224361b0006b863904060a0019e1073440a050d68e9168f986050001c16883c04010012c1688141c010032c94ea28120b000c07073440601000961688280e07005f01658842c21000469688180a0b000131650dc02050116c145a683609051e1055914c6060019e1053440a05006ed74ca381e0500024819b2c02020000886882c0202000081688180209000c0705344060100010f6708c020b002bd96192c14050019e1033440a050c6169279056c0d0228f93ea8454150d68e9158f986050019e1013440a05000c07033440601000ea76310c0a01000947670640a190000c96880c0403000c07013440601002250638fc120600432f6704c2a1500018761928020d000900569d406060025ef6113412030091906685c42020396f15a88cc40701286922b0c340d00022f2fae802010005bf42a8404010000f967084020900025920b18020d0017573caa80a050092374ba3c240301d4d9618648c050002173caa80205004640638e41e160001006689c02020ab9a911a98f20b0304115d8c49c090000d1678680201000b09668980a05000f876112c0a0f0008986785c0a0a0001a8599ac0202003057531f4120f00da8f37abc2c070003a867844061200b0df628f8360900248f6784c1c0700020845a6c020a000510668940606000130648dc020200024817b2c02020d68e9138f986050002183baac0202000ab03fa940606005f50599a41e0a000c40678440e0e0001a05a99c020200bf3744a682a150e37101a9cd4a0a0003e76785806030002591fb18020d0007d06784c0a0a0001805e95c0206000f81670042a150055f1599a41c070003d067854060201e24f610c472030002b10f3340213000fc9658b40c030032c94da28120b0d68e9128f9860500026815b2c020e00022f2eae8020100024816b2c02020002c06685c021a000149630fc0207006ed74ba381e0500a8c96583c54030026173f2940e070065916191424090000ef668880201000f6f658ac0c09000d61638d80a190004c86688406060057c05d9641e06003827539ec14050083df193241e0304596f5316ca21b0d68e9118f986050017573baa80a0502feff332b4660d0000a16783802070005bf41a8404010001c16783c04010012c1678141c0100024815b2c02020009cf4d22c0603000961678280e0700104f5f14c0a05000469678180a0b001729630f40e07000119650bc0201 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_22 : ∀ i : ℕ, i < 256 → A (8*(5632+i)+7) :=
  certified_block 5632 0x0003a76790404050001a05f99c02020002672f30c020f0001b75e9a8020b005f505e9a41e0a003b19352e41227000c071d34406010013885a9dc0a0a0001e157204020b00026825b2c020e0392190bb3c6c1b00036f688e404090008d85c9c40602000f1f6b8680e070091906a85c4202006ed751a381e050133ef52a243c090000f96b0840209002bd96592c14050005bf48a840401013f4124b28360900021842aac02020002084ba6c020a00022f37ae802010028013aad80e070000d16b86802010001006a89c020200e93f6115c3a1d00146956a080a050ba2790cab4fc15000b096a8980a0500018765928020d000d2f688d80a0f00024825b2c020200248f6b84c1c070025ef6513412030021b056a040e0e000140688dc020a000b496b85c0c03009ad95f1942a0700aaff6512432050013a16b83c140f0961913f1fcf20b01d4d9658648c050006b767104060908dd39468dd340b003d0f688d41c070003e76b85806030005f1690cc06030002590b35c020100923750a3c240300233851a340e0e0016776b06c12090003d06b8540602000b8039ad4061a0a6ac84196d220e0d68e9228f986050019e11b3440a0500175742aa80a05008679193441e0f02feff3b2b4660d00021742aa80205000c071b34406010396f15e88cc407000fc9698b40c03003827589ec1405001a08649340e0e0001ff4ba68020704029948a3c841b0002590935c020100024824b2c0202001149611740a0f0000ef6a888020100a8c96983c54030003216b83806090007596493806030001c8589ec0206000f6f698ac0c0900022f36ae802010000a16b838020701e24f650c472030001c16b83c04010012c16b8141c010001196a878020d0019002db0c0a0a0002590735c02010001806295c020600021841aac0202004650668e41e1e011a21599cc3c0f0d68e9218f986050005bf47a840401002617452940e070006b866904060a0000886b82c02020000816b81802090001a05e99c02020002590535c02010133ef51a243c09000119690bc0201001b116b0341a0d0ba27903ab4fc1500da8f3dabc2c070003a76690404050008d85b9c406020002590335c020100024823b2c02020000c96b80c04030055f15d9a41c070002590135c020101241701354320f000597690b406090057c0619641e060030e7551fc1221000c0719344060109cf713d9ecfc070e3710259cd4a0a0c61692e9056c0d002ba16a8581e09002bd96492c14050091906985c42020000d86a86c02060021b055a040e0e0d68e9208f986050083df253241e03013f4121b2836090128692ab0c340d0000a96b044020100064f43a9404190006ef6b03c0a050092374fa3c240300d43943a942c0b0000d16a8680201000ab044a94060600009f6b03c02030008986a85c0a0a000b09698980a050002c76b02c0609000d48678dc0a0a00280138ad80e07004640668e41e1600024822b2c02020001ff4aa680207002edf6909c1a0d01d4d9648648c05000b496a85c0c0300051069894060600055f6b0240a050001876116c020104f4793e9d8a263003d0f678d41c0700027f6b024060300021840aac0202000130678dc0202001387591dc0a010d68e91f8f98605008e1152a1c240900005f6b0140205013f4120b28360901df480db44460e0003d06a8540602030411608c49c090000476b00c02010000296b00402010001c8579ec02060009a053a14060e0001716314402030017893f2ac0a1901286929b0c340d000fc9688b40c0300510069834361200020849a6c020a00231f6590812090019002bb0c0a0a02258743a7c541500024821b2c0202006ed74fa381e050054b96905c2e170000ef6988802010133ef50a243c090001e155204020b0004c8698840606000f6f688ac0c090012df5b1bc0a0d0001806195c020600022f34ae802010d68e91e8f98605002ae014b440e0e0001c16a83c04010012c16a8141c010001a05d99c0202005f505c9a41e0a00021740aa80205003c6f2930c121b0116c148a6836090008d85a9c406020083df233241e0300153f670cc0e15007c39651042a0700146954a080a050003206a80c0a0a0000886a82c0202000131670dc0205003c8127b0812270003f1332e4021d0003a7659040405000c0715344060100010f6908c020b00024820b2c02020092374ea3c24030134d02eaf436120000d86a80406060023384fa340e0e0290b74b23c62070000c96a80c0403000c1812b4406120002183faac020200019969858021300036f668e40409002bd96392c14050ab9a91ba98f20b013f411eb2836090001916115c020b000ea76510c0a01002ba1698581e090091906885c4202002250658fc12060000d86986c0206002617432940e070000f9690840209014b59650bc5a0f000191678b802110005bf45a840401000c1811b4406120005816193c041f0025ef63134120309cf713b9ecfc0700022f33ae802010000d1698680201000d2f668d80a0f0002481fb2c0202000b09688980a050032c950a28120b0153bf591a4462301d4d9638648c050d68e91c8f98605000c0713344060100248f6984c1c070006b765104060901286927b0c340d00280136ad80e07000b496985c0c0308dd39438dd340b0017573faa80a050013a16983c140f006ed74ea381e05 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_23 : ∀ i : ℕ, i < 256 → A (8*(5888+i)+7) :=
  certified_block 5888 0x001e6f611a40e150002591b35c02010002482cb2c020200021846aac02020000ef6d88802010002b1293340213000261611a402150004c86d88406060001876516c020100151856a1c0a1e0001c16e83c04010012c16e8141c01000f6f6c8ac0c090001ff4fa6802070009616e8280e070001196d878020d0004696e8180a0b002b086298c121200017167144020300046921344021f00146959a080a050005976d04c0621006ed754a381e050000886e82c02020000816e8180209000759679380603017c91678f85a0f0009875920c06090021b059a040e0e0007986694406120299e74b24c62310396f16188cc40700022f472a4020d0000d86e8040606000ab049a94060600010f6d08c020b0000c96e80c04030020595d1dc0e070001316b0dc0205013f412ab28360900175746aa80a05051e105c914c6060001806595c020600021746aa802050009e15523406030002892d32402110013875d1dc0a010003a769904040500432f6d04c2a1500022f3bae80201002ba16d8581e090038275b9ec14050083df2d3241e030002591935c020101241719354320f0091906c85c42020001a8609ac02020000f96d084020900233854a340e0e0099e96b07c3e1f00923753a3c2403007c1f3fac81e190001c85b9ec02060ba27918ab4fc150000d16d86802010019e1233440a0500bf374da682a15000ea76910c0a01002250698fc1206002bd96792c1405000c07233440601000b096c8980a0502feff3f2b4660d00021845aac0202008e1156a1c24090116c14da6836090c6169349056c0d000b496d85c0c0300030804b6c02160055f1609a41c070013885c9dc0a0a0008d85e9c406020001406a8dc020a0032c955a28120b00024056a1c02120e37102c9cd4a0a0003e76d85806030025ef6713412030008676199806030002482ab2c020201d7185f97c5a1e003d0f6a8d41c070003d06d8540602000f816d0042a150001306a8dc0202008e116a8146c0901e14165044a21b000ab86d8340e0e050091558690e0f0149610d35c361b0028013dad80e070002591735c02010016776d0043609001ce76317c0e0700da8f41abc2c070133ef54a243c09006ed753a381e05000fc96b8b40c0300022f3aae8020100146958a080a0500175745aa80a05003c812fb0812270018383cadc0a0a0000ef6c88802010009cf5522c0603002b086198c121200a8c96b83c540309cf71419ecfc070000a16d838020700231f6890812090001c16d83c04010012c16d8141c01013f4128b283609030411638c49c090009616d8280e070002084da6c020a0004696d8180a0b0d68e9278f986050005bf4aa840401000149690fc02070003296b89c041300024829b2c020201e24f670c472030000886d82c0202001081651540a0500641f690e42613000d976d0540e070008f75d1cc060f000c0721344060104e63719a5c94830083df2b3241e030002592eb18020d00021844aac02020001196b0bc0201001b57352dc0a390002591535c02010000c96d80c04030086791f3441e0f00026828b2c020e0009005c9d4060600190031b0c0a0a0ab9a925a98f20b0001a85f9ac02020001c85a9ec0206001729690f40e070005976b0b406090009cf6b82c0c270128692fb0c340d0013616d02c160b002ba16c8581e09008e1155a1c24090001a06099c020200351f4f25c12030091906b85c42020001b75f9a8020b005f505f9a41e0a00022f39ae802010000a96d04402010032c954a28120b0006ef6d03c0a050001ff4da6802070057c0639641e0600024828b2c02020000d16c868020100009f6d03c02030001006b89c020200104f6514c0a050002c76d02c06090a6ac84396d220e000b096b8980a0500d43946a942c0b01df4819b44460e00021744aa80205000d2f698d80a0f0016c7690ec0e070002591335c0201000b496c85c0c0300055f6d0240a05000140698dc020a006ed752a381e050030896196c142300027f6d0240603003057591f4120f000b803bad4061a0004016d0140a050003e76c858060302feff3d2b4660d00005f6d01402050012d86c84c120600190030b0c0a0a000130698dc02020003d06c85406020000476d00c02010000296d00402010d68e9258f986050021b057a040e0e00b0df678f836090086791d3441e0f0001876316c0201014907668e4541500021843aac02020621884e94cd24600024827b2c02020002406c8140612000fc96a8b40c030002c06b85c021a00a74f33aec2427000289293240211002ae01db440e0e00bf374ba682a15000f016b80c1c1f0000ef6b888020100017165144020300022f38ae802010083df293241e0300923751a3c240300b8785b9b42e260000a16c83802070116c14ba6836090001c16c83c04010013875b1dc0a010018383aadc0a0a003827599ec14050009616c8280e07005027690cc22110004696c8180a0b000c181cb440612000a294f25406090001af6b0840213013f4125b283609007e9036ae41e1e0d68e9248f986050000886c82c02020001806395c02060002e039adc021600659166914240909cf713f9ecfc070001a85e9ac0202001ee741aac0c1b0004b06b80c0a1e000131690dc020500024826b2c02020000d86c80406060002590f35c02010124170f354320f0000c96c80c0403 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_24 : ∀ i : ℕ, i < 256 → A (8*(6144+i)+7) :=
  certified_block 6144 0x000b497085c0c03000a295525406090018ff6f084121b00027f710240603050091598690e0f0e3710339cd4a0a000401710140a050005106f89406060002e041adc02160002592335c0201002bd96a92c14050007d07084c0a0a0001717100c06030116c151a6836090000477100c020100002971004020103a92051a247e2a0004573f2e4021f0001a8639ac02020018b16b1140e150083df333241e030057c0679641e060009cf5922c06030001a06499c02020ba27922ab4fc15002c3711b780e150001306d8dc0202000900609d406060038275e9ec140510f4c70324d56090001b7639a8020b005f50639a41e0a006f91153741a0d09cf71469ecfc0701df2f5125c4e1301d4d96a8648c05000fc96e8b40c030188df03b7c3c0f001de14ea840c110000ef6f888020100b0df6b8f836090beba90cae8fa050004c86f88406060001c17083c04010012c1708141c0100a8c96e83c5403011a215f9cc3c0f00086764998060300026830b2c020e0008d8619c406020001196f878020d107ba10e92da40f000c716f03c0e230beba90bae8fa050013885f9dc0a0a0003207080c0a0a0000887082c02020000817081802090001af6f084021300022f3fae802010001876716c020100923756a3c24030050276d0cc221100020851a6c020a0beba90aae8fa05000ab04ca940606000171691440203000b3748aa8061b02feff432b4660d0000c97080c0403013f412fb28360900010f6f08c020b00024830b2c020200218f6f084160b0beba909ae8fa050ab9a92da98f20b030411668c49c090002592135c02010005bf4ea840401000e9822b44062e00175749aa80a050077884aa941e1e0d68e92e8f9860500021749aa802050a6ac84896d220e002ba16f8581e09007c396b1042a07000f1f6f8680e070000d86f86c0206002ae028b440e0e0003a76b90404050beba907ae8fa050091906e85c42020019e1293440a0500351f5325c12030014695ba080a050002682fb2c020e00036f6c8e40409000c072934406010000d16f868020100025934b18020d107ba10a92da40f00280141ad80e0709cf71459ecfc070001006e89c02020020595f1dc0e070e3710319cd4a0a006ed756a381e05000b096e8980a050beba904ae8fa05051e105e914c606000ea76b10c0a01000b496f85c0c030beba903ae8fa050013875f1dc0a010013a16f83c140f00021848aac02020001a8629ac02020beba901ae8fa050beba900ae8fa050002482fb2c02020003e76f858060300022f3eae802010001a06399c02020012d86f84c1206001661669340c2f0089c70b36c1e270003d06f85406020009e15723406030001b7629a8020b005f50629a41e0a0012df611bc0a0d0005f16d0cc06030001c85d9ec02060001916715c020b0001306c8dc02020006b76b10406090002e03fadc02160016776f00436090002406f814061200aaff6912432050002591f35c02010124171f354320f0002682eb2c020e00020850a6c020a0003b702b78021b0008d8609c406020008676399806030003216f83806090013885e9dc0a0a0000ef6e888020102532966868a21b0001c16319c020d00175748aa80a050434195f154a2090001c16f83c04010005bf4da840401000c1826b440612096191451fcf20b0009616f8280e070026796e8541c150004696f8180a0b0004896e848061b009ad9631942a0700231f6a908120900024058a1c02120032c957a28120b0002482eb2c02020000886f82c02020000816f81802090c6169379056c0d02e677619587e15000d976f0540e070019e1273440a050116c14fa68360900618f609b81e0f001b116f0341a0d000759689380603000c0727344060100641f6b0e4261301e24f690c472030000c96f80c04030018383fadc0a0a0001196d0bc020100022f3dae80201000f10678dc023e001081671540a050006b86a904060a00021847aac02020001ff50a6802070133ef56a243c0900a9986a8e4361208dd394b8dd340b006ed755a381e050013616f02c160b0005976d0b406090001806695c02060003a76a90404050009cf5722c06030000d86e86c020600190035b0c0a0a0002591d35c02010091906d85c42020000a96f0440201051e105d914c6060006ef6f03c0a05002ae025b440e0e0ab9a92aa98f20b013f412cb283609000cf96f02412090000d16e8680201007e903bae41e1e006f91093741a0d0002482db2c02020001006d89c02020001a8619ac02020083df2f3241e030d68e92b8f98605000b096d8980a0500248f6e84c1c0700d43949a942c0b002bd96892c14050001a06299c0202000b496e85c0c030002084fa6c020a00175747aa80a050001c85c9ec020600027f6f024060300021747aa8020500233855a340e0e0004016f0140a050028013fad80e070003e76e85806030005bf4ca8404010007d06e84c0a0a0012d86e84c12060001716f00c06030005a96c8a806150000476f00c02010000296f0040201003d0f6b8d41c070ba2791bab4fc150008d85f9c406020001306b8dc0202008e116b8146c0900022f3cae802010008676299806030009a058a14060e006f91033741a0d0019e1253440a050e37102e9cd4a0a0005515d9d40417013f412bb28360900b0df698f83609000c07253440601000fc96c8b40c03 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_25 : ∀ i : ℕ, i < 256 → A (8*(6400+i)+7) :=
  certified_block 6400 0x008af700b581e550133ef5ba243c09002ba1728581e09001ce76917c0e07000f1f728680e070000d87286c0206107ba11c92da40f0000a97304402010008d8649c406020006ef7303c0a0500351f5725c1203000c9f06b9806090005bf52a840401000cf973024120900009f7303c0203009ad9671942a070000d17286802010002c77302c06090017296f0f40e0700024836b2c02020116c154a683609004e206f83c32320010816b1540a0500036f6f8e404090001007189c02020007d97301c0e07000c9f03b98060900055f730240a050009e15b2340603000b497285c0c030001ff55a68020700027f730240603000c9f00b980609002e316a94c1419000401730140a050086792f3441e0f00c4316f08c46230002592935c02010003e772858060300183845adc0a0a0001717300c06030d68e9348f986050000477300c02010000297300402010003d07285406020023385aa340e0e000d486f8dc0a0a0e3710379cd4a0a0016c76f0ec0e07008e115ca1c24090beba919ae8fa05002bd96c92c140500081f6916c061500022f43ae80201001de151a840c110ba27928ab4fc150002407281406120019003cb0c0a0a003d0f6f8d41c070002405ca1c021200da8f49abc2c070001306f8dc0202008e116f8146c090002e044adc02160083df373241e030003217283806090026175126c0e31018aa10fb843c0f0057c0699641e06000fc9708b40c030000ef7188802010006f86d90406160001c17283c04010012c1728141c010002184caac02020beba918ae8fa050001a06699c0202029bf839afc5a1e00a8c97083c540300b0df6d8f836090021b05ea040e0e00011971878020d000f6f708ac0c09002c371ab780e150003207280c0a0a0000887282c0202000081728180209000ab04fa940606000900629d406060188df14b7c3c0f000c072f34406010ab9a932a98f20b0133ef5aa243c09003827609ec14050005bf51a8404010000d87280406060055f1659a41c070035795526412090000c97280c0403006ed759a381e05000867669980603000b374baa8061b0e3710369cd4a0a00010f7108c020b0001c8609ec020600218f71084160b001a086b9340e0e0017894b2ac0a190001876916c020110f4c71324d56090001716b14402030017574caa80a05107ba11892da40f00057767974041d0001316f0dc02050007596b9380603002ba1718581e090002592735c0201000f1f718680e070000d87186c020600022f42ae80201018aa10bb843c0f0beba916ae8fa05001109710840e070065916c91424090091907085c420200024834b2c02020086792d3441e0f013f4133b2836090003a76d90404050000d17186802010002e043adc0216018aa10ab843c0f00da8f48abc2c0700036f6e8e4040900233859a340e0e0c61693c9056c0d0001007089c020208dd394f8dd340b00248f7184c1c070001806995c0206000b09708980a0500923758a3c2403000b497185c0c030beba915ae8fa050396f16588cc40709cf71489ecfc0700d6d85e9cc3232000c40718440e0e000777718180e150002184baac0202000ea76d10c0a010003e77185806030002576f0bc021700020853a6c020a0012d87184c12060e3710359cd4a0a00280144ad80e070003d0718540602002bd96b92c14050016777106c1209000f81710042a150004076914c021f000ab8718340e0e000c182cb4406120beba914ae8fa050014695da080a050106ef59224361b0005f16f0cc0603002059611dc0e0700167771004360900064f4da9404190001306e8dc02020057c0689641e060001a8649ac02020005bf50a8404010006b76d10406090019e12d3440a05001387611dc0a010025ef6b13412030006f86c9040616000fc96f8b40c03000c072d34406010000ef70888020100aaff6b12432050beba913ae8fa0500022f41ae802010012c1718141c01006ed758a381e050038275f9ec140500a8c96f83c54030012df631bc0a0d000469718180a0b0002592535c02010d68e9318f9860500048970848061b006f91193741a0d0055f1649a41c070003207180c0a0a0000887182c02020001c85f9ec020601286938b0c340d000867659980603002c3715b780e150beba912ae8fa0500da8f47abc2c07011a21609cc3c0f0008d8629c406020009e15923406030000d87180406060091a9651642a31001ce76717c0e070000c97180c04030001496d0fc0207001388609dc0a0a0086792b3441e0f00057766974041d08dd394e8dd340b09cf71479ecfc070001196f0bc020100bad055a4c2a0e0188df0cb7c3c0f0007596a9380603017c916a8f85a0f01e24f6b0c472030002184aaac02020013617102c160b000e076f88c0c150006b86c904060a00024832b2c020200923757a3c2403000f1f708680e070000d87086c02060009a05ba14060e001081691540a050000a97104402010001e15d204020b0091906f85c42020003a76c90404050beba910ae8fa050000d171024020d000cf971024120900009f7103c02030000d1708680201000ab04da9406060001806895c02060396f16488cc40700d071412dc2a1500064f4ca9404190001006f89c02020002673930c020f00022f40ae8020100248f7084c1c07000b096f8980a050188df09b7c3c0f0005bf4fa840401 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_26 : ∀ i : ℕ, i < 256 → A (8*(6656+i)+7) :=
  certified_block 6656 0x000cc1033ac06050beba923ae8fa05001b71013ac0a050000d8758040606000cc1013ac06050035795926412090000c97580c04030035c91ab480e5b008e4907ba81e0500183849adc0a0a0001916d15c020b00422108ba81209000c9f17b9806090e37103c9cd4a0a00da8f4dabc2c07008e4906ba81e050005bf55a840401000ab053a9406060116c157a68360900231f7090812090001a06999c0202008e4905ba81e050d68e9398f98605000119730bc0201002c3724b780e15000149710fc0207008e4904ba81e0500027014b9c02060155670f39c36090002592f35c0201008e4903ba81e050000a975044020100422105ba812090006ef7503c0a050a46e14f1552623008e4901ba81e050092375ca3c2403051e1064914c606001387651dc0a010091907385c420200146961a080a050000d17486802010006b870904060a0055f1689a41c070007596e9380603017c916e8f85a0f000c0735344060100027013b9c02060021b061a040e0e0002483ab2c0202001729710f40e070001007389c02020003a770904040500175750aa80a05000b497485c0c0300027f75024060300021750aa80205000c9f15b980609000401750140a05000c40748440e0e000777748180e150008d8669c406020010816d1540a050003e77485806030001717500c06030005107389406060000477500c020100002975004020100020857a6c020a0003d07485406020beba921ae8fa0500419113b98120f0133ef5da243c09002250708fc1206000121730a4020b0001806c95c0206001388649dc0a0a000d48718dc0a0a000c9f14b9806090d68e9388f986050016c7710ec0e07000240748140612006ed75ca381e0500026839b2c020e00027011b9c02060002893b32402110961914d1fcf20b000bf852a840626002bd96e92c1405003d0f718d41c0700351f5925c120300da8f4cabc2c07000130718dc0202008e11718146c09022d81690ec763b0000a17483802070002184faac02020000ef7388802010012c1748141c010002593db18020d0009e15d23406030005bf54a84040100022f46ae802010beba920ae8fa0500104f6d14c0a050116c156a6836090006f86f904061600024839b2c020200011973878020d0003207480c0a0a0000887482c02020057c06b9641e060001e161204020b01d4d96e8648c0500b0df6f8f836090009a05fa14060e0155670739c36090002700fb9c0206008e115ea1c240900ae697108442210000d87480406060002592d35c02010124172d354320f0000c97480c04030001a8679ac02020001a06899c020200bad059a4c2a0e0019003fb0c0a0a0092375ba3c24030008f7651cc060f004fe1452ec160b00280148ad80e070002700eb9c02060017574faa80a050046a1730542a150beba91fae8fa050002174faa8020500146960a080a05003219730741e0f0008991fb7404250155670139c36090041910fb98120f0c6169409056c0d002ba1738581e09000e077288c0c150019e1333440a05000131710dc02050055f1679a41c070b9fd80fb0cf216000867689980603000c07333440601001109730840e070001876b16c02010000f97308402090091907285c420200020856a6c020a0041910eb98120f0000d1738680201128dd90722d72110002700cb9c02060008987385c0a0a0065916e9142409007c396f1042a070008d8659c4060200024838b2c02020001c8629ec02060001007289c020200da8f4babc2c07000c9f0fb98060901a2613faf842190009cf5d22c06030002700bb9c020600022f45ae802010020df3eb0c0c0f006ed75ba381e050002184eaac0202001388639dc0a0a0188df1bb7c3c0f128dd90322d72110003e77385806030005107289406060035795726412090002700ab9c02060001806b95c0206000551639d404170005bf53a840401003e3132b381221000ea76f10c0a010016777306c1209000f81730042a150d68e9368f986050116c155a68360900027009b9c0206000140708dc020a014b596f0bc5a0f0041910bb98120f0beba91dae8fa05000c9f0db980609002bd96d92c140505ef115e8b4fc090005f1710cc060300027008b9c0206003d0f708d41c0700280147ad80e070188df1ab7c3c0f000130708dc0202000321738380609000298619ec02160083df393241e030002592b35c0201000c9f0cb9806090000a17383802070000ef7288802010001c17383c04010012c1738141c010002174eaa8020500027006b9c0206000961738280e070057c06a9641e060025ef6d134120300024837b2c020200a8c97183c540300027005b9c020601d4d96d8648c0500aaff6d12432050beba91cae8fa050000887382c02020001a8669ac02020032c95ca28120b0001a06799c02020188df19b7c3c0f00027003b9c0206000d97730540e070014695fa080a0500027002b9c02060020df3db0c0c0f00027001b9c020600027000b9c0206001387631dc0a010000c97380c0403005f50669a41e0a00022f44ae8020100da8f4aabc2c070009875f20c06090d68e9358f986050019e1313440a0500419105b98120f0e3710389cd4a0a005469718782a150001496f0fc0207000c07313440601000119710bc0201003827619ec14050002184daac02020013617302c160b09cf714a9ecfc07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_27 : ∀ i : ℕ, i < 256 → A (8*(6912+i)+7) :=
  certified_block 6912 0x0012c1778141c010001806f95c02060000ef768880201000130748dc0202008e11748146c090008d8699c40602000fc9758b40c030116c15aa683609002bd97192c1405002dbf0bbb80e070092375fa3c24030005bf58a8404010000887782c0202000081778180209003e67750b41e0f00a8c97583c5403008e4917ba81e050026b06f93c1222000ab056a9406060001c8669ec0206000d97770540e0700018771928020d0000d87780406060006f872904061609726f0ab5ccc090000c97780c040300021853aac020200422117ba812090002701eb9c02060003297589c0413002dbf09bb80e070025ef7113412030155671b39c360901d4d9718648c050002770f3b4020100025942b18020d00aaff7112432050a992f0f87da469001b71153ac0a05008e4916ba81e05000cc1153ac060510f4c72724d56090013617702c160b0133ef60a243c09003377730741e3701df4836b44460e0009cf6122c0603000119750bc0201000c9f1fb980609000f877112c0a0f000f1f768680e070000a97704402010041911eb98120f0006ef7703c0a05002dbf06bb80e070003397700c0a0f006ed75fa381e05000a295d254060900009f7703c0203000597750b40609002dbf05bb80e07008e4915ba81e050000d17686802010001a06b99c020209726f05b5ccc090001a86a9ac020200021753aa802050beba928ae8fa0500022f4aae802010007d97701c0e07000cd10b3b4060b00055f770240a05002dbf02bb80e0709726f03b5ccc090001007589c020200027f77024060301e24f710c47203000759709380603000401770140a05000c9f1eb980609000cc1133ac060500005f770140205000c073934406010e37103f9cd4a0a0001717700c06030134d06f81ca2120000477700c02010000297700402010005107589406060002593335c0201001387671dc0a010012df691bc0a0d0023385fa340e0e00422114ba8120908349f0cb58ba27000900679d406060001c16b19c020d0116c159a6836090010816f1540a050005bf57a8404010029587481c2a2a0d68e93c8f98605008e4913ba81e05018831710cc62150083df3f3241e030092375ea3c2403000277093b402010beba927ae8fa050016c7730ec0e0700021852aac02020008d8689c406020003217683806090001806e95c020600da8f4fabc2c07001b71113ac0a050002701bb9c0206000cc1113ac060510f4c72524d56090001c17683c04010012c1768141c010000ef758880201002bd97092c1405000277073b40201000fc9748b40c03000469768180a0b0002483db2c020209cf714f9ecfc070018b1711140e150026b06e93c1222001388669dc0a0a04341967154a2090000887682c020200a8c97483c5403007f3f7085c3c41000277053b402010059c85da3c1a1a000f6f748ac0c090396f16a88cc407000c9f1cb980609008e4911ba81e0500104f6f14c0a050000d876804060600022f49ae8020104690f678e8be1f0000c97680c040300b0df718f83609000277013b4020100020859a6c020a000cc10f3ac060500021752aa802050057c06d9641e06006ed75ea381e0501df4834b44460e0113e144af83219001ce807b9c0a3200010f7508c020b008e4910ba81e0500218f75084160b005027730cc22110a6ac85196d220e00ebb9659b8362d0d68e93b8f9860500231f71908120901a26143af8421901286941b0c340d0028014bad80e0700351f5b25c120300422110ba812090009e15f23406030000d87586c02060001a06a99c02020001a8699ac0202008e490fba81e050b9fd81ab0cf216000131730dc0205001109750840e07000cc10d3ac06050000f97508402090009a061a14060e0091907485c42020000d17586802010008f7671cc060f00041908ba8021d0042210fba812090beba925ae8fa050006b871904060a0005bf56a840401008e490eba81e0500190042b0c0a0a0002593135c020101241731354320f0001007489c02020001876d16c0201000b497585c0c03000c073734406010003a771904040500036f728e40409000191738b8021100146962a080a050092375da3c2403000cc10b3ac0605008e490dba81e050003e775858060300d43953a942c0b0007d07584c0a0a0005107489406060021b062a040e0e00d071492dc2a150003d07585406020003082ab6c021601cd500db9c4216003827649ec14050016777506c1209000ab8758340e0e0008d8679c4060200022f48ae80201002250718fc120600027017b9c0206001b71093ac0a05000ea77110c0a01000cc1093ac06050beba924ae8fa050001806d95c0206011a21659cc3c0f116f510f285520d0042210cba81209008e490bba81e050011f86d91c0a320005f1730cc06030003217583806090002593fb18020d00021751aa80205001de155a840c11002bd96f92c1405000130728dc0202008e11728146c090001c17583c04010000ef7488802010009cf5f22c0603000fc9738b40c0300027016b9c0206000a295b2540609000469758180a0b0396f16988cc4070006b7711040609006ed75da381e050002483bb2c0202008e4909ba81e0500a8c97383c54030000887582c02020000817581802090002395d23c0211000f6f738ac0c09000b495f2140627001b71033ac0a050025ef6f1341203 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_28 : ∀ i : ℕ, i < 256 → A (8*(7168+i)+7) :=
  certified_block 7168 0x002e210dbc80e0700027f093cc0203001677790043609000b8050ad4061a0001877116c02010133ef63a243c09002dbf19bb80e0700032179838060900027026b9c0206000d48768dc0a0a000ab059a94060600071106bcc04090000a1798380207002e210cbc80e070001c17983c0401000ea77510c0a010005f1770cc060300027f073cc020300022f4eae802010000ef788880201008e4920ba81e050002593935c02010004c8788840606001521778581227000130768dc0202000fc9778b40c0300071103bcc04090000887982c020200008179818020900027f053cc020300011978878020d00280150ad80e070001807195c02060002890abc8020b00a8c97783c5403002bd97392c14050009e163234060300027f033cc02030002771b3b402010b9fd826b0cf2160000c97980c040300027f013cc02030d68e9418f9860500da8f53abc2c0701d43f11bb84209008e1164a1c240900027025b9c02060086793d3441e0f0008d86b9c406020290b75f23c620700351f5f25c1203001c0710bb80a2300146966a080a05067f082db2ca2360ab9a940a98f20b002dbf17bb80e0709cf71539ecfc07003827689ec14050013617902c160b0025ef73134120301d4d9738648c0500024842b2c02020beba92eae8fa05002e2107bc80e0700175756aa80a05002ba1788581e090001677900406110000a97904402010000d87886c02060006ef7903c0a05002e2106bc80e070003397900c0a0f0000d179024020d00923761a3c240300009f7903c020301df483ab44460e002e2105bc80e07000149750fc0207002dbf16bb80e070000d17886802010116c15ca6836090091907785c42020001ff5da680207008e491eba81e050092b7731142e170007d97901c0e070003a878844061200055f790240a050005bf5aa840401000c1149af8061f000277193b4020100027f790240603000b497885c0c030001007789c0202000401790140a050013a17883c140f00022f4dae8020100005f790140205000777788180e15000ab058a9406060001717900c06030003e77885806030000477900c020100002979004020101e24f730c472030014506b98c0a320001a86c9ac02020003d07885406020beba92dae8fa0500641977064321900ed9f5f1b436630028014fad80e07116f511f285520d00021855aac02020b9fd824b0cf2160009e16e96806270134d07181ca21200d43957a942c0b000121770a4020b006ed761a381e0500c4317508c4623002dbf14bb80e07000cd1173b4060b001ce76f17c0e070042211dba81209000a295f25406090008676d998060300024841b2c0202000321788380609002059691dc0e07001081711540a0501d43f0bbb842090016c7750ec0e070002593735c0201000c9f24b9806090001c17883c04010012c1788141c010304116f8c49c09000277173b402010000ef778880201001518778141e1e002dbf13bb80e07000130758dc0202008e11758146c09000fc9768b40c030001807095c020600054f77074061b009ad96d1942a070000887882c020200008178818020900175755aa80a050011496f1740a0f000cc11b3ac060500a8c97683c540300146965a080a050008d86a9c4060200025944b18020d000f6f768ac0c090000d8788040606001c0707bb80a23002dbf12bb80e070000c97880c04030021b065a040e0e00018772928020d09726f12b5ccc09001c39393340a37000cd1153b4060b0009876520c060900026840b2c020e01d43f07bb8420900923760a3c24030d68e93f8f9860500104f7114c0a0500022f4cae802010002e04dadc021601d4d9728648c0501d43f06bb8420900218f77084160b0005bf59a84040101cd501bb9c4216005469768782a150042211bba81209000277153b402010073875aa681e2300618f6a9b81e0f0057c06f9641e060049e77705c2a11000ab057a9406060000d87786c020600231f7390812090028014ead80e0701d43f03bb8420900024840b2c020200153f750cc0e1501d43f02bb84209001109770840e0701d43f01bb84209008e491aba81e0500021854aac02020000d17786802010091907685c4202001249768980e0b001b71193ac0a05003e313bb381221000cc1193ac0605000c9f22b980609013f413fb283609000ab957294060f00248f7784c1c07003c27472e412390e3710419cd4a0a0001a06c99c02020001007689c02020004574b2e4021f0001a86b9ac020209726f0fb5ccc09000b09768980a050019e13b3440a050001717114402030018384dadc0a0a0007597193806030003e7778580603000277133b40201008e4919ba81e050012d87784c12060002894132402110005107689406060003d07785406020001876f16c02010008f7691cc060f09726f0eb5ccc09000a87768280e230009e1612340603000f81770042a150d68e93e8f986050008676c9980603000711748b806210055f16b9a41c0700351f5d25c1203000c9f21b9806090beba92aae8fa050002593535c0201001677770043609002250738fc1206008e1162a1c240900419120b98120f01df4837b44460e000ea77310c0a01008e4918ba81e0500022f4bae80201001b71173ac0a050002e04cadc02160005f1750cc06030002701fb9c0206014b59730bc5a0f0001c17783c0401 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_29 : ∀ i : ℕ, i < 256 → A (8*(7424+i)+7) :=
  certified_block 7424 0x0005107a89406060002b1453340213000ab87b8340e0e00036f788e404090016777b06c1209001a08759340e0e0001c86b9ec0206002e497b04422110003a77790404050002407b8140612001b71273ac0a050009876920c0609000cc1273ac06050065917691424090001717514402030002702cb9c02060005516c9d40417000257790bc02170003217b838060900021859aac0202006f91373741a0d0beba934ae8fa05002e2119bc80e070000a17b8380207008e4927ba81e050001c17b83c04010012c17b8141c01000630788d406120d68e9458f98605002250778fc120609726f21b5ccc090004697b8180a0b0000ef7a888020100027f173cc020300022f51ae80201000ea77710c0a01050091668690e0f0003207b80c0a0a0000887b82c02020000817b8180209000fc9798b40c030002593d35c0201008e11788146c0900024846b2c020200da8f56abc2c07005f506f9a41e0a000277233b40201002e2118bc80e070000d87b8040606000867709980603003e67790b41e0f0000c97b80c0403001b117b0341a0d0001ff60a6802070116c15fa6836090055f16f9a41c0700175759aa80a0509cf71569ecfc07002bd97592c140500021759aa802050006b77710406090019004bb0c0a0a00b8786c9b42e26008e4926ba81e050c61694c9056c0d00ca2f73144361b000c9f2cb980609000cf9153cc06090005bf5da8404010228f95aa8454150013617b02c160b002e2117bc80e070001e169204020b0beba933ae8fa0500422126ba8120901d43f1bbb8420905ef11678b4fc0900027f153cc0203006ed764a381e050000a97b04402010083df473241e030006ef7b03c0a0501df2f5f25c4e13000119790bc02010000d17b024020d000ab05ba94060600009f7b03c02030008d86d9c40602000cc1253ac06050002c77b02c06090b9fd82bb0cf216002dbf1fbb80e070000d17a86802010294f04baec5a1e002e2116bc80e07000597790b406090091907985c42020d68e9448f9860500071113bcc040900055f7b0240a0500041923ba8021d00146968a080a050038276a9ec140500027f7b02406030396f16f88cc407000b497a85c0c03000c07413440601000cf9133cc06090001007989c020200005f7b0140205000c9f2bb9806090007777a8180e150001717b00c060300024845b2c02020000477b00c02010000297b0040201002e2115bc80e0700027f133cc0203000d6029b9406220020df4ab0c0c0f0003d07a8540602001de15ca840c1100051079894060600036f778e404090beba932ae8fa05000ab87a8340e0e09726f1eb5ccc090003a776904040501e24f750c472030ba2793bab4fc1500da8f55abc2c0700075974938060300923763a3c24030b9fd82ab0cf216000121790a4020b00071111bcc04090019004ab0c0a0a0001a06f99c0202008e4924ba81e05008817739382a150c61694b9056c0d0003217a8380609012821750ac562b0001a86e9ac020200027029b9c020600175758aa80a050000a17a83802070188df30b7c3c0f0001c17a83c04010012c17a8141c0106af712935ca21b01df483db44460e0009617a8280e0700027f113cc02030000ef798880201001ce77117c0e0709726f1db5ccc090004c8798840606001081731540a050228f959a845415000cc1233ac06050002593b35c02010009cf6522c0603000298699ec0216116f5125285520d0d68e9438f986050055f16e9a41c070059c862a3c1a1a0007110fbcc040900041921ba8021d00a8c97883c54030000d87a80406060001c16f19c020d0020596b1dc0e070000c97a80c0403002bd97492c1405000ab05aa94060601d43f17bb842090002771f3b4020105ef11668b4fc09001c2002bcc0a1e002dbf1cbb80e070013876b1dc0a01009ad96f1942a07051e106a914c60600027f0f3cc020300c7a77313c36090002396323c021100018774928020d000a296125406090009a066a14060e00010f7908c020b000d61798081e1900218f79084160b002e2111bc80e0700022f4fae8020100021857aac02020007110dbcc0409003219790741e0f0002085ea6c020a00104f7314c0a05001e6f6f9380e3f000f1f798680e070000d87986c020600081f7116c061500146967a080a0500280151ad80e07000e077888c0c15003827699ec1405008e4922ba81e050007110cbcc0409001109790840e0700231f75908120900027f0d3cc02030000d179868020100da8f54abc2c070057c0719641e060091907885c4202000131770dc02050001c8699ec02060083df453241e030035795f26412090007110bbcc04090beba930ae8fa050155672539c360900027027b9c0206001b71213ac0a05000b497985c0c03000cc1213ac06050001007889c02020013a17983c140f00923762a3c24030d68e9428f98605000b09788980a05000c073f34406010006b875904060a0003e779858060300027f0b3cc02030002771d3b402010012d87984c120609726f1ab5ccc09000fb9739180a230003d0798540602008e4921ba81e050001ff5ea6802070003a77590404050001717314402030007597393806030001a06e99c020200419127b98120f00024843b2c02020a6ac85696d220e00071108bcc04090005bf5ba84040100422121ba8120901b57f4eab84639 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_30 : ∀ i : ℕ, i < 256 → A (8*(7680+i)+7) :=
  certified_block 7680 0x0007d07d84c0a0a0012d87d84c12060013876f1dc0a010009006f9d406060003d07d854060200028922bc8020b0009cf6922c06030133ef68a243c090026175f2940e070002484ab2c02020008d8709c406020002594db18020d0016777d06c12090006b879904060a001b712d3ac0a050001ff63a680207000cc12d3ac060505ef116a8b4fc090ab9a948a98f20b0116c162a68360900022f5d2a4020d0396f17288cc407151eb70c965d4030003a7799040405001a08779340e0e008e492dba81e05007c39791042a0709726f28b5ccc09006ed767a381e050002577b0bc02170000a17d83802070003b739b78021b0001c17d83c04010012c17d8141c0100017177144020300029f033ec020d00027031b9c0206000c9f32b9806090004697d8180a0b0005bf60a8404010006307a8d406120000ef7c88802010002175caa8020501d43f24bb842090005f17b0cc06030002594135c02010000817d81802090021b06ba040e0e0007111fbcc040909cf71599ecfc070003083cb6c0216000ea77910c0a010001197c878020d0007987694406120001307a8dc0202151eb709965d4030001877516c020110f4c73724d56090000c97d80c04030beba938ae8fa0500a8c97b83c5403002c3739b780e15000ab05ea9406060001a8719ac0202151eb708965d4030030897396c14230000ef7d044020d09726f27b5ccc09038bb7651d4824100020862a6c020a008e492cba81e050d68e9488f98605151eb707965d40300027f1f3cc0203000277293b40201002e2120bc80e070006b7791040609002bd97792c1405000867729980603151eb706965d4030001997c85802130042212cba812090001807595c020600024849b2c0202000d2f04be8060f00923766a3c24030055f1719a41c070000a97d04402010002594cb18020d0006ef7d03c0a05151eb704965d403000d2f02be8060f0e37104a9cd4a0a000cf97d0241209000c074534406010001197b0bc0201107ba13892da40f151eb702965d4030002986c9ec0216151eb701965d403151eb700965d4030000d17c8680201001b712b3ac0a050025ef771341203000cc12b3ac06050007d97d01c0e07013f4148b2836090091907b85c420200aaff7712432050007111dbcc040900248f7c84c1c0700027f7d0240603001e6f711a40e15000149790fc0207000b497c85c0c030beba937ae8fa05051e106d914c60600005f7d0140205000261711a402150001007b89c02020001717d00c0603000f877712c0a0f0000477d00c02010000297d0040201003877798b41c2300022f53ae802010012d87c84c12060057c0749641e0600280155ad80e070003d07c85406020001917515c020b0017575baa80a0500026848b2c020e00027f1d3cc02030002175baa802050005bf5fa840401000c9f30b9806090064197b0643219001729790f40e07002edf7b09c1a0d002dbf25bb80e07018aa133b843c0f0228f95ca8454150038276c9ec14050009e167234060306a3985a86d42360014696aa080a05008e1168a1c240901e24f770c472030013e87a8b40e0e0003217c83806090128694cb0c340d00075976938060301df4841b44460e000277273b402010000a17c838020700024848b2c02020001c17c83c04010012c17c8141c01000d2f798d80a0f008ef8788cc321e0009617c8280e07000630798d406120004697c8180a0b000140798dc020a0000ef7b88802010007111bbcc040900020861a6c020a0001a07199c02020003207c80c0a0a0000887c82c02020000817c8180209000cf93b36406210002593f35c0201000fc97a8b40c03008679433441e0f000130798dc0202002dbf24bb80e07013f4147b283609000cf91b3cc06090002702eb9c020601d43f20bb84209001081751540a050000c97c80c0403000c9f2fb9806090002185aaac0202001b71293ac0a0500923765a3c2403000cc1293ac060500027f1b3cc02030002674d30c020f018089750c462310008677199806030007111abcc04090002891cbc8020b030411738c49c09002bd97692c1405002e211cbc80e07002e317494c1419008e4929ba81e05000d602db9406220188df34b7c3c0f0ba2793eab4fc1500010f7b08c020b0001c17119c020d00218f7b084160b0046a17b0542a1508dd395d8dd340b00022f52ae8020100018776928020d00422129ba81209002ba17b8581e090001ff61a680207000f1f7b8680e070009cf6722c0603009ad9711942a0700432f7b04c2a1509726f23b5ccc0901df4840b44460e00071119bcc04090030576b1f4120f01d4d9768648c050013876d1dc0a010011097b0840e0700104f7514c0a050000d17b86802010002702db9c02060128694bb0c340d00024847b2c020200153f790cc0e15000277253b40201000c9f2eb9806090003a87b84406120008d86e9c40602000131790dc0205001299778f40c1b02feff552b4660d0011597a8880e13000b497b85c0c030e3710489cd4a0a008e4928ba81e0500027f193cc02030001007a89c02020057c0739641e0600071118bcc040900041926ba8021d000b097a8980a050003e77b8580603002dbf22bb80e07000ab05ca9406060012d87b84c12060038276b9ec140500146969a080a050003d07b85406020006b877904060a0099e97907c3e1f (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_31 : ∀ i : ℕ, i < 256 → A (8*(7936+i)+7) :=
  certified_block 7936 0x0001007e89c02020005bf63a840401000d490b3fc06010007d07f84c0a0a000b097e8980a05151eb71a965d403004fe1572ec160b0003d07f85406020032c96ba28120b00075710bf40413000cb13f374061b009ad9751942a0701286951b0c340d0017575faa80a050005107e89406060012df731bc0a0d0002175faa80205002c373eb780e15002dbf2ebb80e0700da8f5cabc2c0700028f093fc02050092c71b3e41e0f000d49093fc06010500916b8690e0f0006b87b904060a002059711dc0e0700351f6725c120300bb677315c32410003217f838060900923769a3c2403000ab061a940606151eb719965d40300027036b9c02060002594535c0201001387711dc0a010001c17f83c04010012c17f8141c010002484db2c0202000d49073fc060100022f57ae802010030576f1f4120f008e4932ba81e050e37104e9cd4a0a0065917a914240900153f7b80c1c3f000f017e80c1c1f0000ef7e88802010003207f80c0a0a0000887f82c020200027f273cc0203000d49053fc06010001407c8dc020a0005f17d0cc06030013297a8dc0c2d0007570dbf404130022507b8fc1206151eb718965d40300d43960a942c0b000d49033fc060100071126bcc040900028f013fc02050000c97f80c0403000d49013fc0601000ea77b10c0a01002dbf2dbb80e070188df3bb7c3c0f0002772f3b4020100a8c97d83c540309726f2db5ccc090038276f9ec14050001ff65a6802070002185eaac0202002617612940e07002ae048b440e0e04341971154a209006ed769a381e050001877716c020100128013bd4063a0014696da080a050001a07499c0202151eb717965d4030beba93cae8fa05001b71313ac0a05000c9f36b980609000cc1313ac0605008e116ba1c240900027035b9c02060002396923c02110006b77b10406090030e76d1fc12210001a8739ac02020000a97f0440201002bd97992c14050006ef7f03c0a05000f1f7e8680e070000d87e86c02060000d17f024020d00071125bcc040900009f7f03c02030c6169529056c0d0005bf62a8404010001807795c020600422131ba812090001197d0bc020101d43f29bb842090d68e94b8f986050000d17e868020100b0df7a8f836090017575eaa80a050007d97f01c0e070002594fb18020d0002175eaa802050027b17d8481e210055f1739a41c070002484cb2c020200027f7f02406030228f95fa84541501d4d9798648c050004017f0140a05000b497e85c0c030155673339c360900005f7f01402050013a17e83c140f00280158ad80e070001717f00c060300027f253cc02030000477f00c02010000297f00402010003e77e8580603014907798e45415000b097d8980a050012d87e84c120600b878709b42e260a6ac85d96d220e0003d07e854060200075704bf40413152be108955dc11000c9f35b980609001ce7751540e3100027034b9c0206008e4930ba81e050beba93bae8fa05000cd12d3b4060b01d7187297c5a1e02feff592b4660d003579652641209151eb714965d403000900709d406060083df4d3241e0300036f7b8e404090017297b0f40e07051e106f914c606003f514334412330008d8719c406020001217d0a4020b0003217e8380609002e2125bc80e070003a77a90404050002772d3b4020104dcff3d32486430000a17e838020702e677729587e150001c17e83c04010012c17e8141c0101e24f790c472030002185daac0202151eb713965d40300bf3763a682a150004697e8180a0b0002594335c020100071123bcc04090001ff64a6802070000ef7d88802010128694fb0c340d0003207e80c0a0a0000887e82c02020000817e81802090009a06ba14060e001b712f3ac0a05000d2f12be8060f000cc12f3ac0605000f4f791240a0d00618f719b81e0f000fc97c8b40c03003d0f7b8d41c07151eb712965d4030299e76124c62310001307b8dc02020000c97e80c04030002594eb18020d0002484bb2c02020001c86e9ec02060009e1692340603002e2124bc80e070046407a8e41e160001a07399c0202002dbf2abb80e0700027f233cc02030005bf61a8404010042212fba812090beba93aae8fa0510f4c73924d5609001081771540a05151eb711965d4030002e056adc02160001a8729ac02020003297c89c0413001ce77517c0e0701df4844b44460e000d610dbe80619000c0747344060100280157ad80e0700022f55ae80201002bd97892c1405000d2f10be8060f09cf715a9ecfc0700233868a340e0e0001b7729a8020b002ba17d8581e09000867739980603151eb710965d4030000d87d86c02060049e77d05c2a11000ab05fa94060601d43f26bb8420900028177938021700020863a6c020a000f817d06c0e150055f1729a41c07002e2123bc80e0700351f6525c12030011097d0840e070000d17d86802010000f97d0840209000d610bbe80619008e492eba81e05151eb70f965d403107ba13a92da40f00923767a3c24030091907c85c42020012497c8980e0b00248f7d84c1c0700027032b9c0206009ad9731942a0700104f7714c0a05000b497d85c0c030002772b3b40201000ab95f294060f00d4395ea942c0b0020596f1dc0e07000c407d8440e0e0001007c89c02020128694eb0c340d002f817c83c241f0003e77d8580603000b097c8980a05 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_32 : ∀ i : ℕ, i < 256 → A (8*(8192+i)+7) :=
  certified_block 8192 0x0003e78185806030001008089c02020001317f0dc02050002703bb9c020600028f193fc02050002594935c0201000d49193fc06010001b7769a8020b00231f7d90812090021b070a040e0e006ed76ca381e05000ab8818340e0e0012997d8f40c1b0002cf0cc080211008e116ea1c240900051080894060600104f7b14c0a05151eb722965d4030055f1769a41c0700d43963a942c0b0009e16d23406030007112dbcc0409000277353b402010134d057af4361200190055b0c0a0a0002cf0bc080211001b71373ac0a0500032181838060900022f5aae80201002dbf33bb80e0700036f7e8e40409009ad9771942a07001ccf0740c0a0509726f33b5ccc090001c18183c04010012c1818141c0102feff5d2b4660d0012d9751b40a19000961818280e0700021861aac0202000469818180a0b0003a77d90404050036e1652841215000cf92d3cc0609001ccf0540c0a0501d43f30bb84209007c397d1042a070000ef80888020100008181818020900738766a681e230004c8808840606151eb721965d40300028f173fc020500027f2d3cc0203000d49173fc06010002cf08c0802110005bf65a8404010000d88180406060e3710519cd4a0a0007597b93806030000c98180c0403000fc97f8b40c03001387731dc0a010002cf07c0802110008d8749c40602003d0f7e8d41c070007112cbcc04090396f17688cc4070001307e8dc0202008e117e8146c0900a8c97f83c5403000ea77d10c0a010092376ba3c24030290b76923c620700351f6925c12030188df3fb7c3c0f00175761aa80a050002892dbc8020b000d2f20be8060f00021761aa80205002dbf32bb80e070002895132402110013618102c160b009489133fc1e0f151eb720965d4030002cf03c080211013f414fb283609008e4936ba81e050083df513241e03000ab063a9406060009cf6d22c06030000a98104402010001877916c02010006ef8103c0a0501fae109bfc4411000f1f808680e0700028f153fc0205000cf9810241209000d49153fc0601011a21729cc3c0f0001a07699c020209cf715e9ecfc0704341973154a209002bd97b92c1405116f5137285520d04029965a3c841b0009a06ea14060e0000d18086802010006f87c90406160007d98101c0e070007112bbcc040900055f810240a050002684fb2c020e0001a8759ac02020003a880844061200027f810240603151eb71f965d4030091907f85c420200022f59ae802010005977f0b40609000b498085c0c0300005f8101402050002892cbc8020b00025952b18020d0001718100c0603002e212cbc80e070000478100c020100002981004020101d4d97b8648c050001007f89c02020d68e94e8f986050025ef7b13412030012d88084c1206000b097f8980a05001b71353ac0a050003d080854060200021860aac02020012997c8f40c1b000d49133fc06010e3710509cd4a0a01d43f2ebb8420900027f2b3cc0203000b91572f406150005107f894060600419139b98120f000a9f55aec042f0001917e8b80211151eb71e965d40300075716bf404130002594735c020101241747354320f0beba93fae8fa0500422135ba812090007112abcc04090023386ba340e0e0ab9a94da98f20b00036f7d8e404090005bf64a8404010017297d0f40e07000c1155af8061f00a9987c8e436120000a18083802070020b7033e40a410001c18083c04010012c1808141c010057c0789641e060003a77c9040405000961808280e07000298709ec02160019e14b3440a0500075715bf40413000c9f39b98060900028f113fc020500175760aa80a05000c074b34406010000ef7f88802010000888082c0202151eb71d965d4030004c87f88406060092376aa3c24030008d8739c4060200030842b6c02160007597a938060309726f30b5ccc0900092f4db2404290396f17588cc4070000d88080406060022507c8fc1206000fc97e8b40c030000c98080c04030128217b0ac562b003d0f7d8d41c070001e16f204020b00190053b0c0a0a0001307d8dc020209cf715d9ecfc070134d055af4361200a8c97e83c540300324f7f014361b0017895f2ac0a190028015aad80e07000f6f7e8ac0c090001af7f08402130094890b3fc1e0f00028f0f3fc020500422134ba81209000d490f3fc060100022f58ae802010d68e94d8f986050002892abc8020b000cd1313b4060b0003297e89c0413002e212abc80e07003827709ec14050beba93eae8fa050002484eb2c020200d43961a942c0b00218f7f084160b0001a07599c02020e37104f9cd4a0a02feff5b2b4660d002ba17f8581e090002675330c020f000f1f7f8680e070014696ea080a0500027f293cc0203000277313b40201001ce77717c0e07000c9f38b980609000551719d404170001a8749ac02020116c165a6836090002185faac020200027037b9c0206000d490d3fc06010000d17f86802010009e16b23406030001807895c0206001b71333ac0a0508dd39628dd340b000cc1333ac060500183859adc0a0a000867759980603013f414db2836090091907e85c42020012497e8980e0b008e4933ba81e0500030841b6c0216000b497f85c0c0300153f7d0cc0e150089c73f36c1e2701d4d97a8648c050ba27945ab4fc150055f1749a41c070001317d0dc0205000d2f1abe8060f (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_33 : ∀ i : ℕ, i < 256 → A (8*(8448+i)+7) :=
  certified_block 8448 0x001ccf1940c0a050003d0838540602000131810dc02050005bf68a8404010181d747b5c3c2d000289553240211000ab8838340e0e151eb729965d40300022f5dae8020101d4d97e8648c0500c7a77d13c3609003827749ec14050001a8789ac02020002703fb9c02060005777a974041d002dbf38bb80e07013f4153b2836090002086aa6c020a000191818b802110133ef6fa243c0900086779998060300027f333cc02030001c8749ec0206000551759d4041700104f7d14c0a05005f50789a41e0a0009a071a14060e0000a183838020700028f213fc02050001c18383c0401000d49213fc060100036f808e40409000d6127be80619000961838280e070006b87f904060a00175764aa80a050001c17919c020d00071132bcc040900021764aa802050024098303c1e0f00092f52b2404290003208380c0a0a0000888382c02020000818381802090000ef828880201002e2133bc80e0701d43f35bb84209006ed76ea381e05151eb728965d403000b3763aa8061b007c397f1042a07008ae771a04241b0000d8838040606002ae04fb440e0e001b713b3ac0a050000c98380c04030005f1810cc06030065917e9142409000277393b402010012df771bc0a0d000fc9818b40c0301a26158af842190001ff6aa68020701df484db44460e0d68e9528f986050022507f8fc120600024853b2c02020086794f3441e0f000371810a4021d000130808dc02020001717d1440203002dbf37bb80e070155673d39c3609000f6f818ac0c0900d43965a942c0b000ea77f10c0a010002703eb9c02060beba944ae8fa050013618302c160b0149614935c361b0033df7f8941c31000d800bc1406120032c96fa28120b0023386ea340e0e000900759d406060008d8769c40602001387751dc0a010000a9830440201151eb727965d4030006ef8303c0a05002ba1828581e090003398300c0a0f00028f1f3fc02050000d88286c0206000d491f3fc060101fae118bfc4411002e2132bc80e070002c78302c060900021863aac0202013f4152b2836090006b77f104060900022f5cae80201003057810045a0f1247d92b2c552270000d18286802010007d98301c0e0701df2f6925c4e13000119810bc0201000987771a40621000d6125be80619002bd97d92c140500027f830240603002fa914c080e150002594b35c0201000401830140a05005f01808842c210091908185c42020001a07899c020200351f6b25c1203000597810b406090001718300c060300027f313cc02030000478300c0201000029830040201011a21749cc3c0f00026852b2c020e0003e7828580603151eb726965d4030001008189c02020012d88284c12060133ef6ea243c090018385dadc0a0a0001a8779ac020201d2d77d8887e15006e417e878323700175763aa80a0500071130bcc04090001497f0fc020700021763aa802050025ef7d134120301df484cb44460e00086778998060300051081894060600028931bc8020b00146971a080a050beba943ae8fa050d68e9518f98605000191808b802110ba2794aab4fc1500024852b2c0202010bf878904464601d43f33bb8420900028f1d3fc020500da8f60abc2c07000d491d3fc06010055f1779a41c07152be120955dc11006ed76da381e050000a182838020700036f7f8e404090001c18283c04010012c1828141c010017297f0f40e070009877120c0609000961828280e07151eb725965d40309cf71609ecfc0700afaf7b1343223001ccf1140c0a050002406fa1c0212000277373b402010003a77e9040405000cc1393ac06050000888282c02020000ef818880201008e4939ba81e05006f91453741a0d0004c88188406060057c07a9641e060002e05cadc02160083df533241e03013f4151b283609000d487f8dc0a0a0000d882804060601e24f7d0c472030001407f8dc020a0000c98280c0403008ef87e8cc321e002617652940e07000fc9808b40c0301286955b0c340d0007597c93806030022507e8fc120600022f5bae80201003d0f7f8d41c07002e2130bc80e07000d2f24be8060f0001307f8dc020200a8c98083c54030002703cb9c0206001ccf0f40c0a05000900749d40606151eb724965d4030008d8759c406020396f17788cc40701fae113bfc441100248f6aa380e31000cf92f3cc060900028f1b3fc0205051e1073914c6060005bf66a8404010002cf10c0802110beba942ae8fa050092c7253e41e0f00041937ba8021d00010f8108c020b01df484bb44460e00027f2f3cc02030046a1810542a15018aa13fb843c0f0092376ca3c24030200cf6d204562b000f1f818680e070000d88186c02060018385cadc0a0a10f4c74124d56090049e78105c2a110d68e9508f98605001ccf0d40c0a05003c8154b0812270010817b1540a0500024851b2c0202008e4938ba81e05002dbf34bb80e070000d1818680201002bd97c92c14050030578106c1e0f0001a07799c0202151eb723965d4030006f87d90406160133ef6da243c090003a8818440612003827729ec1405001ce77917c0e07002fa90cc080e150091908085c4202001249808980e0b000b498185c0c03001388739dc0a0a00da8f5fabc2c070001807a95c02060001a8769ac0202001ccf0b40c0a050001c8729ec02060ab9a94fa98f20b009489173fc1e0f (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_34 : ∀ i : ℕ, i < 256 → A (8*(8704+i)+7) :=
  certified_block 8704 0x006f914b3741a0d01df4851b44460e0002e803c2c021200233871a340e0e008e4940ba81e050005108489406060128695ab0c340d0001a07b99c02020001807e95c02060030897c96c142301d4d9808648c0500151872a1c0a1e001c073abb80a2300032185838060900167785004360900da8f64abc2c07116f5141285520d013f4156b2836090000a18583802070a6ac86696d220e0001c18583c04010012c1858141c0101d43f3abb842090005777c974041d001ccf2140c0a050001a87a9ac0202000469858180a0b007c601fbac1a6e00104f7f14c0a050051008483436120013e8838b40e0e0008677b9980603003827769ec14050000888582c020200923770a3c24030011497d1740a0f00ad577f12c32190000ef848880201005f507a9a41e0a002a988287c1a2e0004c884884060609726f3cb5ccc0905ef11738b4fc09151eb72e965d403000b918501c12150391f77697c8c230000c98580c04030188df47b7c3c0f0005bf6aa8404010019e1533440a05007c39811042a0700021866aac02020005f1830cc06030009a073a14060e000c07533440601000fc9838b40c0301fae122bfc44110002e060adc0216000c9f43b980609009ad97b1942a07001a087f9340e0e0002594f35c02010057c07d9641e06003d0f828d41c0700a8c98383c540300027f373cc0203000130828dc020200024856b2c020200028f273fc02050007597f9380603000d49273fc0601005a877a9781e2d001ed1799880e310035796d26412090001717f144020300022f5fae80201008e1172a1c240901cd503fb9c42160002773d3b402010000a9850440201006ed770a381e050006ef8503c0a0501df4850b44460e00071136bcc040900028937bc8020b000f1f848680e0700009f8503c0203002e2137bc80e070009e1712340603151eb72d965d40301fae121bfc441100021766aa802050134d07e81ca21200075728bf4041301c1e17d0d46a350041c741b8812330083df573241e030000d184868020100419142b98120f00055f850240a050006b781104060909726f3bb5ccc090008d8789c40602000119830bc02010003a8848440612000298759ec0216001387771dc0a010002cf1fc08021100050f791a4022300005f850140205000b498485c0c030091908385c42020001877d16c0201002bd97f92c14050000478500c02010000298500402010116c16ba6836090006b97d14402290188df46b7c3c0f0003e7848580603152be128955dc110007d08484c0a0a0012d88484c12060001008389c0202003057751f4120f0003d08485406020001877f928020d000b09838980a0509cf71639ecfc0700026855b2c020e0001a07a99c0202008e493eba81e050002817e938021700075727bf40413151eb72c965d40300077f69274022b01d2d77f8887e1500051083894060601d4d97f8648c0500231f80908120900027041b9c02060092c72d3e41e0f002e2136bc80e070025ef7f134120300028f253fc0205011a21769cc3c0f000d49253fc06010001a8799ac0202001ccf1d40c0a0501ffd7770dc7257003827759ec14050000a18483802070003b747b78021b0001c18483c04010005bf69a84040101fae11fbfc4411002dbf3abb80e07000961848280e070009cf7122c06030001b7799a8020b09726f3ab5ccc090001c8759ec0206001729810f40e07000cf9353cc060900419141b98120f0003208480c0a0a0000888482c020200008184818020902feff612b4660d0000ef83888020100022f5eae8020100146973a080a050003a780904040500027f353cc02030007617b164022b0c61695a9056c0d0000d88480406060134d05baf43612151eb72b965d4030000c98480c040300011983878020d000d48818dc0a0a000cd13b3b4060b0002b7810dc0219000140818dc020a01286958b0c340d000fc9828b40c030057c07c9641e0601e24f7f0c47203000c17173fc023700175765aa80a050009877320c0609000cc13d3ac060500021765aa802050beba946ae8fa0500a8c98283c5403000130818dc0202008e11818146c090002773b3b40201000f6f828ac0c0900024071a1c021201a51861a84464601cd503db9c421600030849b6c0216001ccf1b40c0a0500027040b9c0206000261791a402150002396f23c02110001998385802130003298289c041300025957b18020d0001ff6ba6802070555810bbf484210019e1513440a05002dbf39bb80e07002ba1838581e0900028f233fc02050002594d35c0201000c075134406010396f17988cc407000947830640a19151eb72a965d4030008d8779c406020116c16aa68360900432f8304c2a150002cf1bc0802110032c970a28120b09cf71629ecfc0700d43966a942c0b0000d1838680201008647810b43219001109830840e07051e1075914c6060000f9830840209004fe15d2ec160b00ca2f7d00ca21b0e3710559cd4a0a0d68e9538f9860500024854b2c02020018b17f1140e15002bd97e92c140501df484eb44460e0091908285c4202001249828980e0b0039d18304c26130013a18383c140f00028934bc8020b0028015fad80e0701d43f36bb84209002e2134bc80e0700b0df7f8f836090003e78385806030001a07999c02020007d08384c0a0a0001008289c0202001ce77b17c0e07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_35 : ∀ i : ℕ, i < 256 → A (8*(8960+i)+7) :=
  certified_block 8960 0x0003218783806090315c004c2c5a12151eb734965d40301cd5044b9c4216116f5145285520d0000a187838020706af714735ca21b0001c18783c04010012c1878141c010beba94cae8fa05051e1079914c606000961878280e07029bf85cafc5a1e00280164ad80e070001a07d99c02020183487e82ca2360002595cb18020d0304117f8c49c090051008683436120003208780c0a0a0000888782c0202000081878180209000307870040a19004650838e41e1e0032c974a28120b000f018680c1c1f0000ef868880201001518868141e1e00104f8114c0a050004c88688406060000d887804060600286f48b640c4900175769aa80a050000c98780c04030001a87c9ac020200021769aa80205000d97870540e0710f4c74b24d56090008677d99806030011497f1740a0f00022f62ae80201011a21799cc3c0f000d2f848d80a0f002dbf40bb80e070005f1850cc0603000a29712540609000fc9858b40c0309726f40b5ccc09000d2f33be8060f003827789ec14050002893cbc8020b000b3768aa8061b0e37105a9cd4a0a002e213cbc80e07151eb733965d40300a8c98583c540300027046b9c02060055f17c9a41c070013618702c160b000130848dc02020001c8789ec02060c61695e9056c0d001b71433ac0a0500923772a3c2403000cc1433ac06050057c07f9641e06000cd1413b4060b0000a98704402010007598193806030006ef8703c0a05002ae055b440e0e000ea78310c0a0100028f2d3fc0205000cf9870241209000d492d3fc06010000d88686c020600146976a080a050002c78702c0609014b59830bc5a0f0128695cb0c340d08dd396b8dd340b09cf71669ecfc07000277413b40201000cf93b3cc06090021b076a040e0e0beba94bae8fa050000d186868020100055f870240a050007572ebf404130005bf6ca840401003057850045a0f00027f87024060301df4853b44460e00027f3b3cc0203000401870140a05000119850bc02010006b783104060900005f870140205013f4158b283609000b498685c0c0300021868aac0202008e1174a1c24090000478700c0201000029870040201006f914d3741a0d151eb732965d4030396f17c88cc407002dbf3fbb80e070003e7868580603006ed772a381e050007d08684c0a0a0012d88684c1206002bd98192c1405002059791dc0e070001008589c02020008d87a9c406020001877f16c0201000c115eaf8061f000b09858980a0500b0df828f8360900050f7b1a402230003294b37c0217001387791dc0a01001c2038bcc0a1e00026858b2c020e00018781928020d00027045b9c020601fae127bfc4411000510858940606008e4942ba81e0500e0e7828b84623051e1078914c606000bb88489c0a1e000149830fc02070007572dbf40413000321868380609000ab06aa94060600175768aa80a0500022f61ae802010001a07c99c020200021768aa80205007e9060ae41e1e0001c18683c04010012c1868141c010304117e8c49c0900233872a340e0e000961868280e0700a560779cc2a2a00024858b2c0202000d2f31be8060f00419145b98120f0d68e9578f986050020df5cb0c0c0f00036f838e404090003208680c0a0a0000888682c02020000818681802090002595135c02010001a87b9ac020201d43f3cbb842090000ef858880201000f878112c0a0f000d492b3fc06010008677c998060303921950b3c6c1b0000d886804060601fae126bfc44110014408383c12360000c98680c04030003a7829040405002dbf3ebb80e0700071139bcc0409002e213abc80e070002e80dc2c021209726f3eb5ccc0901df4852b44460e0083df593241e0300923771a3c2403000551789d40417000fc9848b40c030001c8779ec02060055f17b9a41c0705ef11748b4fc0909cf71659ecfc07000b8062ad4061a0065918191424090009cf7322c060308dd396a8dd340b00a8c98483c54030003b74ab78021b002250828fc1206000130838dc02020057c07e9641e060290b76f23c620700351f6f25c1203008e4941ba81e05000cc1413ac06050005bf6ba840401000d2f30be8060f000cf9393cc06090155674339c36090294f05caec5a1e0021b075a040e0e00010f8508c020b00021867aac02020002086da6c020a00422141ba81209001260838840e2a000f1f858680e0700027f393cc02030002773f3b4020101a2615caf84219001ccf2340c0a050008f7791cc060f0049e78505c2a110009877520c060900432f8504c2a15008e1173a1c24090002617b1a4021501d43f3bbb842090000d18586802010134d07f81ca212004a7f838942421006ed771a381e050030578506c1e0f0000f98508402090007987f944061200028939bc8020b00071138bcc040900248f8584c1c07002e2139bc80e070e3710589cd4a0a002dbf3dbb80e07000b498585c0c030beba949ae8fa0500022f60ae8020100024857b2c02020008d8799c406020d68e9568f98605000900789d406060228f968a84541500175767aa80a050003e78585806030002e806c2c021200021767aa802050012d88584c1206000d49293fc06010001008489c02020003d085854060200b0df818f836090001ff6da680207000b09848980a05151eb72f965d403000ab8858340e0e000131830dc02050032c972a28120b (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_36 : ∀ i : ℕ, i < 256 → A (8*(9216+i)+7) :=
  certified_block 9216 0x01d4d9848648c05001ce846b9c0a320003208980c0a0a0000888982c02020000818981802090009007c9d406060001808295c0206000e7802c4406220013e8878b40e0e000dbf11444060300036f868e404090000ef88888020100da8f69abc2c070000d88980406060004c88888406060005bf6fa8404010000c98980c04030001a07f99c02020002685cb2c020e0006b885904060a000d97890540e07051e107b914c6060002704ab9c020600a998858e4361200104f8314c0a0509cf71699ecfc07122d712d2bd525b045e015b30c7e1500618f7d9b81e0f0003a78590404050000ef89044020d0beba94fae8fa050005f1870cc0603000fc9878b40c0301d43f42bb842090002397523c02110155674939c36090002a70f44402070002186baac02020001a87e9ac0202151eb738965d4030008677f9980603000d49333fc060102f289749747c5d000cc1473ac06050019e1593440a05000f6f878ac0c0900190060b0c0a0a000130868dc02020d68e95b8f98605000c075934406010000a9890440201005f507e9a41e0a0006ef8903c0a05000cd1453b4060b0003398900c0a0f0001e179204020b000cf989024120900009f8903c0203000f1f888680e070000d88886c02060002c78902c06090038277a9ec1405000ea78510c0a010057c0819641e060002a70d444020700280166ad80e070149615335c361b0083df5d3241e03000dbf0d4440603000277453b402010000d18886802010099517f18c2a150001c87a9ec02060008988885c0a0a00027f890240603002007850d41227018aa14cb843c0f0002176baa80205000e078788c0c1500248f8884c1c070002595535c020101241755354320f000119870bc02010001718900c06030002595eb18020d0000478900c020100002989004020100923774a3c24030091908785c4202001249878980e0b02532981868a21b0004a08689c02220003e7888580603005f01868842c21000597870b40609151eb737965d40300022f64ae80201096191691fcf20b0003d08885406020133ef75a243c090001008789c0202003c815eb081227007e9063ae41e1e000ab8888340e0e00027f3f3cc020300b328838147e2a002bd98392c14050e09a75c9795e230002a70944402070beba94eae8fa05008e4946ba81e0500b0df848f83609000dbf0944406030002e81cc2c02120005108789406060001878116c020100da8f68abc2c0706af714935ca21b00183865adc0a0a00032188838060902e6777d9587e1500422146ba81209002e213fbc80e070008d87c9c406020000a18883802070005bf6ea8404010001c18883c04010012c1888141c01000dbf07444060309cf71689ecfc07000961888280e0701d4d9838648c05000469888180a0b0013877b1dc0a01000d8027c1406120001808195c02060002a70544402070089c74f36c1e270025ef8313412030000888882c0202000dbf054440603000d49313fc06010019005fb0c0a0a0001a07e99c02020002186aaac0202000f018780c1c1f0000ef8788802010128695eb0c340d000dbf0344406030000d8888040606151eb736965d4030006b884904060a0000c98880c040301d2815bb184619001c0740bb80a23001ccf2b40c0a05000f878312c0a0f00011987878020d00048987848061b003057791f4120f0054b98705c2e170003a78490404050032c975a28120b0092b7831142e170001a87d9ac0202001521868581227000d48858dc0a0a0008677e998060300027048b9c0206000140858dc020a00029f353ec020d09726f42b5ccc090001ff70a6802070434197b154a209013f415ab2836090315c00dc2c5a1200a8c98683c5403005f507d9a41e0a003d0f858d41c070016c7850ec0e07008e4945ba81e05000130858dc0202002250848fc120601e24f830c472030002176aaa80205002e213ebc80e07002fa92ac080e150beba94dae8fa050007113dbcc04090116c16fa68360900010f8708c020b00422145ba812090057c0809641e060007598293806030001c8799ec02060000d88786c020600022f63ae80201003219870741e0f000d2f35be8060f00075731bf40413000f4f831240a0d0049e78705c2a1105ef11768b4fc0900923773a3c2403151eb735965d403000277433b402010000d1878680201001ce843b9c0a320033df2d3d40e4d0009cf7522c0603001109870840e070030578706c1e0f00146977a080a050009a076a14060e00d4396ba942c0b00248f8784c1c070133ef74a243c09008647850b43219000cf93d3cc0609000b498785c0c030019e1573440a050c61695f9056c0d0013a18783c140f0091908685c42020002485ab2c0202000c07573440601152be131955dc1108dd396c8dd340b00027f3d3cc02030d68e9598f986050007d08784c0a0a0012d88784c120601f1a841b844646002dbf41bb80e070003d08785406020005bf6da8404010396f17d88cc407000d492f3fc06010315c007c2c5a12000b09868980a0500027047b9c0206001081811540a050113e15faf8321900b0df838f836090002893dbc8020b000131850dc02050002408781406120008d87b9c406020002595335c0201006ed773a381e0500021869aac02020083df5b3241e030003892d3fc02190002cf29c080211002d907b9bc1212 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_37 : ∀ i : ℕ, i < 256 → A (8*(9472+i)+7) :=
  certified_block 9472 0x000d978b0540e07151eb73d965d4030008d87f9c406020e3710609cd4a0a0017576eaa80a05000b49792140627001b714b3ac0a050002176eaa80205000cc14b3ac060500190063b0c0a0a0009007e9d40606030411838c49c090030898296c14230042214bba812090015218985812270026b08493c12220001a08199c020200030855b6c0216008e1179a1c2409018aa150b843c0f002c3753b780e150290b77523c620700351f7525c1203000c9f4eb98060900ad578512c321900a8c98983c54030d68e95e8f986050315c01fc2c5a12051e107d914c606000f6f898ac0c09003d0f888d41c070000a98b04402010284500ec444e1a000130888dc0202008e11888146c090003398b00c0a0f001ccf3340c0a05002250878fc120600009f8b03c02030003298989c04130001a8809ac02020000d88a86c0206000277493b40201000d802fc1406120beba952ae8fa05000dbf1b44406030005bf71a84040100022f67ae80201000fb9859180a230007d98b01c0e070002704db9c0206000ea78710c0a010000d18a8680201005f50809a41e0a00075985938060300027f8b024060300310019c440e0e0006af61b1404170004018b0140a050057c0839641e060001c18119c020d00005f8b01402050001718514402030055f1809a41c070001718b00c0603000b498a85c0c030000478b00c02010000298b004020109cf716b9ecfc07001db013c4c0a0a000c408a8440e0e0038277c9ec14050091908985c4202001249898980e0b0003e78a85806030005517d9d404170006b78710406090002186daac020201a9e16d2944623002dbf47bb80e070003d08a854060210f4c75124d56090001c87c9ec020609726f47b5ccc090001008989c0202000ab88a8340e0e000d49373fc06010001ff73a680207000b09898980a05011b71838e44c3900079f04c540411000cf9433cc06090002408a81406120002a719444020700079f03c54041104029971a3c841b0002cf32c080211000dbf194440603002bd98592c140505ef11798b4fc0900079f00c54041100027f433cc020300030854b6c0216000ab06fa94060608349f48b58ba2700310017c440e0e0014697aa080a050116c172a6836090001c18a83c04010012c18a8141c010009a079a14060e0002485eb2c02020001878316c0201000149870fc02070017576daa80a0500280168ad80e0701286961b0c340d0002176daa8020500231f8690812090133ef77a243c090d68e95d8f986050000888a82c0202151eb73b965d40301d4d9858648c0502e6777f9587e1500071142bcc0409000c075b34406010002704cb9c020602feff692b4660d0008d87e9c406020000ef8988802010025ef8513412030003077b1f402190004c88988406060000c98a80c0403000ab96f294060f0083df5f3241e0302845000c444e1a001729870f40e07008e1178a1c2409002679898541c150002a71744402070013877d1dc0a010555812abf484210155674b39c36090001a08099c02020002cf31c0802110026b08393c12220009877f1a40621000f878512c0a0f00022f66ae802010003a78690404050026176f2940e07000fc9888b40c03001b71493ac0a05006ed776a381e05000cc1493ac0605000140878dc020a00618f7e9b81e0f0005bf70a8404010009e177234060300bad074a4c2a0e00a8c98883c5403107ba15192da40f00f8102ac0c2a2a0002595735c0201003d0f878d41c07008ef8868cc321e0001a87f9ac0202000130878dc0202008e11878146c09006591859142409002250868fc120600a5607b9cc2a2a01df4858b44460e09cf716a9ecfc0701e24f850c4720300218f89084160b000f1f898680e070000d88986c02060001b77f9a8020b151eb73a965d4030434197d154a209000d6139be80619002e2142bc80e070002a7154440207000277473b40201000759849380603017c91848f85a0f000dbf1544406030000d18986802010055f17f9a41c0700028f353fc02050008988985c0a0a000d49353fc06010038277b9ec140500022f6d2a4020d0000f98908402090315c019c2c5a1200248f8984c1c07001d97134440a0f0053b10fc4414190001ff72a680207000b498985c0c03001db00ac4c0a0a0002485db2c02020001c87b9ec02060beba950ae8fa05000c40898440e0e0091908885c4202001249888980e0b0188df4fb7c3c0f0003e78985806030d68e95c8f98605000ab06ea9406060012d88984c12060001678906c02110228f96da8454150003d089854060200280167ad80e07002dbf45bb80e070001008889c020200041947ba8021d0017576caa80a05008e4948ba81e05000b09888980a050002176caa8020500923775a3c240300146979a080a05000dbf1344406030009cf7722c0603002bd98492c1405001ccf2f40c0a0500027f413cc0203000131870dc02050005108889406060021b079a040e0e000d61868d80a19001081831540a05151eb739965d4030396f17f88cc40710f4c74f24d5609001677890043609009489333fc1e0f0000a189838020700310010c440e0e0001c18983c04010012c1898141c01013f415cb283609001db004c4c0a0a000961898280e070009877920c060900022f65ae802010290b77323c620700351f7325c12030008d87d9c40602 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_38 : ∀ i : ℕ, i < 256 → A (8*(9728+i)+7) :=
  certified_block 9728 0x00021870aac02020008d8819c406020009cf7b22c0603151eb741965d4030083df633241e0300923779a3c24030001678d00406110000a98d0440201000f6f8b8ac0c090006ef8d03c0a05000c075f34406010001a08399c02020133ef7aa243c09000cf98d02412090001308a8dc02020009877d20c06090006af64b140417000f1f8c8680e070000d88c86c0206001db01fc4c0a0a000ab072a9406061bdc9007a85ce0e006591889142409002e2148bc80e07001d97234440a0f0007d98d01c0e07000b4071a94061e00055f8d0240a05002ae05eb440e0e0000d18c868020100618f819b81e0f00027f8d02406030008988c85c0a0a001de173a840c110004018d0140a05000ea78910c0a0100071147bcc04090001a8829ac020200248f8c84c1c07000c9f51b9806090001718d00c06030007598793806030000478d00c02010000298d00402010009cf8b82c0c2709726f4bb5ccc091bdc9002a85ce0e0001198b0bc02010beba955ae8fa050002a72344402070001718714402030091908b85c42020012498b8980e0b000dbf2344406030012d88c84c120600026861b2c020e01d43f49bb842090003d08c85406020011598b8880e130005978b0b406090055f1829a41c0700064f71a940419000ab88c8340e0e0001008b89c020200190065b0c0a0a0002595b35c02010124175b354320f000b098b8980a05151eb740965d40300027050b9c02060013887f9dc0a0a000cf9473cc06090134d08681ca2120005bf73a840401014c080bc4c32320032c97aa28120b0038277e9ec14050005108b89406060003218c838060900024861b2c0202001ccf3740c0a0500027f473cc0203010a87831743e1f0000a18c838020700b328878147e2a0001c18c83c04010012c18c8141c010001c87e9ec02060003f1692e4021d0009618c8280e070500917a8690e0f0d68e9608f986050155674f39c360900419150b98120f00022f69ae80201002e2147bc80e070294f065aec5a1e000149890fc02070000888c82c02020000818c818020900030857b6c0216000d8033c1406120002676530c020f00231f8890812090001878516c0201008e494dba81e0501a26165af8421909cf716d9ecfc070000d88c80406060000ef8b8880201001b714d3ac0a050000c98c80c04030002186faac02020315c024c2c5a12000d493b3fc06010014697ca080a05002dbf4abb80e070002a72144402070099208685446460025ef871341203000c9f50b980609000dbf2144406030001808595c02060021b07ca040e0e00aaff87124320500079f15c54041100923778a3c24030011f88591c0a32001ee76eaac0c1b01d43f48bb842090008d8809c40602000e19314140621151eb73f965d4030beba954ae8fa05000fc98a8b40c03030411848c49c090003a78890404050020597f1dc0e07000630898d406120009007f9d40606000140898dc020a0031001fc440e0e0001a08299c020200a8c98a83c54030092b7871142e170e09a7619795e230013877f1dc0a01000f6f8a8ac0c090020df64b0c0c0f0017576faa80a050002774b3b4020100057783974041d000130898dc0202008e11898146c090d57872d3a4fa19002ba18b8581e09001d971f4440a0f002250888fc12060000d88b86c020600618f809b81e0f0028016aad80e0700292765af80e230e3710619cd4a0a00028946bc8020b01e24f870c4720300190064b0c0a0a0008678299806030001a8819ac020200432f8b04c2a150000d18b8680201107ba15492da40f0002e829c2c0212006ed778a381e0510f4c75324d560900064f70a9404190011098b0840e0700024860b2c02020000f98b084020900248f8b84c1c070001b7819a8020b005f50819a41e0a0002a71f4440207000b498b85c0c030057c0849641e06002617712940e07000dbf1f44406030434197f154a2090d68e95f8f986050005bf72a840401000d2f3ebe8060f0091908a85c42020003e78b8580603002c3754b780e150019e15d3440a050012d88b84c1206151eb73e965d4030001678b06c02110003d08b8540602000c075d344060100022f68ae802010083df613241e0301d43f47bb842090001008a89c020200da8f6cabc2c07000c185cb4406120005517e9d40417000b098a8980a0501a26164af8421900233878a340e0e0002408b814061202532984868a21b000cf9453cc06090016778b06c12090001c87d9ec02060006f8879040616001db018c4c0a0a0005108a89406060beba953ae8fa05000131890dc020500b328868147e2a002bd98692c140500027f453cc02030016778b00436090002186eaac0202006f91553741a0d0001c18b83c04010012c18b8141c010001ff74a68020700028f393fc02050009618b8280e07000d49393fc06010004698b8180a0b00022f6f2a4020d05ef117a8b4fc0901d7188097c5a1e0153bf7f1a44623002e2145bc80e070003208b80c0a0a0000888b82c02020014697ba080a050051008a83436120002a71d44402070003078b0040a1901d2d7868887e150c6169649056c0d0002595935c02010009cf7922c0603000ab070a9406060000ef8a88802010002cf34c08021105f67713c248c230000c98b80c04030041914eb98120f152be13a955dc11107ba15392da40f0001808495c0206 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_39 : ∀ i : ℕ, i < 256 → A (8*(9984+i)+7) :=
  certified_block 9984 0x0ab9a963a98f20b0021b07fa040e0e0000d18e868020100027f8f024060302a89787888a21b0008988e85c0a0a0004018f0140a050012608c8840e2a000900829d4060600005f8f01402050009cf7d22c060300248f8e84c1c070001718f00c06030002e832c2c02120000478f00c02010000298f00402010092377ba3c240300da8f70abc2c070013a18e83c140f0009877f20c06090e3710659cd4a0a0133ef7ca243c09014b598b0bc5a0f0001198d0bc02010003e78e858060301286967b0c340d0091908d85c42020012d88e84c1206002fa93cc080e1500022f6cae802010001a8849ac0202000cf984978063300310029c440e0e0011598d8880e130001718914402030005978d0b40609008e117da1c24090057c0879641e060001008d89c020200a491819c82a210006b78b10406090002b1633340213000b098d8980a05008e4951ba81e05006351829c81e0f00027f4b3cc0203000c9f54b98060900089958b7404250001c18519c020d0003893f3fc0219001b71513ac0a050003218e8380609000cc1513ac06050d68e9638f9860500422151ba812090188df57b7c3c0f0000a18e8380207002e214bbc80e070001c18e83c04010012c18e8141c010083df653241e03011a21819cc3c0f006ed77ba381e050002e831c2c02120004698e8180a0b00025966b18020d00175772aa80a0500b0df8a8f83609002bd98992c140500021772aa8020509726f4eb5ccc090000888e82c02020000818e81802090007114abcc0409000c07613440601152be141955dc110051008d8343612003827809ec140500bad079a4c2a0e00027053b9c02060001e17f204020b000dbf294440603000cd14f3b4060b0002397b23c02110000ef8d88802010015188d8141e1e0013e88c8b40e0e0004c88d88406060001c8809ec020610f4c75724d56090c6169689056c0d00d43973a942c0b0001878716c020101d4d9898648c050026798d8541c150001198d878020d0005bf75a8404010002818893802170002774f3b402010ab9a962a98f20b01d7188397c5a1e01fae13cbfc44110017298b0f40e070025ef8913412030e09a7649795e23001db024c4c0a0a06af715335ca21b0006b88a904060a001ccf3b40c0a050001808795c02060b9fd853b0cf216000fc98c8b40c030002e830c2c021200310027c440e0e004fe16b2ec160b00190067b0c0a0a000d488b8dc0a0a0003a78a90404050001af8d08402130001408b8dc020a00a8c98c83c54030e3710649cd4a0a000e110b46c06130001998d858021300028f3f3fc020500ca2f87144361b000d493f3fc06010008d8829c40602003d0f8b8d41c070001ff77a680207000c9f53b9806090001308b8dc0202000f1f8d8680e070000d88d86c02061bdc9012a85ce0e0001a08499c0202000d6052b94062200022f6bae8020100024863b2c02020092377aa3c2403152be140955dc1100659189914240909cf716f9ecfc0700021871aac02020000d18d86802010133ef7ba243c09001387811dc0a0100071149bcc040901e24f890c472030005382dc2c02220392195cb3c6c1b0011098d0840e070d68e9628f9860500248f8d84c1c070002676730c020f000fb9889180a2300618f829b81e0f000b498d85c0c03000e110746c06130008678499806030013a18d83c140f0007598893806030001a8839ac020201d43f4bbb842090039d18d04c2613000f4f891240a0d0003e78d85806030091908c85c42020007d08d84c0a0a0012d88d84c1206000e110546c06130002407ca1c02120003d08d8540602001de174a840c110001b7839a8020b005f50839a41e0a001db022c4c0a0a000ab88d8340e0e000c185fb4406120001008c89c020200175771aa80a050ba2795cab4fc150050278b0cc221100021771aa802050030577f1f4120f006ed77aa381e0504341981154a209013f4162b2836090009e17b2340603002ae05fb440e0e00310025c440e0e002e498d04422110009af42bdc042900027f493cc02030c6169679056c0d000ab973294060f001851712940a2d0ab9a961a98f20b0001318b0dc020500bad078a4c2a0e0001c18d83c04010012c18d8141c01011b71868e44c3900020876a6c020a008e494fba81e05002bd98892c1405002e2149bc80e070002e82ec2c02120032c97ba28120b0001918b8b80211001b714f3ac0a050086795f3441e0f000cc14f3ac06050005bf74a8404010000818d81802090042214fba812090001c87f9ec02060051008c8343612001081871540a051a72290297e141300071148bcc0409002dbf4cbb80e0700231f8990812090000d88d8040606001ccf3940c0a050000ef8c88802010000c98d80c040300310024c440e0e0004c88c884060604596f7f16ca21b01d4d9888648c0500029f413ec020d000d978d0540e070002a72544402070396f18388cc4070026798c8541c150001198c878020d00024862b2c020201d43f4abb842091bdc900ba85ce0e00da8f6eabc2c07000a017d204061d05ef117c8b4fc09001db020c4c0a0a00022f6aae802010006b889904060a0014697da080a050003b756b78021b00028f3d3fc020500a998898e43612000d493d3fc0601000fc98b8b40c030005f18b0cc060309cf716e9ecfc070002774d3b402010003a7899040405 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_40 : ∀ i : ℕ, i < 256 → A (8*(10240+i)+7) :=
  certified_block 10240 0x002617772940e07000900849d406060284502ac444e1a0007598b938060309726f52b5ccc09000b3774aa8061b0d68e9668f986050005978f0b40609000e191347c06090001008f89c02020062c915c78160b0002409081406120279290ec744c130002596135c02010001718b144020300280170ad80e070006b78d104060900419157b98120f000e111d46c06130001a8869ac02020057c0899641e060031002fc440e0e0001ff7aa6802070092377da3c2403006f915d3741a0d051e1083914c6060133ef7ea243c090001c19083c04010012c1908141c010beba95bae8fa05000277533b40201000961908280e07151eb748965d403000469908180a0b00075745bf404130041c756b8812330001c18719c020d001db02cc4c0a0a0134d08a81ca212008e117fa1c24090000889082c02020000819081802090055f1869a41c070007988a9440612000c9f57b9806090002ef13c78021100da8f72abc2c07002bd98b92c140500079f28c5404110116c179a683609008e4954ba81e050062c913c78160b116f5155285520d0000c99080c040300021874aac02020000ef8f88802010019006ab0c0a0a013c1767b18361b0004c88f884060609cf71729ecfc070001878b928020d00231f8c90812090279290ac744c1300217f811f40e23001388839dc0a0a1bdc901fa85ce0e00022f6eae8020100026866b2c020e00036f8d8e40409006ed77da381e0500351f7b25c12030e3710679cd4a0a01d4d98b8648c05000dbf2f4440603003827829ec1405001de177a840c110001878916c02010228f975a8454150017298d0f40e070002894ebc8020b00027056b9c0206001db02bc4c0a0a002dbf51bb80e070025ef8b1341203000fc98e8b40c030001c8829ec020609726f51b5ccc090012df851bc0a0d00aaff8b12432050032c97ea28120b0001af8f084021300024866b2c02020001808995c020600a8c98e83c540300021774aa80205000be16732406131bdc901ea85ce0e000f6f8e8ac0c09000d2f47be8060f00020879a6c020a1a72291b97e14130007114dbcc040902792905c744c13000f1f8f8680e07151eb747965d40300218f8f084160b0001308d8dc0202008e118d8146c090d68e9658f9860501d43f4fbb842090032198f0741e0f018aa158b843c0f0083df673241e030002e835c2c021200d43975a942c0b0000d18f868020102792901c744c1308dd39768dd340b0008988f85c0a0a000f818f06c0e150008d8849c4060200146980a080a05000d49433fc06010011098f0840e070001a08699c02020000f98f08402091bdc901da85ce0e0028016fad80e07000b498f85c0c030019e1633440a050002ef0ec780211000c9f56b980609000367114740217000900839d40606000c076334406010c61696a9056c0d0062c90ec78160b0003e78f85806030a6ac87396d220e000cf94d3cc06090091908e85c42020012498e8980e0b001387831dc0a010003d08f8540602000cc1533ac0605000a297b25406090086478d0b432190011598e8880e1300086786998060300027f4d3cc02030001918915c020b01b30f7d00d0e2d0001008e89c02020001a8859ac0202004fe16d2ec160b1bdc901ca85ce0e000b098e8980a050057c0889641e060050278d0cc22110031002cc440e0e002e214dbc80e070002a72d444020700190069b0c0a0a002dbf50bb80e070003218f8380609000dbf2d444060300027055b9c020609726f50b5ccc0900bd790b47422190000a18f838020700021873aac02020001c18f83c04010012c18f8141c0109cf71719ecfc070001318d0dc0205151eb746965d40300022f6dae802010004698f8180a0b0007114cbcc04090018b18b1140e150002ef0ac78021100079889944061204341983154a2090003208f80c0a0a0000888f82c02020000818f8180209002bd98a92c14050024098f03c1e0f000e190147c06090018386eadc0a0a00419155b98120f007e906cae41e1e01041f094742a1500024865b2c0202000277513b40201001388829dc0a0a0009e17d23406030000c98f80c04030000ef8e88802010001878a928020d000b918f01c12150004c88e8840606001081891540a050031002bc440e0e003827819ec14050002595f35c02010124175f354320f00175773aa80a05001b118f0341a0d0d68e9648f9860500021773aa8020501d4d98a8648c0500bad07aa4c2a0e0062c907c78160b0000ef8f044020d0001c8819ec0206000281899380217008e4952ba81e0500025967b18020d00029f453ec020d00020878a6c020a01161f8684c6c510006af67b1404170188df58b7c3c0f0006b88b904060a0396f18588cc407000fc98d8b40c0300e93f8715c3a1d0005f18d0cc06030001808895c020600c7a78913c36090062c904c78160b000d488c8dc0a0a0008f7831cc060f0005bf76a8404010000a98f0440201002617752940e070006ef8f03c0a050028016ead80e07000f6f8d8ac0c090062c901c78160b000cf98f024120900009f8f03c0203001ce78717c0e0700104f8914c0a05151eb745965d403000f1f8e8680e070001308c8dc0202008e118c8146c090014697fa080a05096191711fcf20b00027054b9c02060008d8839c40602000dbf2b4440603000d49413fc060100055f8f0240a05 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_41 : ∀ i : ℕ, i < 256 → A (8*(10496+i)+7) :=
  certified_block 10496 0x0009a082a14060e0062c91fc78160b0ab9a968a98f20b00bf710f48c220b0001a8889ac02020000889282c02020beba95eae8fa05002edf9109c1a0d0005bf7aa8404010006f88e90406160155680bc8c320a00026869b2c020e1abbe70cb399e0300028952bc8020b0009cf8122c06030000d8928040606051e1085914c60600b0df8e8f836090000c99280c040300bec91548422110155675939c36090155680ac8c320a0000ef918880201002b088998c12121abbe70bb399e030004c89188406060092377fa3c24030055f1889a41c070013e8908b40e0e000dbf3544406030002676d30c020f0001ff7ca6802070062c91ec78160b000c9f5ab98060900231f8e908120900024869b2c0202017e8906c88361b1bdc9027a85ce0e008e1181a1c240900036f8f8e4040901556808c8c320a0d65981dc0cf21600054f91074061b00029f4b3ec020d00280172ad80e071abbe709b399e03096191751fcf20b01d4d98d8648c05008e4957ba81e050002cf44c0802110017298f0f40e0700bf377ba682a150002596bb18020d000fc9908b40c031abbe708b399e030d68e9688f986050001878b16c02010006b88e904060a001b71573ac0a050025ef8d1341203000cc1573ac060510f4c75d24d560900a8c99083c54030006308f8d4061200aaff8d12432050001408f8dc020a151eb74b965d4030003a78e9040405002ba1918581e091abbe706b399e03000f1f918680e070000d89186c0206006ed77fa381e050002596335c0201003d0f8f8d41c0700021876aac02020396f18888cc4070001308f8dc020200351f7d25c1203000cf9513cc06091abbe704b399e0302937f0bc784e270000d1918680201000ab078a9406061abbe703b399e030008989185c0a0a01cb918991862311abbe702b399e030022508e8fc120600027f513cc02031abbe700b399e03001109910840e07006f915f3741a0d0000f99108402090037781fc1c0a6e000b499185c0c0300bad07da4c2a0e0019006cb0c0a0a002e2151bc80e0700022f70ae8020100028f473fc0205000777918180e15000d49473fc060100bf710548c220b0003e7918580603050091808690e0f0007d09184c0a0a0012d89184c12060023387fa340e0e0001a08899c02020003d091854060200bf710348c220b00175776aa80a050002ef1bc7802111bdc9025a85ce0e00021776aa80205001ccf4340c0a050188df5cb7c3c0f000277553b402010007598c938060300071150bcc04090001009089c020201d43f52bb84209000c9f59b980609000900859d40606000b09908980a050021b082a040e0e00bec90f48422110016779106c12090002a73344402070005bf79a840401000321918380609000e191947c0609000867889980603001387851dc0a01008e4956ba81e050000a1918380207107ba15d92da40f0001c19183c04010012c1918141c010001a8879ac0202151eb74a965d403000961918280e07000be1693240613000469918180a0b0003295d37c02170001318f0dc02050002e839c2c02120a30e70f02e4211051e1084914c6060003209180c0a0a0000889182c02020000819181802090092377ea3c2403000298839ec02160001ff7ba68020701d82f4dbc8422100230f8b0141e5500280171ad80e070d68e9678f986050083df693241e0300027058b9c0206000e782fc440622002bd98c92c14050000c99180c040301fae143bfc44110002ef19c7802110000ef908880201000b919101c12150315c034c2c5a120004c8908840606001789752ac0a19000d97910540e07002dbf53bb80e0704341985154a209000e9862b44062e00231f8d908120909726f53b5ccc0900011990878020d002e2150bc80e07000e191747c060900bc2921464221f0010818b1540a050116c17aa6836090002cf42c0802110019e1653440a0501d2d78c8887e1500da8f73abc2c0701d4d98c8648c05008e988a8344e4e000c0765344060100029f493ec020d0b9fd858b0cf21600021875aac0202013f4167b2836090002818b93802170155675739c3609000fc98f8b40c0301a9e1752944623003827839ec14050005f18f0cc0603010ca17d23c361b001db02ec4c0a0a0000a991044020101d43f51bb842090006ef9103c0a0500a8c98f83c54030003399100c0a0f0001408e8dc020a0003a78d904040500009f9103c020300022f6fae802010396f18788cc4070002c79102c0609000e111f46c0613151eb749965d4030000d89086c0206003d0f8e8d41c070032c97fa28120b000e611147c061b0001308e8dc0202008e4955ba81e05007c398d1042a0700055f910240a0500104f8b14c0a050008f7851cc060f0026b08a93c12220000d1908680201030411898c49c090002a7314440207000401910140a0502e677869587e15000cc1553ac0605000dbf3144406030003a89084406120023387ea340e0e0001719100c060302792910c744c130000479100c0201000029910040201000b499085c0c030035797b2641209000d49453fc06010008d8859c4060200024867b2c02020001a08799c02020002676b30c020f000ea78d10c0a0100146981a080a0500027f4f3cc0203001a088b9340e0e0001198f0bc02010012d89084c12060091908f85c42020012498f8980e0b0003d0908540602 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_42 : ∀ i : ℕ, i < 256 → A (8*(10752+i)+7) :=
  certified_block 10752 0x0001c18b19c020d001e901bc8c0a1200079f34c540411051e1087914c606004e209183c32320054b99305c2e1700036f918e404090009878520c060900175779aa80a050002c00fc9c02020009cf8322c060300021779aa80205151eb74f965d40300022f73ae8020101df4867b44460e00bec91f4842211000e192547c06090005bf7ca840401000fc9928b40c030038408c8641e5a002e2155bc80e071abbe719b399e030001af9308402130019006fb0c0a0a0002c00ec9c020200923781a3c2403000277593b4020100a8c99283c54030026177b2940e070019e1693440a05000630918d406120025ef8f13412030001878d16c0201000f1f938680e07000c0769344060100010f9308c020b0003a7909040405008e495aba81e050002c00dc9c02020002b7910dc021901d43f56bb84209003d0f918d41c07001388879dc0a0a00024083a1c0212000130918dc02020000d19386802011abbe718b399e030ab9a96aa98f20b0016c7910ec0e07000f878f12c0a0f0062c925c78160b0002c00cc9c020206deb100c78960f0e37106c9cd4a0a00248f9384c1c070002705cb9c0206003827869ec1405002250908fc1206000b499385c0c0300bf711948c220b0a6ac87896d220e0002a7394440207152be14c955dc110002c00bc9c020200028f4b3fc0205000dbf394440603000d494b3fc06010003e79385806030001e185204020b00280174ad80e071abbe717b399e03006ed781a381e05001e5f23c780a190003d09385406020002c00ac9c0202001249928980e0b01e24f8f0c472030030898b96c14230002486bb2c020201556816c8c320a0012804dbd4063a0290b77f23c620700351f7f25c1203001a088e9340e0e0002c009c9c0202000d2f4ebe8060f0001009289c0202002dbf57bb80e07000e192347c06090002f90349c02110001a08a99c0202151eb74e965d40300021878aac02020002c008c9c02020008d8889c406020002398123c0211001ccf4740c0a05003e3168b381221005027910cc22110000a19383802070d68e96a8f986050001c19383c04010012c1938141c010002e83ec2c0212000367254740217000961938280e07000c9f5cb980609000469938180a0b0002c006c9c020200153f910cc0e15000e112946c061300146984a080a05003f99908046c1b002059871dc0e070000889382c02021abbe715b399e030053b136c4414190002087da6c020a105ce75ca85441b0002c004c9c020201e1418d044a21b00310037c440e0e001387871dc0a010001a8899ac02020000d89380406060009a083a14060e0002c002c9c02020000c99380c040300022f72ae802010002596535c020100071153bcc040900bec91b48422110000ef9288802010279291fc744c130019006eb0c0a0a0004c89288406061abbe714b399e0300ccff752c42a15001b71593ac0a050013e8918b40e0e000cc1593ac06050005bf7ba84040101556813c8c320a00011992878020d00048992848061b000298859ec02160055f1899a41c070002705bb9c020600d43979a942c0b0001878e928020d000c1867b44061200036f908e404090002ef22c7802110ab9a969a98f20b00923780a3c240300079f31c5404111abbe713b399e03000a297f25406090010818d1540a05009489493fc1e0f017e8911c88361b01d4d98e8648c050001ff7da680207000d2f4dbe8060f000fc9918b40c030002e83dc2c02120002cf46c0802110000a99304402010005f1910cc0603151eb74d965d4030006b88f904060a000cf9533cc06090000d193024020d00a8c99183c540300009f9303c02031abbe712b399e0300310036c440e0e000dbf374440603002ba1928581e0901556811c8c320a0003a78f904040500027f533cc02030005383bc2c022200bec9194842211001e6f891a40e150002486ab2c0202003d0f908d41c0700055f930240a05011927693143237000130908dc0202003827859ec140500027f9302406030000d19286802011abbe711b399e03000401930140a050396f18988cc40701556810c8c320a00005f930140205000c9f5bb9806090003a89284406120001719300c06030001c8859ec02060000479300c02010000299300402010083df6b3241e03000b499285c0c030d68e9698f98605001ce78b17c0e070013a19283c140f0065918e91424091abbe710b399e0301d43f54bb8420900021877aac020200071152bcc0409000d49493fc060100359806c740e46008e4958ba81e050012d89284c1206000ab079a940606000119910bc02010003d0928540602001249918980e0b004fe1712ec160b09cf71759ecfc07001de17aa840c110062c920c78160b1abbe70fb399e0300422158ba812090001a08999c0202000ebf8e9080a190008d8879c40602000597910b406090001009189c02020004a09089c02220007598d93806030011498b1740a0f000b09918980a050019e1673440a050002705ab9c020605f67731c248c23000d2f4cbe8060f1abbe70eb399e0300022f71ae8020100146983a080a050006b78f104060905ef11828b4fc090001718d1440203017e890bc88361b0001c19283c04010012c1928141c0102937f11c784e2700183872adc0a0a0008678999806031bdc9028a85ce0e0155680cc8c320a1abbe70db399e03 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_43 : ∀ i : ℕ, i < 256 → A (8*(11008+i)+7) :=
  certified_block 11008 0x00c4319308c46230003a79290404050009cf8522c06031bdc9033a85ce0e0000d1958680201001e9023c8c0a120049e79505c2a11000130938dc0202008e11938146c0905f6773ac248c23001ee77aaac0c1b0003a895844061200028f4f3fc020500248f9584c1c07000d494f3fc0601001109950840e07006f91653741a0d000b499585c0c03004fe1752ec160b0017577baa80a0500923783a3c24031fcf1f0322e12130005bf7ea8404010086796b3441e0f0083df6f3241e03151eb752965d4030003e795858060301556821c8c320a0042215dba812090002705fb9c0206001b715d3ac0a0508dd397d8dd340b0003d09585406020beba963ae8fa050002c01ac9c02020091909485c420200022f75ae802010001ff80a680207004640928e41e160012df8b1bc0a0d0304118e8c49c091abbe721b399e03018aa161b843c0f0315c03fc2c5a1201e24f910c47203001b717da580a410009cf01ca404270001009489c02020003d016c9c021a0002cf074ac020b008647930b43219000b09948980a050001c8889ec020600032195838060900190071b0c0a0a06deb116c78960f0001e187204020b0002cf4bc0802110000a1958380207007e9074ae41e1e0001c19583c04010012c1958141c010016779500436090062c92bc78160b000961958280e0702792928c744c13006ed783a381e050001a08c99c02020084b19289c34270002cf034ac020b0116c17fa683609018831910cc62150003209580c0a0a0000889582c02021abbe720b399e030008d88a9c40602002dbf5abb80e0701286970b0c340d000c076b34406010024099503c1e0f000c9f5fb9806090002a73d444020700351f8125c12030000d8958040606001db03ac4c0a0a0002c018c9c02020000c99580c0403000cf9573cc06090057c08e9641e060006f891904061600280176ad80e070008678c99806030155681fc8c320a0000ef948880201000900899d40606050091848690e0f0004c894884060600027f573cc020300bad081a4c2a0e0099e99307c3e1f00146986a080a05000d2f51be8060f0002775b3b40201002e2157bc80e0700011994878020d0002187aaac0202001387891dc0a01151eb751965d40300022f7b2a4020d0002c017c9c0202008e495cba81e050003d013c9c021a0134d072af43612004ec98f02c365100231f9190812090002c70f4a4020900036f928e404090002486db2c02020013619502c160b01cd505cb9c42160002087fa6c020a0042215cba8120909cf71789ecfc07051e1088914c6060002705eb9c02060055f18b9a41c070002596fb18020d0000a995044020101d2d7908887e150006ef9503c0a050010818f1540a0500071156bcc04090002c016c9c0202000cf995024120900009f9503c020300e30907c28268500a8c99383c54031abbe71eb399e03001e5f28c780a19002ba1948581e09000f6f938ac0c090d68e96c8f986050017577aaa80a050002c70d4a4020902792926c744c130002177aaa8020504341989154a2090003a79190404050005bf7da8404010133ef83a243c090020df70b0c0c0f00027f950240603192f183b9c5e6360000d1948680201000130928dc0202008e11928146c090008989485c0a0a00005f95014020500c7a78f13c360900183875adc0a0a0001719500c06030003b762b78021b0000479500c0201000029950040201001e6f8b1a40e150001ff7fa680207000b499485c0c031abbe71db399e0300028f4d3fc02050013a19483c140f000d494d3fc0601000c40948440e0e00104f8f14c0a05000e079388c0c150396f18b88cc4070002c014c9c0202013f416cb283609003827879ec14050012d89484c120601d7188a97c5a1e01fae14abfc44110002596735c02010304118d8c49c09000119930bc0201001249938980e0b004a7f928942421000ab8948340e0e000ea79110c0a01151eb750965d4030062c928c78160b002e2156bc80e07002c3762b780e150005383fc2c022210f4c76124d5609014b59910bc5a0f0001009389c02020009e1832340603006ed782a381e05000ebf909080a19000b09938980a050e37106d9cd4a0a0002a73b4440207008e495bba81e050002c7074a402090003672947402170007598f93806030031003ac440e0e0001a08b99c0202001ccf4940c0a050001c19483c04010012c1948141c010011498d1740a0f0006b79110406090008d8899c406020002c012c9c02020002c7054a40209000cc15b3ac060500071155bcc04090001718f144020302792924c744c13002d90899bc12120003209480c0a0a0000889482c02020000819481802091abbe71bb399e030064199306432190002486cb2c020200021879aac02020a30e72102e4211000ab07ba9406060beba961ae8fa050008678b99806030002c011c9c020200233882a340e0e00146985a080a050000c99480c040300bd792747422190155681ac8c320a05ef11848b4fc0900e0371d47426390088178e9382a150000ef93888020109cf71779ecfc070a01097520cfa190083df6d3241e030228f97aa8454150c6169709056c0d0002087ea6c020a1bdc902ea85ce0e0002c010c9c0202004fe1732ec160b1abbe71ab399e0300011993878020d0035797f2641209005f508a9a41e0a002dbf58bb80e07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_44 : ∀ i : ℕ, i < 256 → A (8*(11264+i)+7) :=
  certified_block 11264 0x000367334740217002e215bbc80e07000b407ea94061e0002c71f4a402090001009689c020200ca2f91144361b0133ef86a243c090396f18e88cc40701e24f930c47203030411908c49c090e3710719cd4a0a0002c023c9c020209cf717b9ecfc070000a19783802070ab9a96fa98f20b0001c19783c04010012c1978141c010002596b35c0201000510968940606000961978280e070134d075af43612000469978180a0b0038278a9ec14050005bf80a84040101556828c8c320a000f4f931240a0d0007599293806030003209780c0a0a0000889782c0202151eb755965d403001e9029c8c0a120af7e939b9cdc7301a091910cc66330001c88a9ec02060001ff82a680207001db03fc4c0a0a06deb120c78960f000d804cc1406121abbe728b399e03000be17132406130001a08e99c02020000c99780c040300510096834361200bf712948c220b0155676139c3609000c9f62b9806090002c022c9c02020006af72b140417000b919701c12150002897132402110000ef96888020101fae14fbfc44110008d88c9c406020004c896884060602937f29c784e2700022f77ae802010083df713241e03006ed785a381e0500183878adc0a0a002d908c9bc121200b0df938f8360900011996878020d0000ef97044020d0002c71d4a402090008678e99806030002cf174ac020b000d6061b9406220d68e96f8f98605006f91673741a0d0116c181a683609002bd99292c1405001e9028c8c0a12007c1f79ac81e190009008b9d406060013619702c160b004e209483c3232000f10918dc023e0001a88d9ac020200351f8325c1203000b8078ad4061a0002c021c9c020200190073b0c0a0a0a6ac87c96d220e0000a9970440201008e495fba81e050006ef9703c0a050013878b1dc0a010003399700c0a0f0beba965ae8fa05000dbf41444060300009f9703c0203002b088e98c12120005f1950cc06030002c79702c06090961917b1fcf20b00a8c99583c5403002ba1968581e09152be152955dc11001081911540a050000d89686c0206000cc15f3ac06050007d99701c0e07013f416fb28360900055f970240a05051e108a914c6060004195eba8021d01286972b0c340d00027f97024060300028f513fc02050002cf154ac020b0000d1968680201001de17fa840c11003d0f948d41c070002c020c9c02020002187caac0202000130948dc02020001719700c06031abbe726b399e030000479700c020100002997004020100117f8f1740a1b04690f8b8e8be1f00da8f7aabc2c07000b499685c0c031a72293497e14130ab9a96ea98f20b007c39931042a0701c2e18d15c5a2d0002686fb2c020e0001809095c020601fae14ebfc4411002250938fc12060003e79685806030002e077adc02160007d09684c0a0a0012d89684c1206000ed89389c0a320062c92fc78160b0003d096854060200e93f8f15c3a1d00104f9114c0a0501556825c8c320a0091909585c4202000119950bc020100923784a3c24030002c01fc9c0202008e1186a1c2409002c3765b780e1500bd792f4742219002dbf5cbb80e070002409681406120005bf7fa8404010002486fb2c0202000a298325406090001009589c02021abbe725b399e0300024086a1c021200025971b18020d000b09958980a05000321968380609003827899ec140508dd397e8dd340b000e113346c0613001a08919340e0e001ccf4d40c0a0504e47179244964b0001c19683c04010012c1968141c010005109589406061fcf1f0f22e1213000961968280e070001c8899ec0206000759919380603017c91918f85a0f00022f76ae802010153bf8b1a446230002c01ec9c020200027f593cc02030d68e96e8f986050000889682c020200008196818020900079f3ac5404110001a08d99c02020011498f1740a0f0062c92ec78160b0002cf114ac020b000171911440203002edf9509c1a0d0009e18523406030beba964ae8fa05006ed784a381e050188a9909085a1b0008d88b9c40602000191948b80211000121950a4020b0279292bc744c1300190072b0c0a0a1fcf1f0d22e1213151eb753965d40300bf712548c220b0000ef9588802010057c08f9641e0600db41930944a250004c895884060600a0d70d4ac1e0f01072f910fc46230002c01dc9c020200b0df928f8360901fae14dbfc4411008817909382a150013e8948b40e0e00011995878020d0009008a9d40606000149930fc020701556823c8c320a0094894f3fc1e0f002bd99192c1405000dbf3f44406030001a88c9ac02020002c7174a4020901286971b0c340d00146987a080a050002e844c2c021202396f0f49c462300231f92908120900036f938e4040900233884a340e0e00280177ad80e071abbe723b399e030002596935c02010001b78c9a8020b005f508c9a41e0a0001c18d19c020d002b088d98c121200324f95014361b0002c01cc9c0202000ab07da9406060002cf4cc0802110002187baac02020002686eb2c020e000c9f60b98060901d4d9918648c05051e1089914c606009ad98d1942a0700a8c99483c540309726f5bb5ccc09002ba1958581e090006b892904060a000f1f958680e070000d89586c02060008b032c5c022e0009878720c0609000298889ec02160035798126412090046a1950542a150025ef911341203 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_45 : ∀ i : ℕ, i < 256 → A (8*(11520+i)+7) :=
  certified_block 11520 0x00a0d7214ac1e0f000c9f65b980609000c1177af8061f0000ef988880201000d97990540e07000d61968d80a190004c89888406060030608c97c124e001b11990341a0d0001a09099c02020001c88c9ec02061bdc903ca85ce0e00324f8921c121b0007115dbcc04090033df09cc80e07004b9f08cc812090013e8978b40e0e1172993329d4ea7000d2f58be8060f09cf717d9ecfc070005bf82a8404010002f92949c02110057c0929641e060033df08cc80e07151eb758965d4030008d88e9c406020013619902c160b0001ff84a68020701a26176af842190017577faa80a05004b9f06cc81209002bd99492c14050002177faa80205000867909980603000d49553fc06010000a99904402010002c029c9c02020006ef9903c0a050033df06cc80e070003399900c0a0f002617812940e07000fc9978b40c0300009f9903c020302937f2fc784e27006ed787a381e050002c79902c0609017e892dc88361b1a72293a97e14130001a88f9ac0202008e4962ba81e05000277613b4020100027064b9c02060000d89886c02060007d99901c0e07000f6f978ac0c0900055f990240a0501d4d9948648c050002596d35c02010033df01cc80e0700027f99024060300422162ba81209005f508f9a41e0a0013878d1dc0a010000d1988680201000e193547c060900005f9901402050014698aa080a05000be17332406130001719900c060300024872b2c02020000479900c0201000029990040201000130968dc02020002a74544402070021b08aa040e0e05ef11898b4fc09000b499885c0c030002c028c9c02020392196cb3c6c1b1abbe72db399e0300233887a340e0e051e108c914c606000777988180e1500310044c440e0e0083df733241e030003e7988580603007c39951042a070007d09884c0a0a0012d89884c120601d28172b184619002250958fc12060003d0988540602001e5f34c780a190002b17133402130001809295c020600029f573ec020d001db042c4c0a0a0091909785c42020d68e9718f98605000119970bc02010047af41c4812210002f92749c0211000c9f64b98060900024098814061200104f9314c0a0510f4c76724d56090007115cbcc040900e93f9115c3a1d01041f354742a150001009789c02020155682cc8c320a000ea79510c0a01151eb757965d403000b09978980a0500020883a6c020a00738782a681e23006f91693741a0d0002c027c9c0202014b59950bc5a0f0001c19883c04010012c1988141c01000c1176af8061f02792932c744c130005109789406061abbe72cb399e03000469988180a0b001a08939340e0e0002c7234a402090005518c9d40417001dc94144c0a191bdc903aa85ce0e00da8f7cabc2c070000889882c020200923786a3c2403001ce860b9c0a320007599393806030006b79510406090002ef34c780211000d804ec1406120038278b9ec14050040488b9e4161600024088a1c02120000d89880406060062c934c78160b09cf717c9ecfc070000c99880c040301fae151bfc4411008e4961ba81e050002e079adc02160019e16f3440a050005bf81a84040100027063b9c02060e3710729cd4a0a0001a08f99c0202000c076f34406010000ef9788802010002c026c9c0202001e902cc8c0a120004c89788406060002177eaa802050006f8949040616006dcf8320c1e53001b71613ac0a050006b99700c0629000cc1613ac0605002e215cbc80e0700011997878020d0008d88d9c406021abbe72bb399e0300d4397fa942c0b00041960ba8021d02396f1d49c462302792931c744c13000149950fc0207002d908d9bc121200419163b98120f0009e18723406030008678f998060301d43f5dbb84209002bd99392c1405002ae06eb440e0e0009cf1bca404270b9fd863b0cf21600024871b2c020200036f958e4040900231f949081209152be154955dc11000e613147c061b1bdc9039a85ce0e0009008c9d406060032c987a28120b00022f78ae80201000fc9968b40c0300183879adc0a0a0002c025c9c02020002c7214a4020900618f8d9b81e0f0155682ac8c320a001729950f40e07151eb756965d40300028f533fc020500a8c99683c5403000d49533fc0601000f1f978680e0700146989a080a05000f6f968ac0c09000e113746c0613000d48958dc0a0a0006b894904060a0002a7434440207000140958dc020a1abbe72ab399e0305ef11888b4fc09000dbf4344406030055f18e9a41c070000d1978680201000d804dc14061200bad084a4c2a0e0003a79490404050025ef93134120300432f9704c2a15051e108b914c606000130958dc0202008e11958146c0900aaff9312432050063518c9c81e0f000cd15f3b4060b001109970840e070001879116c02010000f9970840209003c7873b0c121e0002c024c9c020200a0d7194ac1e0f000c40978440e0e000777978180e150009878920c060900181f84a280a370003e7978580603000e079688c0c15000ab07fa9406060001809195c02060009cf9682c0c270002775f3b402010003d0978540602008e4960ba81e050002187daac02020009cf8722c060301286973b0c340d0091909685c420200357983264120900027062b9c020600bec92d484221100659193914240900027f5b3cc02030002895bbc8020b00da8f7babc2c07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_46 : ∀ i : ℕ, i < 256 → A (8*(11776+i)+7) :=
  certified_block 11776 0x0005f1990cc060300a8c99983c54030003b76bb78021b00055f9b0240a050028017dad80e07008e4965ba81e05006e0f9902c462300027f9b0240603000d2f988d80a0f0d68e9748f98605151eb75b965d403000630988d406120000d19a86802010005bf84a8404010006b897904060a0001a8919ac02020001719b00c06031bdc9040a85ce0e0000479b00c02010000299b0040201001d97494440a0f00248f9a84c1c07001081951540a0500618f909b81e0f0003a7979040405000130988dc0202008e11988146c09006ed789a381e0500175781aa80a0505558151bf4842101556833c8c320a00021781aa80205002c376bb780e1501286977b0c340d0013878f1dc0a010032c98aa28120b000ea00acd406060012d89a84c12060055f1919a41c070033df17cc80e070003d09a854060206deb12dc78960f007c39971042a070014698ca080a051abbe733b399e03002250978fc1206000ea009cd406060015188aa1c0a1e0091909985c4202000dbf49444060300c7a79513c3609000119990bc0201000c9f67b9806090859d177a68d23f051e108e914c6060001809495c0206004a7f9889424210290b78723c620700351f8725c1203039b5886a147e2a0001009989c02020003219a83806090033df16cc80e07000ea007cd40606000b09998980a050009a08ba14060e0000a19a8380207000ea79710c0a010001c19a83c04010012c19a8141c01000ea006cd406060002c72b4a402090002c02ec9c0202001e5f39c780a190005109989406060008518b9fc0429000ea005cd406060002e84dc2c0212001db046c4c0a0a0003d02cc9c021a0beba96aae8fa0500022f7bae802010000819a8180209030411938c49c090033df15cc80e07000ea003cd4060606deb12cc78960f001ce79317c0e07000ea002cd4060600025976b18020d000ea001cd406060000d89a80406060006b79710406090002596f35c020100024874b2c02021abbe732b399e03152be158955dc11004b9f14cc81209005100998343612000eb90d4cc0617000e193947c0609151eb75a965d403000121990a4020b018aa168b843c0f00027066b9c02060033df14cc80e070000ef998880201001518998141e1e0083df753241e030004c8998840606000277633b402010008609491c022e008e118aa1c240902792937c744c130038278d9ec1405001149931740a0f00028f573fc020500422164ba81209000d49573fc0601000aef83284061b0001a09199c02020002b17333402130002408aa1c021200190077b0c0a0a0062c939c78160b0d68e9738f9860500079f43c540411000cf95f3cc060900419166b98120f000149970fc020706deb12bc78960f0057c0939641e0602feff7d2b4660d000a298725406090004b09980c0a1e00641f970e4261300da8f7eabc2c0700027f5f3cc02030008d88f9c40602002e215fbc80e070053b146c4414190004af0bcc8021f00231f969081209000eb9094cc06170008679199806030005bf83a8404010001af99084021300b8788e9b42e26001db045c4c0a0a09cf717e9ecfc070001ff85a68020700018795928020d002ba1998581e0910f4c76924d560900a8c99883c54030000d89986c02060210208689c828200175780aa80a05000f6f988ac0c0900010f9908c020b0001a8909ac020200218f99084160b0009008e9d406060002c02cc9c0202006ed788a381e05000140978dc020a0000d199868020100618f8f9b81e0f00d43981a942c0b0008989985c0a0a0002677730c020f004b9f10cc812090001b7909a8020b005f50909a41e0a003d0f978d41c070003a7969040405000687374740227000130978dc0202008e11978146c09000b499985c0c0301556830c8c320a0019e1713440a050013a19983c140f0014698ba080a0500aaff951243205000d2f59be8060f000c07713440601004b9f0fcc812090003e79985806030002a747444020709726f61b5ccc09151eb759965d4030001879316c0201000dbf4744406030003d09985406020033df0fcc80e07001ccf5340c0a05000f879512c0a0f0063518e9c81e0f000ab8998340e0e00233888a340e0e0091909885c4202004b9f0ecc812090001809395c020600022f7aae802010602f76536c960f008e4963ba81e050002c02bc9c0202001159988880e13017e892fc88361b00024873b2c0202006591959142409000e193747c06090001009889c02020008518a9fc04290003219983806090016779906c1209000b09988980a05014e2066b743636002e499904422110000a19983802070004a09789c02220001c19983c04010012c1998141c0101e24f950c472030020df76b0c0c0f000961998280e070005109889406060155682fc8c320a004b9f0ccc812090009cf8922c06030002895ebc8020b0396f19088cc407003b19792e41227002e215ebc80e070000889982c02020000819981802090033df0ccc80e07000ab081a940606000e613547c061b0d68e9728f986050035798526412091abbe72fb399e03000759949380603017c91948f85a0f0000d8998040606000307990040a190133ef88a243c090002187faac02020033df0bcc80e070002c02ac9c0202005100988343612004b9f0acc812090028017bad80e0700923787a3c24030038278c9ec1405 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_47 : ∀ i : ℕ, i < 256 → A (8*(12032+i)+7) :=
  certified_block 12032 0x000c1874b4406120001ff88a6802070005bf86a8404010068f77930c1a270155676939c360900027f633cc0203006ed78ba381e050001009b89c020200da8f81abc2c07002f819b83c241f0033df21cc80e07000b099b8980a050beba96dae8fa050001c19c83c04010012c19c8141c010031004cc440e0e00028f5b3fc02050009619c8280e07000d495b3fc0601000ea79910c0a0100104f9714c0a050005109b8940606000ea019cd4060600175783aa80a050021b08ea040e0e0003209c80c0a0a0000889c82c02020000819c8180209002617852940e0705ef118d8b4fc091abbe738b399e030002c034c9c020200079f48c54041100bf3787a682a15000ebf989080a19004b9f20cc812090000d89c80406061fcf1f2d22e12130018ff9b084121b0000c99c80c04030009a08da14060e0290b78923c620700351f8925c12030033df20cc80e07002dbf65bb80e0700071162bcc0409128dd96922d7211000ea018cd4060600027069b9c02060007599793806030396f19388cc4070002c7314a402090001919a8b802110000ef9b888020100bad089a4c2a0e0007575bbf40413008e4967ba81e0506deb132c78960f01a2617aaf842191a72294297e141300a74f7baec2427000d61998d80a19001388909dc0a0a01fae158bfc44110001199b878020d013f4176b28360900017197144020300422167ba81209000b3782aa8061b0013e89a8b40e0e0006f8989040616000ea017cd4060601556837c8c320a0002f93349c0211001b71673ac0a050033df1fcc80e07000cc1673ac06050054b99b05c2e1700b0df988f836090e3710779cd4a0a0062c93ec78160b151eb75d965d403152be15b955dc110001a09399c02020003673f47402170038278f9ec14051abbe737b399e0300641f990e4261300022f7dae80201008e118ca1c24090057c0959641e0600026876b2c020e00020887a6c020a002bd99792c1405000fc99a8b40c0300231f9890812090001c88f9ec020600738786a681e23004b9f1ecc812090092378aa3c24030003d031c9c021a000ab084a9406060000d89b86c020600a8c99a83c5403002e2162bc80e070008d8919c40602001729990f40e07000867939980603017e8936c88361b00218f9b084160b0046a19b0542a1501d43f63bb84209001ccf5740c0a050000d19b86802010032199b0741e0f00024876b2c0202000ea015cd4060600021882aac020201d4d9978648c05001e9037c8c0a12000e193d47c06090beba96cae8fa0500248f9b84c1c07000f819b06c0e1500c4319908c46230002597135c0201000b499b85c0c030011099b0840e07000130998dc02020000f99b08402090054699a8782a15000900909d4060600a0d72b4ac1e0f000eb10ecd806110002c032c9c02020003e79b85806030005bf85a840401000ea014cd406060012d89b84c120600bf713748c220b0009e18b23406030003d09b85406020062c93dc78160b00071161bcc0409008ef8988cc321e006ed78aa381e05000ab89b8340e0e009ad9931942a070d68e9758f98605002250988fc12060091909a85c42020012499a8980e0b0001879516c020100027068b9c020600175782aa80a050016c18d9d80a3706deb130c78960f000dbf4b44406030014698da080a05008e4966ba81e05000eb10ccd80611000d8054c1406120001009a89c020200d43983a942c0b0016779b06c12090033df1ccc80e07000277653b40201051e108f914c606000d2f5cbe8060f0001c19b83c04010012c19b8141c01005a87929781e2d000eb10bcd806110009619b8280e07151eb75c965d4030004699b8180a0b0005109a89406060116c186a6836090026b09593c122200d0717d2dc2a1501e24f970c472030003209b80c0a0a0000889b82c02020000819b81802090002c031c9c0202004b9f1bcc812090002677930c020f00041965ba8021d0134d07aaf43612001131988bc0c270002cf56c0802110009878d20c06090000d89b80406060033df1bcc80e07000ea011cd406060000c99b80c040300028f593fc02050396f19288cc407000d49593fc060100028961bc8020b00075996938060300027f613cc0203000131990dc02050062c93cc78160b000c9f68b9806090009111ccb8022f0013888f9dc0a0a018831970cc62150000ef9a88802010019e1733440a050009cf8b22c06030004c89a8840606004b9f1acc8120900022f7cae80201000c077334406010a6ac88196d220e00a0d7294ac1e0f0c6169799056c0d0000ef9b044020d0001199a878020d0033df1acc80e07000f5959bdc043b0006f89790406160013e8998b40e0e0188a9959085a1b000b498b21406270001919515c020b000ea00fcd406060038278e9ec14050beba96bae8fa050001a09299c0202000c1872b440612000eb103cd8061100024875b2c020201556834c8c320a000eb102cd8061100075759bf4041300923789a3c2403004b9f19cc812090000a99b044020100071160bcc04090006ef9b03c0a05000ea00ecd4060600036f988e40409002bd99692c1405002dbf63bb80e0700009f9b03c020300021881aac0202000fc9998b40c030002c79b02c06090008d8909c4060200029f5b3ec020d0001e18d204020b0053b148c4414190008679299806030002e84ec2c0212 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_48 : ∀ i : ℕ, i < 256 → A (8*(12288+i)+7) :=
  certified_block 12288 0x00075999938060300071165bcc0409000c07773440601001ce79717c0e070008290dcec04130002ef43c78021100280181ad80e070033df28cc80e07000ea022cd406060396f19588cc407000277693b4020100024879b2c02020002c039c9c0202018d6811ce4361200175785aa80a05000df79b0ec0a19002617872940e0700021785aa80205000171991440203011a21929cc3c0f00d43986a942c0b0290b78b23c620700351f8b25c12030038779b8b41c23001e903dc8c0a120116c189a6836090009078ba3c042b00b0df9a8f8360903a92089a247e2a0001499b0fc0207018d6810ce43612001149971740a0f002ae076b440e0e00bad08ba4c2a0e000c9f6cb9806090094895d3fc1e0f01041f434742a1500036f9b8e404090155683cc8c320a000fc99c8b40c03003057911f4120f1a72294697e14130001a09599c0202000e614147c061b002bd99992c14050000d89d86c0206000d2f60be8060f0beba96fae8fa0500a8c99c83c540301fae15bbfc441100082909cec0413000cf9653cc06091abbe73cb399e030002cf334ac020b0017299b0f40e070153bf931a446230000d19d868020100028965bc8020b000d2f9b8d80a0f0008989d85c0a0a002e2165bc80e0700027f653cc0203008e118ea1c24090001c8919ec02060133ef8da243c0900248f9d84c1c070008679599806030006b89a904060a0008d8939c406020002c038c9c020206a3988486d42360011099d0840e07003d0f9b8d41c070000f99d0840209000c409d8440e0e0001309b8dc02020092378ca3c24030003a79a90404050003e79d8580603017e893bc88361b0007d09d84c0a0a0012d89d84c1206013f4178b283609001de187a840c110003d09d8540602001e903cc8c0a120001a8949ac02020025ef99134120300028f5d3fc0205000ab89d8340e0e000d495d3fc060100022f7fae8020100aaff9912432050602f76b36c960f0e3710799cd4a0a0091909c85c4202000900929d40606000a298b25406090022509a8fc120609726f67b5ccc09018d680bce436120002a74f444020700071164bcc0409008e4969ba81e050c61697c9056c0d000dbf4f44406030002e853c2c02120001009c89c02020001879716c02010055f1949a41c0700021884aac0202000b099c8980a050001c19d83c04010012c19d8141c0100422169ba812090041916bb98120f0009e18d23406030001809795c02060016779d00436090002597ab18020d0001ff89a6802070005109c8940606001b71693ac0a050005bf87a840401000cc1693ac06050000889d82c02020000819d81802090032c98da28120b000cf79b09c0a290014698fa080a05018d6808ce4361213460f4990de47900024878b2c0202000a018f204061d051e1091914c6060000d89d804060602feff812b4660d0021b08fa040e0e0000c99d80c0403000c1875b44061201fae15abfc441108dd39868dd340b000c9f6bb98060905ef118e8b4fc090083df793241e03001e903bc8c0a12012821990ac562b00175784aa80a05151eb75f965d4030019007bb0c0a0a0001319b0dc0205018d6805ce43612000d979d0540e070000ef9c888020100d43985a942c0b001b7186a580a410004c89c88406060155683ac8c320a0beba96eae8fa05000d8057c140612018d6803ce43612002e2164bc80e070116c188a6836090009878f20c06090001199c878020d011a21919cc3c0f01d43f65bb842090d68e9778f98605000ea01dcd40606000eb119cd806110013e89b8b40e0e1abbe73ab399e0300bad08aa4c2a0e001388919dc0a0a0013619d02c160b0012df931bc0a0d12b5f16329d5e230005a99b8a806150284504ac444e1a0315c04fc2c5a120002c036c9c020200b0df998f836090001919715c020b0000a99d04402010181d76fb5c3c2d0006ef9d03c0a050009cf8d22c06030003399d00c0a0f0000d19d024020d000cf99d024120900009f9d03c02030001a09499c0202001ccf5940c0a050002c79d02c06090031004dc440e0e000fc99b8b40c030057c0969641e06002bd99892c14050002706ab9c0206002ba19c8581e09116f5169285520d0007d99d01c0e070000d89c86c020600055f9d0240a050005f19b0cc06030133ef8ca243c0900079897944061200027f9d0240603008e4968ba81e050062c940c78160b0004019d0140a050053b14cc44141900020888a6c020a0000d19c86802010018387fadc0a0a0008d8929c406020001719d00c0603002c376eb780e150000479d00c02010000299d00402010003a89c84406120006b899904060a01d4d9988648c0502532996868a21b000ab085a940606000ea01bcd40606000b499c85c0c03003d0f9a8d41c070c61697b9056c0d1abbe739b399e030001309a8dc02020003a79990404050033df22cc80e070019e1753440a050001a8939ac02020003e79c8580603006f916f3741a0d10f4c76d24d5609000c077534406010621888994cd246204e790b9a64c150003d09c854060200021883aac0202151eb75e965d40300618f929b81e0f0006af79b1404170001b7939a8020b005f50939a41e0a1a72294397e1413002059911dc0e07007c39991042a070091909b85c420200024877b2c02020002409c81406120004af1ecc8021f0001199b0bc0201 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_49 : ∀ i : ℕ, i < 256 → A (8*(12544+i)+7) :=
  certified_block 12544 0x002617892940e0700175787aa80a050033df2ecc80e07000d489d8dc0a0a00021787aa8020500d43988a942c0b0001409d8dc020a002e2168bc80e07000b499f85c0c03000eb126cd80611001db051c4c0a0a0011099f0840e070006b89c904060a00680014cf41602151eb763965d403003827939ec140501d4d99b8648c050003e79f8580603000c07793440601008e119d8146c090002706eb9c02060008679799806030002487bb2c02020003d09f85406020039d19f04c26130002f93d49c02110001c8939ec02060008d8959c406020016c79d0ec0e07018ff00ccf436120002c03dc9c0202008e1190a1c24090001679f06c021100680013cf41602002d90959bc12120025ef9b13412030091909e85c4202000dbf534440603008e496cba81e05000ea028cd4060600aaff9b124320500024090a1c021201d2817bb1846190001a8969ac02020003219f83806090d1cef47384fa7d00081712cf4040d000eb125cd806110001009e89c02020092378ea3c240300310052c440e0e0001c19f83c04010012c19f8141c01000f879b12c0a0f0002776b3b402010009619f8280e07005f50969a41e0a000900949d406061abbe740b399e030046409c8e41e160001879916c02010637d77aae8a21b0005109e8940606009ad9971942a070000889f82c02020000819f81802090055f1969a41c070a6ac88696d220e0001809995c020615b9d128be9524100680011cf41602000c9f6eb9806090002cf5dc080211000a298d25406090000d89f8040606000ab088a94060603057909cec54150000c99f80c04030beba971ae8fa05000ea027cd4060601e24f9b0c4720300081710cf4040d0008c19718c061b00183882adc0a0a001ccf5d40c0a05004b9f2ccc812090051009e834361200680010cf416020009e18f234060300153f9d0cc0e1500022f81ae802010002c03cc9c0202000d979f0540e070033df2ccc80e070000ef9e8880201006ed78ea381e0500146991a080a050004c89e88406060032c98fa28120b00021886aac0202001fef07cf80a0f030411988c49c090007599a93806030068000fcf416020021b091a040e0e0e37107b9cd4a0a0005bf89a840401000d2f62be8060f0155683fc8c320a0c61697e9056c0d0036e1892841215002e2167bc80e07000e194547c060900027f673cc02030013619f02c160b0396f19688cc4070ba27975ab4fc15000298929ec02160068000ecf416020407ff7b2dc7a3d000eb123cd806110002687ab2c020e1abbe73fb399e030000a99f04402010002ef45c7802110006ef9f03c0a0508dd39888dd340b00da8f84abc2c0700b0df9b8f83609000cf99f024120900009f9f03c02030009879120c06090068000dcf416020002c79f02c06090001919915c020b0012df951bc0a0d00175786aa80a050033df2bcc80e07000fc99d8b40c0300021786aa8020509cf71849ecfc070007d99f01c0e07000f1f9e8680e0700055f9f0240a05000551939d404170002487ab2c0202002bd99a92c140500027f9f02406030001a09699c02020057c0989641e060004019f0140a050002c03bc9c02020134d09981ca21200005f9f01402050000d19e868020100071166bcc04090001719f00c06030068000bcf416020000479f00c02010000299f0040201000d489c8dc0a0a0003a89e8440612003827929ec140500248f9e84c1c071bdc9049a85ce0e0002cf5cc080211001b716b3ac0a05000b499e85c0c030068000acf41602002ae077b440e0e0013a19e83c140f01d4d99a8648c050008679699806030001c8929ec02060054699d8782a150001309c8dc02020008d8949c406020002597535c020100680009cf416020012d89e84c12060033df2acc80e07000c9f6db9806090003d09e8540602002d90949bc1212000e079d88c0c151abbe73eb399e03001081991540a0500680008cf416020294f07daec5a1e00081707cf4040d00b878939b42e260092378da3c24030001e191204020b0001a8959ac02020091909d85c420200680007cf4160200081706cf4040d0002a7514440207007c399b1042a070001199d0bc0201000367454740217000dbf51444060300680006cf416020003219e8380609002059931b40e31000900939d406060001009d89c020200081704cf4040d00680005cf41602003e3177b3812210001c19e83c04010012c19e8141c01018d6814ce4361200680004cf416020009619e8280e0700082910cec04130055f1959a41c0700680003cf41602001e903ec8c0a1200022f80ae8020100680002cf416020001809895c0206001387931dc0a01000ea79b10c0a010000819e8180209000a879d8280e23018aa16eb843c0f0188df6fb7c3c0f00104f9914c0a05000ea023cd40606014b599b0bc5a0f0008290fcec0413018d6813ce4361200021885aac0202000b8081ad4061a0c61697d9056c0d0000c99e80c0403006ed78da381e050001ff8aa6802070002706cb9c0206002021014ec0a2300146990a080a0502937f3ec784e270005bf88a840401051e1092914c6060084b19b89c342700079f4cc5404111abbe73db399e030006b79b10406090021b090a040e0e001db04ec4c0a0a0002c7374a402090000ef9d88802010019e1773440a05000eb11fcd806110004c89d8840606 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_50 : ∀ i : ℕ, i < 256 → A (8*(12800+i)+7) :=
  certified_block 12800 0x000081a181802090004196eba8021d0133ef91a243c09000e614947c061b0001c19919c020d004b9f33cc812090002597fb18020d0065919d91424090001879b16c02010000d8a180406060006af7fb140417002409a103c1e0f0000c9a180c04030033df33cc80e070068001ecf416020001809b95c02060ab9a97ca98f20b000ee811d04060600923790a3c24030055f1989a41c0706deb140c78960f03bfa093894c64e23b3a012a1e422200bec947484221101e24f9d0c472030019e17b3440a05000d49633fc0601000ebf9d9080a19000d97a10540e070002487db2c0202000c077b34406010000efa088802010002c041c9c0202001fef1acf80a0f0001319f0dc02050002c73f4a4020902937f45c784e2701df4879b44460e0000efa1044020d00bf714548c220b1bdc904ea85ce0e000f4f9d1240a0d000119a0878020d0002cf60c0802110068001dcf41602000a298f254060900082921cec04130007599c93806031abbe744b399e030002896abc8020b000ee80fd04060601d43f6bbb84209002e216abc80e0700027070b9c020600310055c440e0e0004af30cc8021f0009e191234060323b3a010a1e4222000167a100406110000a9a10440201000eb12bcd806110006efa103c0a05002ae07ab440e0e000d2f65be8060f006ed790a381e05000ee80ed04060600009fa103c02030008171ccf4040d0396f19888cc407151eb765965d4030002279320c021100b0df9d8f8360900456f9d0dc1e2d0068001ccf416020001ff8da680207008e496eba81e0500183884adc0a0a000fc99f8b40c0300036f9e8e4040900055fa10240a050000d8a086c020609726f6cb5ccc090001919b15c020b00027fa1024060300021888aac020200022f83ae8020100a8c99f83c5403011a21959cc3c0f0005f19f0cc060300005fa10140205000f6f9f8ac0c090000d1a08680201000171a100c0603010ca18f23c361b000047a100c0201000029a10040201001d97554440a0f0002c040c9c02020057c09a9641e0600071169bcc040900248fa084c1c070001a09899c020201556843c8c320a000eb12acd80611000b49a085c0c030beba973ae8fa05004b9f31cc8120908dd398a8dd340b001fef17cf80a0f000c40a08440e0e0c6169809056c0d0006b89d904060a0e37107d9cd4a0a0003e7a085806030033df31cc80e07000ee80ad0406060001309e8dc0202008e119e8146c091bdc904da85ce0e0003d0a085406020116c18ca6836090003a79d90404050008171acf4040d003827949ec140500021788aa802050008679899806030009cf9122c060323b3a00ba1e42220068001acf4160209cf71869ecfc070002687cb2c020e001fef16cf80a0f018ff015cf436120008d8969c406020010819b1540a050ba27977ab4fc150391f79497c8c230006af7eb14041723b3a00aa1e42220001199f0bc0201000321a08380609000b49912140627000ee807d0406060f9aa1453f50e2d0188df72b7c3c0f0001009f89c0202018aa171b843c0f0001c1a083c04010012c1a08141c01000b099f8980a05018d6820ce43612000961a08280e07001ccf5f40c0a05000469a08180a0b0002487cb2c0202000ee805d0406060001e193204020b0002897d3240211002e2169bc80e070005109f8940606000088a082c02020002c03fc9c02020092378fa3c24030033df30cc80e070083df7d3241e030002706fb9c0206128dd96f22d7211000ea79d10c0a01000d017b32c0625000ea02bcd40606151eb764965d4030055f1979a41c070008291dcec04130000c9a080c0403001fef14cf80a0f00bf714348c220b00104f9b14c0a0504e47185244964b0018ff9f084121b00680018cf416020073878ba681e230064199f0643219001387951dc0a011abbe742b399e03001db052c4c0a0a008e496dba81e05000eb128cd8061101fae15fbfc44110a6ac88796d220e09726f6bb5ccc090001219f0a4020b0000ef9f88802010006b79d10406090d68e97b8f986050004c89f88406061bdc904ca85ce0e0042216dba812090002597735c020101241777354320f0363f8919ac8232006351959c81e0f0008291ccec04130001199f878020d00680017cf4160200071168bcc0409051e1094914c60600146992a080a05000d619d8d80a19000cc16d3ac060506deb13dc78960f0032c990a28120b001ce79917c0e07000ea02acd40606001fef12cf80a0f0021b092a040e0e0001ff8ca68020700022f82ae802010054b99f05c2e170005a99e8a80615008679793441e0f00021887aac0202000d805cc140612000d49613fc060105ef11918b4fc090005bf8aa840401050091908690e0f00680016cf41602018ff010cf43612000e194747c06090001499d0fc02070001999f8580213001fef11cf80a0f0188a99a9085a1b0005979f04c06210009a091a14060e01556841c8c320a000fc99e8b40c03002ba19f8581e090c61697f9056c0d000f1f9f8680e070000d89f86c02060002cf394ac020b00081715cf4040d018d681dce43612001388949dc0a0a00a8c99e83c54030053b152c441419002bd99b92c140500680015cf416021abbe741b399e0300da8f85abc2c070000d19f86802010057c0999641e060001a09799c020200351f8d25c120302e677969587e15 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_51 : ∀ i : ℕ, i < 256 → A (8*(13056+i)+7) :=
  certified_block 13056 0x0002088fa6c020a0002c7a302c0609000d8061c140612002dbf6fbb80e07001d97594440a0f00025981b18020d00422171ba8120909726f6fb5ccc0901556848c8c320a0007d9a301c0e070beba976ae8fa0500055fa30240a05000fc9a18b40c030000d8a286c020623b3a01da1e422200027fa30240603151eb768965d4030396f19a88cc4070002c045c9c0202001b909c9440e2a0009e193234060300a8c9a183c54031abbe748b399e030a01098720cfa190000d1a28680201000f6fa18ac0c09000047a300c0201000029a3004020100190082b0c0a0a006ed792a381e050002279520c02110002c7434a402090002487fb2c0202000dbf5944406030007116cbcc0409000329a189c0413000d2fa08d80a0f000b49a285c0c03000c077d3440601152be166955dc11000e194d47c0609000140a08dc020a000c40a28440e0e0057c09c9641e060016619c9340c2f000ea033cd406060003e7a28580603004b9f37cc81209000ee81bd0406060012d8a284c12060001a09a99c0202003c7881b0c121e0003d0a28540602000130a08dc0202008e11a08146c090033df37cc80e071bdc9051a85ce0e01d4d99e8648c05018ff021cf43612000eb9354cc06170005bf8da840401010ca19123c361b0015df932140a2b00081724cf4040d000240a281406120002188aaac0202004fe1852ec160b223fef19345e61b009190a185c420200680024cf41602003057a10045a0f002ae07cb440e0e03057921cec5415000321a283806090008679a9980603000119a10bc020100022f85ae802010053b157c4414190010819d1540a05001fef21cf80a0f0001c1a283c04010012c1a28141c01000d49653fc060100082927cec0413000b09a18980a05002a8109d0c0c210008d8989c406020002c044c9c0202039b588fa147e2a1fcf1f3f22e12130009cf9322c06030001c8969ec0206000320a280c0a0a000088a282c02021abbe747b399e0300091137cb8022f000ea032cd406060046409f8e41e1623b3a01aa1e42220001a8999ac020200064f8ba940419000ee819d0406060017578aaa80a050000d8a280406060002cf62c08021100680023cf416020000c9a280c0403000ea79f10c0a01008e4970ba81e05013f417eb2836090033df36cc80e070001b7999a8020b0133ef92a243c090b9fd872b0cf21600280186ad80e070001809c95c02060001e195204020b01cd5070b9c421609726f6eb5ccc09000900979d40606151eb767965d403005159a081846230055f1999a41c07018ff01fcf4361200117f9b1740a1b0002ef4cc7802110000efa18880201001e9047c8c0a120beba975ae8fa0500923791a3c24030002776f3b402010062c94cc78160b0006b79f1040609000c9f72b98060900025980b18020d0002687eb2c020e002679a18541c150002cf3f4ac020b001387971dc0a010006b9a100c062900680022cf416020035798f26412090007116bbcc04090002088ea6c020a001fef1fcf80a0f06deb142c78960f0007599d93806030ab9a97da98f20b0013e8a08b40e0e23b3a018a1e4222000ee817d0406060304119b8c49c0901fae162bfc44110002f94349c0211018d6827ce436120002c043c9c0202004b9f35cc812090003b775b78021b00190081b0c0a0a0002487eb2c020200082925cec04130002897f3240211051e1096914c6060002c7414a402090033df35cc80e071abbe746b399e030001719d144020300146994a080a050083df7f3241e030001499f0fc02070001afa108402130396f19988cc407002ba1a18581e09000fc9a08b40c0300680021cf41602006ed791a381e0500ee510350c2613002fa961c080e1504341997154a20901d2817eb184619001d97574440a0f000eb12ecd8061100a8c9a083c540300010fa108c020b000c187bb44061200218fa1084160b0000d1a186802010011499b1740a0f0001ff8ea680207000898a185c0a0a002bd99d92c14050315c058c2c5a12000e194b47c0609011a21969cc3c0f0017299f0f40e07000ea030cd4060600027071b9c020601286980b0c340d000d489f8dc0a0a000b49a185c0c030d68e97d8f986050005bf8ca8404010013a1a183c140f00021889aac02020001a09999c020200027f6b3cc02030085f79317c265f00680020cf416020003e7a1858060300022f84ae80201003d0f9f8d41c070012d8a184c12060004af32cc8021f0002597935c02010003d0a1854060201d4d99d8648c05001ccf6140c0a050033df34cc80e070359d019cec5a1e0003a79e9040405008e496fba81e0501556845c8c320a0002c042c9c0202151eb766965d4030016c79f0ec0e070290b78f23c620700351f8f25c1203009489633fc1e0f000867999980603009190a085c4202003827959ec14050042216fba8120902792949c744c130008171fcf4040d001fef1ccf80a0f0025ef9d1341203000ee813d04060600da8f87abc2c070008d8979c406020068001fcf4160200175789aa80a05000100a089c02020001c1a183c04010012c1a18141c01000cc16f3ac0605000b09a08980a05000961a18280e07000c9f71b98060900280185ad80e070007116abcc040909cf71879ecfc0700053859c2c02220001a8989ac0202000f879d12c0a0f000320a180c0a0a000088a182c0202 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_52 : ∀ i : ℕ, i < 256 → A (8*(13312+i)+7) :=
  certified_block 13312 0x001249a38980e0b0068002ccf41602000321a48380609001c0770bb80a23001db05ac4c0a0a0002e088adc0216000ab08ea940606000119a30bc0201002a811bd0c0c210001c1a483c04010012c1a48141c01000100a389c02020001ff91a680207000961a48280e0700419175b98120f000b09a38980a05000ee824d04060620fc8809966761e0010819f1540a050008679c998060300bd795147422190033df3ccc80e07000088a482c0202000081a4818020900079f58c54041100027f6f3cc020300233894a340e0e0beba978ae8fa0503057929cec54150279294fc744c130004a0a289c02220005bf8fa8404010000d8a48040606003827989ec1405002dbf71bb80e070008d89a9c4060200022f8d2a4020d0019e17f3440a0509726f71b5ccc090008172bcf4040d000b408da94061e000c9f75b980609000c077f3440601000ea7a110c0a010001c8989ec02060068002bcf416020001a89b9ac020220fc8805966761e000cc1733ac0605005100a383436120009cf9522c0603002edfa309c1a0d000ee823d04060600bf3790a682a15004fe1872ec160b01df487db44460e1abbe74bb399e030000efa38880201000121a30a4020b005f509b9a41e0a00104f9f14c0a050002c048c9c02020116c190a68360900022f87ae80201008e1195a1c2409000c187eb440612000e115346c06130002ef50c7802110006b7a110406090055f19b9a41c07000900999d406060007116ebcc04090001e197204020b004b9f3bcc812090002ef0f51c020b0d68e9808f98605001ccf6540c0a050006991d504022700d4398da942c0b0017578caa80a05001d975b4440a0f002059991dc0e070002178caa80205000759a300412270008292dcec04130007599f9380603017c919f8f85a0f000ea037cd406060068002acf41602001e904bc8c0a12001387991dc0a0100bec94d484221100923793a3c240300112003d14062e0304119d8c49c0909cf718a9ecfc0702feff892b4660d00bc2953464221f0006f8a0904061600280188ad80e07006f91793741a0d000597a304c06210002ef0d51c020b001ce79d17c0e07007e9086ae41e1e000149a10fc02070001719f144020300027074b9c020601fae165bfc4411000dbf5b444060300036fa18e4040900641fa10e4261300020890a6c020a02937f4bc784e270e3710819cd4a0a00a8c9a283c5403001fef27cf80a0f0000d1a386802010396f19b88cc407000f6fa28ac0c09000898a385c0a0a000ee821d040606003219a30741e0f00231fa0908120900146996a080a0501d43f6fbb8420900248fa384c1c070002896ebc8020b00432fa304c2a15002bd99f92c140500680029cf416021abbe74ab399e0300028f673fc02050002c047c9c0202000d49673fc0601001109a30840e07000140a18dc020a008e4972ba81e05006ed793a381e050003e7a385806030033df3acc80e070007d0a384c0a0a000ea036cd406060016619d9340c2f23b3a021a1e42220003d0a385406020006b8a0904060a0beba977ae8fa05000130a18dc0202008e11a18146c090ab9a97fa98f20b0001a09b99c020200081f9d16c061500190083b0c0a0a01d4d99f8648c05001fef26cf80a0f0003a7a090404050001ff90a680207000c9f74b98060900029f693ec020d00024880b2c0202000d2f69be8060f000277713b40201001249a28980e0b001e904ac8c0a1200081728cf4040d000321a38380609151eb769965d4030083df813241e03001159a28880e13105ce774a85441b00680028cf41602001677a306c12090001c1a383c04010005bf8ea8404010008679b9980603003057971f4120f002250a08fc1206000b09a28980a05000469a38180a0b00aaff9f12432050007116dbcc04090002188baac0202001db058c4c0a0a0155677339c3609003827979ec1405000088a382c0202000081a38180209000510a289406060008d8999c40602004b9f39cc8120901556849c8c320a000eb133cd806110290b79123c620700351f9125c1203000ab98d294060f0001c8979ec020606deb145c78960f00022f86ae802010000c9a380c0403018d682cce436120001a89a9ac02020065919f91424090d68e97f8f986050002c046c9c02021abbe749b399e030116c18fa683609000eb9374cc06170001879d16c020101fae164bfc4411005027a10cc221100680027cf416020026178d2940e07008e1194a1c24090001809d95c0206000e614d47c061b000d97a30540e07000ee81ed04060600618f999b81e0f0017578baa80a050000efa288802010133ef93a243c090002178baa8020500027073b9c02060055f19a9a41c070002597b35c0201000131a10dc02050022199c8540c5b0003674f47402170602f77336c960f1bdc9052a85ce0e000119a2878020d0062c94ec78160b09cf71899ecfc07010a879b1743e1f00280187ad80e0701d43f6ebb842090002896dbc8020b013f417fb28360900923792a3c2403002e216dbc80e0700ca2f9d144361b000d61a08d80a190e3710809cd4a0a0007599e938060300027f6d3cc0203000167a300406110000a9a304402010004b0a280c0a1e0006efa303c0a0500680026cf41602008e4971ba81e050000d1a3024020d000cf9a3024120900009fa303c02030033df38cc80e07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_53 : ∀ i : ℕ, i < 256 → A (8*(13568+i)+7) :=
  certified_block 13568 0x0006b7a310406090001b79d9a8020b1abbe74fb399e03018ff02fcf43612000eb13bcd80611019fb966be43c4b0009cf9722c06030002cf68c08021100022f8f2a4020d00027077b9c020600190086b0c0a0a001a08a19340e0e0055f19d9a41c07023fbf10d244401128dd97722d72110002188eaac020200081731cf4040d0009009b9d406060002e913d2802050002c04cc9c0202000759a19380603017c91a18f85a0f00680031cf41602000199a585802130001e199204020b0093319b1642a4d00024883b2c02020033df40cc80e0701a5d7991d44e27023fbf0fd244401002ba1a58581e090018388aadc0a0a000f1fa58680e070000d8a586c0206005b4f1fd141419000fc9a48b40c030006875347402270002e912d2802050013879b1dc0a0100b0dfa28f836090beba97aae8fa0500036fa38e40409000c07813440601001ce79f17c0e070000d1a58680201008e4975ba81e0500022f89ae80201000cf9713cc0609000f6fa48ac0c0900d4398fa942c0b002e2171bc80e0700923795a3c24030017578eaa80a05000ea03ccd4060601286985b0c340d0002178eaa8020500231fa2908120900027f713cc0203023fbf0dd24440100da8f8cabc2c07000c9f77b980609002dbf73bb80e07001729a30f40e07001109a50840e07002bd9a192c14050000f9a508402090003e7a58580603000140a38dc020a0007d0a584c0a0a0012d8a584c1206001b71753ac0a05023fbf0cd2444010003d0a58540602003579932641209004650a28e41e1e00a8c00cd241e1e003d0fa38d41c0700146998a080a050434199b154a209000130a38dc02020028018aad80e071abbe74eb399e03000798a09440612023fbf0bd244401000167a506c02110021b098a040e0e0188df79b7c3c0f01d2d7a18887e150002e90fd2802050003a7a2904040500a7f813d141e32009190a485c42020016c7a30ec0e07000321a58380609023fbf0ad2444010002c04bc9c0202000d2f6cbe8060f006ed795a381e050000a1a58380207002c377ab780e150001c1a583c04010012c1a58141c01151eb76c965d403000100a489c0202023fbf09d244401000389693fc0219000469a58180a0b000b09a48980a05050091968690e0f0e3710839cd4a0a002250a28fc12060025efa11341203000320a580c0a0a023fbf08d244401000081a58180209000eb93d4cc061700aaffa112432050002e90dd2802050008679d99806030068002fcf41602018d6833ce43612023fbf07d2444010001ff92a6802070000d8a5804060600025984b18020d0a6ac88d96d220e0000c9a580c04030020df85b0c0c0f023fbf06d2444010008f79b1cc060f0002e90cd2802050002399523c02110004611551c021d00026882b2c020e023fbf05d2444010e99e07f9b5563a0008d89b9c406020035c9115240e070284505ac444e1a023fbf04d244401000b91a501c1215005100a483436120002e90bd2802050005bf90a840401000d97a50540e070155684dc8c320a023fbf02d2444010001c8999ec02060001879f16c02010000efa4888020100082931cec04131a72295597e14130004c8a488406060002e90ad2802050033df3ecc80e070228f98ea84541501e24fa10c472030002188daac020200351f9325c12031abbe74db399e0300028970bc8020b05bb49970acfa19008e4974ba81e050002e909d2802050083df833241e0300bad093a4c2a0e0068002ecf41602000ab98f294060f0ba2797dab4fc150035c90f5240e070002c04ac9c0202018d6832ce436120002e908d28020500422174ba81209000cd1733b4060b0000a9a50440201002dbf72bb80e070006efa503c0a050002ef1751c020b000c9f76b98060900028f693fc0205000759a09380603000d49693fc060100022f88ae802010026178f2940e070002c7a502c060901a26185af842190002e906d280205000199a48580213002fa966c080e15000277733b4020100079f59c5404110304119e8c49c090002e905d2802050017578daa80a0500055fa50240a05000f4f1f50c061d0002178daa802050002e904d28020500027fa5024060300923794a3c240300b0dfa18f836090002e903d28020500029f6b3ec020d00036fa28e4040900005fa501402050008172dcf4040d0002e901d280205000171a500c06030000d1a48680201000047a500c0201000029a500402010068002dcf4160220fc880e966761e0002cf66c080211018aa177b843c0f0033df3dcc80e07000d8064c140612051e1099914c606000711a28b8062104690f9a8e8be1f0035c90b5240e07000b49a485c0c0300020891a6c020a000371a30a4021d002bd9a092c140501df2f9125c4e13000d48a28dc0a0a000630a28d4061200146997a080a05000ea039cd406060003e7a48580603001729a10cc0e310002597d35c02010012d8a484c1206000ee825d0406060009e19523406030003d0a48540602000187a0928020d003d0fa28d41c070057c09e9641e060035c9095240e07000130a28dc0202008e11a28146c090002c049c9c02020002f94949c0211006ed794a381e050012df9b1bc0a0d0062c951c78160b001fef2acf80a0f01d4d9a08648c050001a09c99c0202029bf883afc5a1e0002cf454ac020b005b4f17d141419009190a385c4202 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_54 : ∀ i : ℕ, i < 256 → A (8*(13824+i)+7) :=
  certified_block 13824 0x0396f19f88cc40701556852c8c320a007c1f8dac81e19003d0fa58d41c07010db13fcc82a310032b952c880e23000130a58dc0202008e11a58146c0900028f6d3fc02050020b70fd380a05000d496d3fc06010002b7a50dc02190ab9a984a98f20b00084713d34040b0002ef2551c020b1abbe752b399e03009190a685c420200024885b2c020200680036cf416021247d9712c5522701d4d9a38648c0500175790aa80a050434199d154a2090001c1a783c04010012c1a78141c0100022f8bae802010014699aa080a05023fbf1bd244401000100a689c02020002e91dd2802050003010153c020d00a8c01bd241e1e000b09a68980a050001a09f99c0202001677a70043609000320a780c0a0a000088a782c0202000081a78180209000c07833440601002250a48fc1206011a219c9cc3c0f0002c04fc9c0202000510a689406060025efa313412030004af42cc8021f09cf718e9ecfc070000d8a78040606000a87a68280e2300aaffa312432050000c9a780c040300084711d34040b0020b70cd380a05006ed797a381e050002a7614440207023fbf1ad244401004640a48e41e160005519c9d404170008679f99806030002e91cd280205000ea040cd40606000951a508c062d000f87a312c0a0f0009a099a14060e0020b70bd380a05008e4977ba81e050d68e9848f98605000ee82fd04060601d43f74bb84209000d97a70540e070b913f7daacfc3f005027a50cc22110153bf9d1a4462300680035cf416020008f79d1cc060f0000efa68880201000c9f79b9806090030579b1f4120f0004c8a688406060000efa7044020d0008d89d9c40602023fbf19d24440100079f5dc540411001fef33cf80a0f0038279b9ec1405000187a116c020100027f733cc0203000131a50dc02050001a89e9ac020201e24fa30c4720323b3a02fa1e4222001b71773ac0a0500082937cec0413000cc1773ac06050020b708d380a050001c89b9ec02060113e188af832190a6ac88f96d220e1abbe751b399e030008470ed34040b0000a9a70440201013f4184b2836090006efa703c0a050004b0a680c0a1e009ad99f1942a070000d1a7024020d023fbf18d24440100009fa703c02030099e9a507c3e1f0005bf92a8404010002c7a702c06090055f19e9a41c07002648a280446460008470dd34040b0002e91ad280205000759a29380603017c91a28f85a0f006aa002d34161a0009009c9d4060600351f9525c120300055fa70240a050002c04ec9c020206deb14dc78960f000f1fa68680e0700027fa7024060300bad095a4c2a0e00680034cf41602000fc9a58b40c0300bf3793a682a150002188faac0202023fbf17d244401001e9051c8c0a1200190087b0c0a0a000171a700c060300036fa48e40409000047a700c0201000029a700402010116c193a683609000898a685c0a0a000407a114c021f151eb76e965d4030005f1a50cc06030003a8a68440612001c2071bcc0a1e00248fa684c1c07004b9f42cc8120900027078b9c0206001db05ec4c0a0a000b49a685c0c030018388badc0a0a00231fa3908120900024884b2c02020106ef97224361b023fbf16d2444010063519c9c81e0f0002ef2151c020b0011ef9f1840a1d0003e7a6858060300923796a3c2403002bd9a292c1405000ee82dd040606000e195547c060900d43990a942c0b0003d0a6854060200bf715148c220b00022f8aae802010017578faa80a0500f81066c0c2a2a00084708d34040b0002178faa8020500419178b98120f0062c955c78160b000130a48dc0202008e11a48146c090beba97bae8fa05023fbf15d24440100084707d34040b001ccf6940c0a0500680033cf416021abbe750b399e0300046981344021f00146999a080a0501d2d7a28887e15009190a585c4202008e4976ba81e0500a0d7494ac1e0f017a0797a084623000ea03ecd4060609cf718d9ecfc070002e917d28020500028972bc8020b0001c1a683c0401000119a50bc02010001a09e99c0202000a29952540609000100a589c0202023fbf14d244401000c9f78b9806090d68e9838f986050002c04dc9c020200a8c014d241e1e00084702d34040b002dbf74bb80e07000320a680c0a0a000088a682c0202000ee82cd04060609726f74b5ccc09007c39a31042a0700ca2fa100ca21b000510a589406060014e70fd18063d001081a11540a050002e916d280205000281a193802170000d8a68040606000277753b40201023fbf13d2444010000c9a680c0403018d6836ce436120033df41cc80e070009879920c0609001d975f4440a0f001dc95d44c0a1900081732cf4040d223fef2b345e61b00028f6b3fc02050035c9195240e07000d496b3fc060100041975ba8021d00680032cf416021bdc9058a85ce0e018aa179b843c0f000ea7a310c0a01013f4183b2836090002e915d280205023fbf12d244401002edfa509c1a0d0008d89c9c406020002597f35c02010038279a9ec140500233896a340e0e0000efa58880201010ca19523c361b000121a50a4020b0004c8a588406060155684fc8c320a0001a89d9ac0202204e79389a64c1500071171bcc0409000ea03dcd40606000dbf5f4440603002679a58541c15000119a5878020d023fbf11d24440100082934cec04130005bf91a8404010062c954c78160b (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_55 : ∀ i : ℕ, i < 256 → A (8*(14080+i)+7) :=
  certified_block 14080 0x00022f8dae8020100da8f90abc2c07000b808ead4061a006ed799a381e0500024887b2c020201556855c8c320a016e4f1553c32050020b71bd380a05000eb143cd806110009a09ba14060e000131a70dc0205001fef39cf80a0f0089f901d481a0d0020e908d480a0509cf71909ecfc07000ebfa59080a19000187a316c02010002e925d2802050008d89f9c406020000a9a904402010030579d1f4120f0006efa903c0a050003011753c020d000339a900c0a0f0001a8a09ac02020019e1853440a0500009fa903c02030040489d9e416160020e906d480a050002c7a902c0609000c07853440601023fbf23d24440101fae16dbfc44110035c9275240e070020b71ad380a050002707bb9c02060001b7a09a8020b0001c89d9ec0206091a5f832dcd22300055fa90240a050001ff96a68020700071175bcc04090008173acf4040d00027fa9024060300028f6f3fc02050602f77b36c960f000d496f3fc06010055f1a09a41c070068003acf41602000fc9a78b40c03006aa019d34161a0006f8a59040616000171a900c06030008471cd34040b000047a900c0201000029a90040201000c1884b4406120008293ccec041300a8c9a783c5403151eb771965d4030020b719d380a0503057938cec5415000f6fa78ac0c090033df47cc80e070005f1a70cc060304596f9d16ca21b023fbf22d244401002ae084b440e0e000b49a885c0c030005bf94a8404010002ef59c7802110013a1a883c140f000ee834d0406060290b79723c620700351f9725c1203000eb142cd8061100231fa590812090003e7a885806030002e08dadc0216008e4979ba81e050012d8a884c1206000d48a68dc0a0a016e4f1153c32050003d0a88540602000140a68dc020a0020b718d380a05000c9f7bb980609002bd9a492c140501d43f76bb84209013f4186b2836090002e923d280205107ba17e92da40f001729a50cc0e31003d0fa68d41c070063519e9c81e0f00021891aac0202000130a68dc0202008e11a68146c0900025988b18020d000cf9753cc0609023fbf21d244401007a4fa28f82a3f0006af88b140417002dbf77bb80e071abbe754b399e03009190a785c420200680039cf4160209726f77b5ccc09000cc1793ac060500027f753cc020300923798a3c24030001c1a883c04010012c1a88141c010002a7634440207016e4f0f53c3205000119a70bc0201002617932940e07000100a789c02020074c1a706c361b002f81a783c241f02e6309a82cfa32000b09a78980a05006aa016d34161a000320a880c0a0a000088a882c02020002e922d280205004b9f46cc812090014699ba080a05018d683cce436120001a0a099c0202002250a58fc1206000510a7894060600175791aa80a05023fbf20d2444010000d8a8804060600021791aa802050002c051c9c02020000c9a880c040300310062c440e0e00024886b2c020200a0d74d4ac1e0f00022f8cae80201001081a31540a05000281a393802170009e199234060300da8f8fabc2c07004640a58e41e160013889d9dc0a0a00079f5fc540411000a2997254060901df2f9525c4e1302319f9721c5a2d0003087fb6c0216000867a099806030020b715d380a05005100a78343612006ed798a381e0510f4c77d24d56090002707ab9c0206000ea7a510c0a01006591a4914240901286988b0c340d000f01a780c1c1f0000efa788802010009a09aa14060e023fbf1fd244401016e4f0b53c32050009879b20c0609000d018532c062502258792a7c541500c7a7a313c36090c36808b93d521a151eb770965d403002679a78541c1501556853c8c320a0020b714d380a050008293acec04130008d89e9c406020032b953c880e230002c74f4a402090beba97dae8fa050035c9235240e07000180a295c02060038279c9ec14050001a89f9ac0202006aa013d34161a016e4f0953c3205045e018530c7e151abbe753b399e030b9fd87ab0cf2160001ff95a6802070013e8a68b40e0e0002e920d2802050c6169899056c0d0001c89c9ec02060020b713d380a05023fbf1ed244401005f509f9a41e0a001a08a39340e0e002ae083b440e0e008e4978ba81e050002cf6bc080211016e4f0753c3205223fef31345e61b0033df45cc80e0704fe999283d441b01d43f75bb84209000759a393806030a6ac89096d220e000c9f7ab9806090001afa70840213000f1fa78680e070000d8a786c020600081737cf4040d0009cf9922c06031bdc905ba85ce0e000fc9a68b40c030005bf93a840401000cd1773b4060b00680037cf41602001ccf6b40c0a05000149a50fc0207016e4f0353c32050000d1a786802010002e91fd28020500a8c9a683c5403023fbf1dd24440100641fa50e426130001e19b204020b0020599d1dc0e07000171a3144020300a7f821d141e320020b711d380a05001fef35cf80a0f000277773b40201001ce7a117c0e07000b49a785c0c030002598135c02010013879d1dc0a010133ef98a243c0900021890aac020200231fa49081209000777a78180e15001109a70840e07000e195747c06090003e7a78580603001729a50f40e070007d0a784c0a0a0012d8a784c12060020b710d380a05000ea041cd406060003d0a785406020063519d9c81e0f0062c957c78160b000d6079b940622023fbf1cd244401 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_56 : ∀ i : ℕ, i < 256 → A (8*(14336+i)+7) :=
  certified_block 14336 0x0003d0aa85406021bdc9060a85ce0e016e4f1f53c32050128698bb0c340d005469a98782a150020e918d480a050002777b3b4020101d28189b184619000ab095a940606000b3793aa8061b0002ef3151c020b0020b723d380a05002bd9a692c14050019e1873440a05023fbf2ad2444010c17ff0350cd2230089f916d481a0d000130a88dc0202000c078734406010002cf6fc080211007e908eae41e1e000321aa8380609004f9813d4c1206000ea048cd40606009190a985c42020033df4bcc80e070005bf96a8404010002409ca1c02120001c1aa83c04010012c1aa8141c010002e92bd280205006351a09c81e0f0003a7a790404050133ef9ba243c09000469aa8180a0b000119a90bc0201000100a989c020201d4d9a68648c050089f915d481a0d0d68e9888f98605000b09a98980a05000088aa82c02020002707db9c020601df4885b44460e0571a1474bc7e15000c1886b4406120020b722d380a05051e109f914c6060003675d474021700084724d34040b000510a989406060000d8aa80406060020e916d480a05000ee839d0406060000c9aa80c04030beba980ae8fa05023fbf29d244401000eb146cd8061100021893aac02020092379aa3c240300071177bcc04090004a0a889c02220001a0a299c020200082940cec0413023da175805d44f0002f95549c02110041917db98120f0012dfa11bc0a0d0074c1a5004a21b018d6841ce43612001081a51540a0500d0718f2dc2a150002f71154c02090002e92ad2802050020e915d480a050002e869c2c021200028f713fc0205006419a90643219000d49713fc06010002598ab18020d0020b721d380a05000a019d204061d0000efa98880201000ea7a710c0a0100064f94a9404190004c8a98840606000867a2998060300d43994a942c0b01556857c8c320a039b899e9848c23008e497bba81e0500103fa513c0a1d0009e19b2340603000c9f7db9806090018388fadc0a0a00175793aa80a050032c99ba28120b023fbf28d24440100021793aa8020501cd507bb9c42160033df4acc80e07000a299925406091abbe757b399e03006aa020d34161a0002f70f54c0209006ed79aa381e050002ef2f51c020b004f980ed4c12060006b7a710406090009a09ca14060e000ee838d040606000180a495c020600104fa514c0a050020b720d380a0500022f8eae802010002e929d28020500028977bc8020b000699355040227001b717b3ac0a050001a8a19ac0202000cc17b3ac0605004f980dd4c120609726f79b5ccc09001ccf8eab80a4100024888b2c02020035c92b5240e0700324fa9014361b000eb145cd806110083df893241e0300027f773cc0203000f1fa98680e070000d8a986c02060002f70d54c02090089f910d481a0d000759a593806030001c89e9ec0206001de195a840c11023fbf27d2444010014e725d18063d0004197aba8021d0a30e75902e42110023389aa340e0e0000d1a986802010002c054c9c0202000e195b47c06090020b71fd380a0500a8c9a883c540300036fa78e4040900a9d71b5341e2700b0dfa68f83609000f6fa88ac0c0900248fa984c1c070020e911d480a0500f8106bc0c2a2a00084721d34040b000b49a985c0c030002e928d280205000ab094a940606000171a51440203000f81a906c0e15000c40a98440e0e10f4c77f24d56090009cf9b22c0603001109a90840e070003e7a985806030000f9a90840209000ea046cd406060002707cb9c0206000d2fa78d80a0f0020e910d480a050003d0a9854060200bf715748c220b0001e19d204020b000dbf6544406030033df49cc80e070d68e9878f986050005bf95a84040101072fa50fc46230013879f1dc0a0100071176bcc04090002e868c2c02120002b1873340213003d0fa78d41c070beba97fae8fa05004f9807d4c1206000130a78dc0202008e11a78146c0900084720d34040b0133ef9aa243c091abbe756b399e03002ae085b440e0e004f9806d4c12060002f70754c0209009190a885c4202001249a88980e0b00310064c440e0e0002e927d280205004f9805d4c12060001c1a983c04010012c1a98141c010020e90ed480a05151eb772965d403004f9804d4c120601d4d9a58648c050002f70554c0209000100a889c02020020b71dd380a050e3710889cd4a0a08dd39948dd340b000b09a88980a05001677a90043609000088a982c0202004f9800d4c120600923799a3c2403023fbf25d2444010020df8ab0c0c0f0002f70154c020900025989b18020d016e4f1753c3205000510a88940606002250a68fc12060000d8a98040606001e9056c8c0a12000eb9474cc06170001a0a199c020201d43f77bb842090003d052c9c021a0002c053c9c0202000c118baf8061f007c1f8fac81e190003011953c020d008679853441e0f00aaffa512432050002598335c0201000cd1793b4060b0002e926d280205000ea045cd406060018388eadc0a0a002e2176bc80e070020e90bd480a0500a0d74f4ac1e0f0089f907d481a0d00175792aa80a0509726f78b5ccc09000d97a90540e070068003bcf41602018ff039cf436120033df48cc80e07000867a199806031066893085a764b000277793b402010000efa888802010008293dcec04130005519e9d404170004c8a88840606223fef35345e61b (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_57 : ∀ i : ℕ, i < 256 → A (8*(14592+i)+7) :=
  certified_block 14592 0x1abbe75bb399e030116c199a683609000c07893440601000ea7a910c0a010092379ca3c2403002dbf7cbb80e07006591a891424090002e931d280205000119ab878020d0014699fa080a05014b59a90bc5a0f00bec95d4842211002e217abc80e070002a76944402070002777d3b40201000867a49980603000298a09ec021600021895aac0202019ecf0f554361b000d607fb9406220d68e98a8f98605001388a19dc0a0a00c7a7a713c3609001db067c4c0a0a03057941cec54150008472bd34040b0003100dd5c020e0002c7574a402090006b7a910406090089f91fd481a0d01df4887b44460e001fef41cf80a0f002617972940e070020e920d480a05145b3f6fa897657000eb94d4cc06170009e19d2340603000d61a98d80a190003012753c020d05ef119e8b4fc0909dcd70ed28b615002ae088b440e0e004b9f4ecc81209002ba1ab8581e0900d43996a942c0b023fbf2fd2444010000d8ab86c02060008d8a29c40602001a08a79340e0e000a299b25406090001a8a39ac02020009879f20c06090beba982ae8fa050002c058c9c0202000fc9aa8b40c03013f418ab2836090002e930d2802050000d1ab8680201017c91a78f85a0f00010fab08c020b00680042cf41602003827a09ec1405004f981cd4c120600a8c9aa83c540306deb157c78960f0020e91fd480a0500248fab84c1c07000f6faa8ac0c090019008db0c0a0a0041917fb98120f000b49ab85c0c03000ee83dd040606001ccf7140c0a050055f1a39a41c0700738798a681e2300da8f93abc2c0700618fa29b81e0f0020b728d380a050315c069c2c5a120003e7ab8580603003057ab06c1e0f0000f9ab0840209000171a7144020300022f90ae80201000509a791c041d0003d0ab85406020023389ca340e0e00231fa8908120909cf71939ecfc07000d48a98dc0a0a000900a19d406061abbe75ab399e03023fbf2ed24440100a74f8eaec242706af717f35ca21b001ce7a517c0e070020e91ed480a05008e497dba81e0501fae171bfc4411036e0723d285a2d000167ab06c0211002bd9a792c140500031005d5c020e000d2f75be8060f000130a98dc02020002488ab2c0202000d49733fc060100029f753ec020d0083df8b3241e03151eb775965d403009190aa85c42020000a1ab83802070001e19f204020b0001c1ab83c0401001387a11dc0a01000aef97284061b001677ab06c12090020b727d380a0501d43f7abb84209000469ab8180a0b0003a7a8904040500082943cec0413000100aa89c0202001149a51740a0f001e905ac8c0a12000320ab80c0a0a000088ab82c0202000081ab8180209000cc17d3ac0605002dbf7bbb80e070057c0a59641e060005bf97a840401000ea04acd406060133ef9ca243c09002e2179bc80e07000cf9793cc06090000d8ab8040606000bf9992440237023fbf2dd2444010000c9ab80c040326c0d1079ce84170002c057c9c02020036e1972841215004f9819d4c120600081fa516c061500027f793cc020300030883b6c02160089f91bd481a0d017e8959c88361b0002f95749c0211005f01a98842c210025efa7134120300a491a09c82a210305793fcec54150116c198a6836090001a0a399c02020020b726d380a050228f995a8454150d68e9898f98605045e018930c7e150092379ba3c240310f4c78124d560926c0d1039ce84170002cf70c080211001b11ab0341a0d08dd39968dd340b00021894aac020201556859c8c320a0000efaa8880201000f87a712c0a0f0000efab044020d0004c8aa88406060002707eb9c02060004af4bcc8021f006591a79142409223fef3b345e61b0021b09ea040e0e002ae087b440e0e002679aa8541c15000867a39980603000489aa848061b1abbe759b399e030beba981ae8fa05023fbf2cd244401006aa025d34161a00081740cf4040d000131a90dc0205000eb94b4cc06170e37108a9cd4a0a0181d782b5c3c2d000167ab00406110000a9ab0440201000ee83bd0406060006efab03c0a050020b725d380a05000339ab00c0a0f01e24fa70c472030002e92dd28020500009fab03c02030002c7554a40209000187a516c02010035c92f5240e07000180a595c020600175794aa80a0500020898a6c020a0033df4ccc80e0700021794aa80205000199aa85802130002f71754c02090008d8a19c406020020e91ad480a0500055fab0240a0501d2379d1ec52290001a8a29ac0202002ba1aa8581e0900027fab0240603000f1faa8680e070000d8aa86c0206000401ab0140a0500026889b2c020e000d2f74be8060f00005fab0140205008e497cba81e05000c9f7eb980609000171ab00c06030002598535c0201000047ab00c0201000029ab00402010000d1aa868020107d4c047c9ca23600084726d34040b0020b724d380a050001c89f9ec020600a8c9a983c540301d82f76bc8422109cf71929ecfc070020e919d480a05004f9815d4c120600b0dfa78f83609005fff34cdc145f0005f1a90cc0603000b49aa85c0c030002e92cd28020500024889b2c02020013a1aa83c140f0003298137c0217000cd17b3b4060b030411a48c49c0902feff912b4660d0001ff98a6802070003e7aa8580603000900a09d40606002dbf7abb80e070012d8aa84c12060003012153c020d0068003fcf41602 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_58 : ∀ i : ℕ, i < 256 → A (8*(14848+i)+7) :=
  certified_block 14848 0x0055f1a59a41c070089f927d481a0d000171a914402030002e936d28020500231faa90812090001c8a29ec0206001729ab0f40e07000ee842d040606151eb778965d40300175797aa80a05002dbf7ebb80e07000c188ab44061200021797aa8020501df4889b44460e09726f7eb5ccc09006aa02fd34161a003d0fab8d41c07000321ad83806090002777f3b40201000130ab8dc0202002bd9a992c1405000900a39d406060000a1ad8380207009190ac85c42020001c1ad83c04010012c1ad8141c010053b16ac4414190006b8aa904060a000961ad8280e070002598eb18020d000469ad8180a0b002e49ad0442211013f418cb283609000187a9928020d00da8f95abc2c07000100ac89c02020016c7ab0ec0e07000088ad82c0202000081ad81802090002c05bc9c02020089f926d481a0d0134d0a881ca21200680046cf416020001ff9ba68020700027081b9c020601d4d9a98648c05001387a31dc0a010000d8ad804060600022f92ae80201000510ac89406060000c9ad80c0403023fbf34d244401001e6fa51a40e150057c0a79641e06128dd98122d7211008e119fa1c2409000577a6974041d0002e935d280205002250aa8fc1206223fef41345e61b00ae3818d141e6e000dbf6b4440603006aa02ed34161a152be176955dc11014451a90b45a2d0002409fa1c02120033df51cc80e07000ab098a94060600419181b98120f02792960c744c13016e4f2b53c32050025efa913412030020b72ed380a05000ee841d0406060133ef9ea243c09009489753fc1e0f0020e926d480a0500bad09ca4c2a0e0089f925d481a0d00bec95f4842211025329a7868a21b0000efac88802010005bf99a8404010013200fd5406360083df8d3241e03001f27554b40a190007117bbcc04090003d90b564021900a0d7574ac1e0f000f87a912c0a0f0002ef61c7802110a6ac89696d220e000e196147c0609006591a99142409004f9823d4c1206000c9f81b9806090062c961c78160b00031017d5c020e0002ef3951c020b0008472fd34040b001ccf7340c0a050188df83b7c3c0f000131ab0dc02050000a9ad0440201001e905dc8c0a120006efad03c0a05000867a599806030002c7594a402090000d1ad024020d000cf9ad024120900009fad03c02030042217fba8120900680045cf416020002c7ad02c06090020e925d480a05001388a29dc0a0a01e24fa90c47203001c077cbb80a230020b72dd380a051bdc9064a85ce0e00031016d5c020e0007d9ad01c0e07000d2f77be8060f00021896aac0202000187a716c0201000180a795c02060002e092adc021600027fad0240603151eb777965d403004f9822d4c1206000d49753fc0601017e895cc88361b000cc17f3ac060500005fad014020500a560a19cc2a2a000eb94f4cc0617000171ad00c06030d68e98b8f98605000047ad00c0201000029ad00402010008d8a39c406020000d1ac86802010001a8a49ac020200bf715d48c220b000898ac85c0a0a000759a893806030008472ed34040b0033df50cc80e0700a8c9ab83c5403006ed79da381e0500248fac84c1c070020e924d480a0500036faa8e404090002089aa6c020a023fbf32d244401009ad9a51942a070005f1ab0cc060300027f7b3cc020300a8c032d241e1e000c40ac8440e0e00175796aa80a05000f811355c06150002e933d2802050003e7ac85806031abbe75cb399e030055f1a49a41c070012d8ac84c12060001c8a19ec0206000371ab0a4021d0003d0ac8540602018d6847ce4361200183892adc0a0a013f418bb28360900027080b9c020600231fa99081209000d48aa8dc0a0a000630aa8d406120beba983ae8fa05000140aa8dc020a01161fa584c6c5100036761474021700680044cf416020019008eb0c0a0a00da8f94abc2c07000900a29d406060023389da340e0e0089f922d481a0d0020e923d480a050009cfab82c0c27002bd9a892c1405000130aa8dc0202008e11aa8146c090008472dd34040b0062c960c78160b00022f91ae80201009190ab85c4202004f9820d4c12060001c1ac83c04010012c1ac8141c010068f78d30c1a27018ff042cf43612000961ac8280e07000ee83fd040606000469ac8180a0b023fbf31d244401008817a79382a150003b783b78021b000119ab0bc0201116f517f285520d0007117abcc0409000088ac82c0202000b09ab8980a0502feff932b4660d0002598735c020101d4d9a88648c0500a7df355141e2d000f4f3b50c061d0092c7773e41e0f002661434d40a4b000ab097a9406060002c059c9c0202000510ab89406060002488bb2c02020000c9ac80c0403000c9f80b9806090003d058c9c021a014907a88e45415008e497eba81e05002250a98fc12060290b79b23c620700351f9b25c1203001ed1a39880e310133ef9da243c0900bad09ba4c2a0e016e4f2753c32050005bf98a840401002c3783b780e15000ea04ccd40606051e10a1914c60600f3d8a2844666601fae172bfc44110a6ac89596d220e0155685bc8c320a00081743cf4040d001d97694440a0f005100ab83436120018ffab084121b0001a0a499c02020002f71f54c020900680043cf41602001081a71540a0501d43f7bbb84209000f01ab80c1c1f0000efab8880201000cd17d3b4060b0012dfa31bc0a0d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_59 : ∀ i : ℕ, i < 256 → A (8*(15104+i)+7) :=
  certified_block 15104 0x000240a1a1c0212000119ae878020d09cf71979ecfc07000bb8ad89c0a1e001e5f64c780a190001a0a799c020200190091b0c0a0a01190876bf42e2e0068004acf4160200022f94ae802010003013353c020d0000a9af04402010092b7ab1142e170006efaf03c0a05000131ad0dc020509726f80b5ccc090002c05ec9c0202000cf9af0241209000277813b4020100bf716148c220b00324fa121c121b151eb77a965d4030036375f4740e490002897ebc8020b20fc883c966761e0013e8ad8b40e0e002e217ebc80e0709dcd723d28b61501556860c8c320a0005bf9ba84040101fae176bfc441100055faf0240a05023fbf39d2444010002e93ad2802050beba986ae8fa0500027faf0240603002ba1ae8581e0900181f9ea280a37000401af0140a050000d8ae86c020600036765474021700005faf01402050092379fa3c2403002e31a994c1419000187a916c0201000699435040227000047af00c0201000029af00402010116c19ca683609000f4fab1240a0d0000d1ae86802010047af6bc48122100084735d34040b000898ae85c0a0a004971ab88c24390002488eb2c02020083df8f3241e030003a8ae844061200038813d6c021600a8c9ad83c54030002f72b54c020901286990b0c340d000759aa9380603000b49ae85c0c0300022f992a4020d00036fac8e404090002679130c020f0001a8a69ac02020005f1ad0cc06031bdc9067a85ce0e000eb150cd8061105ef11a18b4fc090003e7ae85806030033df54cc80e070007d0ae84c0a0a0012d8ae84c120600021898aac0202004f982ad4c12060003d0ae8540602009ad9a71942a07005f50a69a41e0a0c219121514d22300680049cf416020020b733d380a05003057a31f4120f0c6169919056c0d000d2fac8d80a0f003827a39ec1405006ed79fa381e05023fbf38d2444010055f1a69a41c070002e939d2802050188df85b7c3c0f0007117dbcc0409000581a993c041f009489773fc1e0f00618fa59b81e0f0002a76d44402070001c8a39ec0206008e4981ba81e05003d0fac8d41c07000dbf6d4440603105ce783a85441b000130ac8dc02020000a1ae838020700084734d34040b0001c1ae83c04010012c1ae8141c0101cd5081b9c4216010d39ab0a452290002c05dc9c0202018ff047cf436120d68e98d8f9860500175798aa80a05003057ad0045a0f045e018d30c7e1500021798aa80205000f811f55c0615000100ad89c0202000119ad0bc0201000081ae81802090002f95d49c02110003a7ab9040405039fd107d645c17001ccf7540c0a0503057947cec541506deb15cc78960f0020e92bd480a05000ee844d0406060000d8ae8040606001b71813ac0a0501d4d9aa8648c050000c9ae80c04030003101fd5c020e0020b732d380a0500a7df3b5141e2d0008294acec0413000d2f79be8060f1abbe75fb399e03002dbf7fbb80e0700da8f96abc2c070057c0a89641e060002598fb18020d151eb779965d4030002f72954c0209023fbf37d244401016e4f2f53c3205013f418db28360900028f773fc0205004b9f53cc81209000d49773fc0601008e11a0a1c2409002e217dbc80e0709cf71969ecfc07004fe1932ec160b00680048cf41602005100ad834361200022f93ae802010d5787713a4fa19004640ab8e41e16004f9828d4c1206000240a0a1c0212019ecf1f554361b002edfad09c1a0d0000efad888020100027f7d3cc0203001ccf93ab80a410004c8ad88406060beba985ae8fa05051e10a3914c606001081a91540a050133ef9fa243c090001a0a699c02020290b79d23c620700351f9d25c1203000ea7ab10c0a010089f929d481a0d000f811d55c06150134d091af43612000ea050cd406060011203ad14062e00280194ad80e07014b59ab0bc5a0f0002c75b4a402090005bf9aa84040100217f1955c0a23039b589ca147e2a01b30f9f00d0e2d003c788fb0c121e02e677a59587e150063d95ec78163d1a72296597e14130002e86fc2c02120035c9395240e070003101dd5c020e00bf379ba682a15000867a699806030002598935c020100c7a7a913c3609000ebfaa9080a19023fbf36d2444010092379ea3c2403000e116546c06130002c05cc9c02020002e937d2802050128698fb0c340d0003012f53c020d018d684ace43612001388a39dc0a0a0002cf594ac020b002ba1ad8581e0900bf715f48c220b00104fa914c0a050000d8ad86c02060001afad084021326c0d11e9ce84170228f998a8454150089f928d481a0d0007117cbcc04090155685ec8c320a001db06ac4c0a0a000c9f82b98060909dcd71dd28b615000fc9ac8b40c030000d1ad86802010188df84b7c3c0f000fb9a99180a2300680047cf4160200021897aac020200218fad084160b0c6169909056c0d0003a8ad84406120008d8a49c406020001a8a59ac02020032c99fa28120b0031006bc440e0e000f6fac8ac0c09000b49ad85c0c03000c078b3440601004f9826d4c1206002617992940e07000c17733fc0237000c40ad8440e0e000987a120c060900ee513f50c26130001b7a59a8020b0003e7ad8580603006ed79ea381e050007d0ad84c0a0a0012d8ad84c1206003827a29ec14050003101bd5c020e0003d0ad85406020020e928d480a05023fbf35d2444011145c721cd90e2d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_60 : ∀ i : ℕ, i < 256 → A (8*(15360+i)+7) :=
  certified_block 15360 0x00231fad9081209005f50a89a41e0a05ef11a38b4fc090020e933d480a051abbe763b399e030062c967c78160b0c36809593d521a0032c9a2a28120b002dbf82bb80e070000a1b08380207030411aa8c49c090001c1b083c04010012c1b08141c01009190af85c4202000277833b40201000961b08280e07004e39ab9181e2d000469b08180a0b0089f932d481a0d002bd9ac92c1405000ea055cd406060188a9ab9085a1b003057af0045a0f006ed7a1a381e05000088b082c0202000100af89c020201286992b0c340d000119af0bc02010008473ad34040b000b09af8980a05151eb77c965d40305558175bf48421000187ac928020d0003a7ad90404050000d8b080406060005d8a996c02260068004dcf416020000c9b080c0403000900a69d40606000510af89406060002f73154c02090c219129514d223001db06ec4c0a0a0134d0ab81ca21201d4d9ac8648c050602f78536c960f000e116946c06130002e93ed2802050c6169939056c0d008ef8ad8cc321e023fbf3dd2444010011efa91840a1d09dcd729d28b6150031006fc440e0e0020e932d480a052046d10490aae31107ba18892da40f204e79519a64c150057c0aa9641e06002338a1a340e0e004f9830d4c12060b9fd885b0cf2160017579aaa80a05004b9f57cc81209000577a9974041d0002179aaa802050007577abf404130002c75f4a402090089f931d481a0d0020b738d380a05004640ad8e41e160000efaf88802010002819b29c0213018ff04bcf436120004c8af884060626c0d1299ce841711f9377d10dce3f00bc2969464221f000121af0a4020b00bf716348c220b000eb153cd806110002c060c9c0202000119af878020d0d68e98f8f986050001ff9ea680207025329aa868a21b001081ab1540a05000ea7ad10c0a01000f4f4550c061d0035c93f5240e07000191ae8b802110006b9af00c0629006591ac91424090001a0a899c0202008e4983ba81e050004698d344021f051e10a5914c60601b57f95ab846390003881cd6c02160020df92b0c0c0f06deb15fc78960f0002cf5d4ac020b016e4f3553c32051abbe762b399e030020e931d480a05000ea054cd4060609cf71989ecfc070e3710909cd4a0a004f982fd4c12060002e93dd2802050051000ad7c1212023fbf3cd2444010006b7ad10406090068004ccf4160200351f9f25c120300bad09fa4c2a0e00022f95ae80201000867a89980603013f418fb283609000f1faf8680e070000d8af86c0206000597af04c06210002ef4151c020b001c0780bb80a230006ffad0ec061b0020b737d380a05001b71833ac0a05011a21a59cc3c0f000cc1833ac06050005bf9ca840401000180aa95c02060000d1af8680201000fc9ae8b40c030002a76f4440207000898af85c0a0a001388a59dc0a0a0002f72f54c0209000dbf6f4440603009237a0a3c24030021b0a3a040e0e00248faf84c1c0700a8c9ae83c540309726f81b5ccc0900084738d34040b000b49af85c0c03000f6fae8ac0c090049e7af05c2a11000759ab938060300036fad8e40409000149ad0fc0207004b9f56cc81209000f81af06c0e15001db06dc4c0a0a0003e7af8580603151eb77b965d4030beba987ae8fa050001a8a79ac02020008d8a69c406020033df56cc80e070003d0af854060200117fa91740a1b0008b068c5c022e0003013553c020d00027084b9c020600028f793fc020505ef11a28b4fc09000d49793fc060101fae177bfc44110002488fb2c020200027f7f3cc02030002e93cd280205023fbf3bd24440101286991b0c340d00231fac9081209000171ab1440203000987a320c06090009a0a2a14060e0002598b35c02010124178b354320f00021899aac02020020b736d380a05001518a1a1c0a1e00031025d5c020e003d0fad8d41c07006ed7a0a381e050000a1af8380207000130ad8dc02020001c1af83c04010012c1af8141c010068004bcf416020001c8a49ec0206002bd9ab92c1405001677af06c1209000469af8180a0b0002e095adc0216001ce7a917c0e070006b8ac904060a0002089da6c020a00091156cb8022f000320af80c0a0a000088af82c02021abbe761b399e03001677af004360900bec9634842211000b09ae8980a05248169111b676690003a7ac904040501cb91a89186231000e196547c06090019e18d3440a050000d8af80406061145c729cd90e2d0089f92ed481a0d0000c9af80c0403000c078d3440601152be179955dc1100175799aa80a05039fd113d645c17204e794f9a64c1500021799aa80205002338a0a340e0e002059a51dc0e07018ff049cf436120007117ebcc04090a30e76302e4211008e4982ba81e050d68e98e8f98605002250ac8fc12060057c0a99641e0600ebb9a49b8362d001387a51dc0a0100b4f17340c2235001e6fa71a40e1526c0d1259ce84170020b735d380a05018d684dce43612000d97af0540e071fcf1f5b22e12130009cfa122c060300183895adc0a0a001b11af0341a0d0008294ccec04130001ff9da6802070025efab13412030033df55cc80e07000ee846d0406060000efae888020109dcd724d28b6150020e92ed480a050004c8ae88406060002ef3f51c020b0e37108f9cd4a0a01041f654742a15000b49a1214062700084736d34040b0002c75d4a40209 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_61 : ∀ i : ℕ, i < 256 → A (8*(15616+i)+7) :=
  certified_block 15616 0x0beba98aae8fa05002dbf84bb80e07014b59af0bc5a0f005f6970bec14730008998ab74042509726f84b5ccc09000277853b402010017579caa80a05018d6853ce436120089f937d481a0d0001a0aa99c020200041985ba8021d0013e8b08b40e0e008e11a4a1c2409000cb18b374061b000ea058cd406060002819d29c021300027087b9c020609c70753474be5f051e10a7914c6060006b7af10406090001ffa0a680207016e4f3b53c32050000d8b186c0206002e2182bc80e070012d9a91b40a1900c7a7ad13c36090012dfa91bc0a0d00079f6fc540411000d2f7ebe8060f0020b73dd380a0502e677a99587e150006ffaf0ec061b0602f78736c960f0000d1b18680201151eb77e965d403000d019132c0625000fc9b08b40c03000fa911d88060b00010fb108c020b00104fad14c0a0500218fb1084160b00da8f9aabc2c070002c063c9c0202023da1a886c9c4f0002e942d28020500a8c9b083c5403000b49b185c0c030b9fd887b0cf2160290b7a123c620700351fa125c12031bdc906ca85ce0e023fbf41d244401000777b18180e150026481fd5c0a4600680050cf416020003e7b18580603000149af0fc0207000759ad93806031abbe765b399e03000ab09da940606004f9835d4c12060003d0b1854060200641faf0e42613006f918b3741a0d00b0dfae8f836090021b0a5a040e0e000ab8b18340e0e000c9f87b98060904fe999d83d441b0005bf9ea84040100022f97ae802010e3710929cd4a0a005469b08782a15000240b181406120001a8a99ac0202000d2faf8d80a0f00190094b0c0a0a0008d8a89c40602000630af8d4061202feff992b4660d000140af8dc020a001729af0f40e07000321b1838060900310071c440e0e008e4985ba81e05000171ad14402030001b7a99a8020b0000a1b18380207003c8193b0812270001c1b183c04010012c1b18141c010002f73554c0209000130af8dc0202000961b18280e0700071181bcc0409001677b106c1209000f812d55c06150055f1a99a41c07002e49b104422110009e1a323406030003897b3fc0219002bd9ad92c1405000088b182c0202003827a69ec1405000100b089c0202001677b1004360900618fa89b81e0f001ce884b9c0a32000b09b08980a050002ef4551c020b0002e941d2802050016c7af0ec0e070000d8b18040606004f9834d4c12060003a7ae90404050000c9b180c0403023fbf40d244401001b71853ac0a05000510b08940606000cc1853ac060510f4c78924d56090493c78d30c8241002409b103c1e0f004a7faf8942421000a29a125406090002189baac020201d4d9ad8648c0500a0d75f4ac1e0f0008174fcf4040d01d43f82bb842090002c7614a402090026179d2940e07002dbf83bb80e070002cf79c08021100024891b2c0202000ee84bd04060609726f83b5ccc09016e4f3953c3205001149ab1740a0f000d97b10540e0700ccff992c42a150002c062c9c02020057c0ab9641e06001b11b10341a0d002059a71dc0e0701556864c8c320a0396f1a988cc4070021b107d880a0f0002e097adc02160033df59cc80e070000efb0888020100027086b9c02060002598d35c0201001387a71dc0a010025efad13412030c6169949056c0d0062c968c78160b000261a91a40215000cf9813cc06091abbe764b399e03151eb77d965d403001361b102c160b0017579baa80a050001e1a5204020b0002a77144402070002179baa80205000eb155cd8061100510016d7c121200027f813cc02030009cfa322c06030000a9b104402010a73c893a3cfa320006efb103c0a0500292794af80e23006591ad914240900028f7b3fc0205000cf9b10241209000d497b3fc060109dcd72cd28b6150001a0a999c0202023fbf3fd24440101fae179bfc441100082950cec0413037dd921d585a2d000fa903d88060b000c078f3440601001db06fc4c0a0a000fa902d88060b0007d9b101c0e07000ea056cd4060600055fb10240a050020214f4ec0a23001e9064c8c0a12043419a7154a20900027fb1024060300da8f99abc2c07002ba1b08581e09000401b10140a05000f1fb08680e0701e24fad0c4720300005fb1014020526c0d12c9ce8417000c9f86b980609000171b100c06030003298937c0217000047b100c0201000029b100402010008174ecf4040d09cf71999ecfc070020b73ad380a050000d1b08680201000c1194af8061f000fc9af8b40c030068004ecf41602000180ab95c0206000187ab16c0201000ab09ca940606008e4984ba81e0500025992b18020d00248fb084c1c070ba2798cab4fc1500022f96ae80201001469a4a080a05000b49b085c0c03001388a69dc0a0a000f6faf8ac0c090013a1b083c140f0005bf9da84040100422184ba8120900036fae8e40409000759ac93806030005f1af0cc06030003e7b0858060323b3a04aa1e42220007d0b084c0a0a0012d8b084c120600976746cdc1c5b0003102ad5c020e0003d0b085406020002c061c9c0202002a98ae87c1a2e0036e19d284121500280197ad80e07023fbf3ed2444010116c19ea6836090008d8a79c4060225d4e1073fde61b00a8c03ed241e1e0a6ac89a96d220e016e4f3753c3205000d2fae8d80a0f000eb154cd80611000d48ae8dc0a0a000cd1833b4060b009ad9a91942a07 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_62 : ∀ i : ℕ, i < 256 → A (8*(15872+i)+7) :=
  certified_block 15872 0x009237a4a3c2403000ea05bcd40606000088b382c0202000081b3818020900c431b108c46231a72296e97e1413000100b289c02020005bfa0a84040104fe999f83d441b002bd9af92c1405000b09b28980a050020e93cd480a050000d8b380406060d68e9938f9860500028984bc8020b0000c9b380c04030016c7b10ec0e07002e2184bc80e07000c1197af8061f00088f12d9404070003a7b090404050116c1a1a68360900022f99ae8020100afbf115941e0300419189b98120f003827a89ec14050021b11cd880a0f0002e946d2802050009e1a52340603000f6f51cf806210009a0a6a14060e00025995b18020d0020b741d380a050e3710949cd4a0a016e4f3f53c32050089f93bd481a0d151eb780965d403004f983ad4c1206023fbf45d244401001e9068c8c0a12000d97b30540e07002250b08fc1206050091a58690e0f02396f6349c4623001b11b30341a0d007a4fad8f82a3f006ed7a4a381e0500510023d7c1212013f4193b283609003089ac96c142308dd399f8dd340b000c9f89b9806090000efb28880201001fef52cf80a0f0057c0ad9641e0600afbf0f5941e03040299a0a3c841b000a29a32540609039fd129d645c1700081753cf4040d000870ad954061e0003088db6c02160396f1ab88cc4070025efaf1341203000489b2848061b00680053cf41602005027b10cc22110003d92f564021900aaffaf12432050002189daac020200088f0fd9404070000a9b30440201008e4987ba81e050006efb303c0a05001387a91dc0a01000339b300c0a0f0000d1b3024020d000cf9b3024120900009fb303c0203079a6994a74c44d0007577ebf404130002c7b302c0609000131b10dc020500afbf0d5941e0306a3981bd5c8a3600088f0ed940407012321015942a15006aa040d34161a0001e1a7204020b0007d9b301c0e0700071183bcc040900055fb30240a05000ea05acd406060c219133514d2230003013f53c020d0001a0ab99c0202000e196b47c06090002e945d28020500024893b2c020200088f0dd940407000f1fb28680e0700005fb30140205000ebfaf9080a1900bec9694842211000171b300c0603010ca1a323c361b000047b300c0201000029b3004020101e24faf0c472030002179daa802051abbe767b399e0300310073c440e0e0000d1b286802010c6169969056c0d043419a9154a209000898b285c0a0a000fc9b18b40c030beba98bae8fa0501d28193b184619000867ab9980603002fa97bc080e1500248fb284c1c07000fa919d88060b01d43f84bb8420900088f0bd9404070002598f35c0201000180ad95c020600afbf095941e03000187ad16c0201000f6fb18ac0c090020e93ad480a05001a08ae9340e0e0021b118d880a0f0033df5ccc80e070003e7b2858060300088f0ad9404070005f1b10cc060300027088b9c0206011a21a89cc3c0f000329b189c04130003d0b28540602017c91ae8f85a0f00081752cf4040d00afbf075941e0300bad0a2a4c2a0e00088f09d94040700b0dfaf8f83609000fa918d88060b00680052cf416020019e1913440a0509dcd732d28b615001e5f6ac780a19004f9838d4c12061145c735cd90e2d000c0791344060100afbf055941e0309cf719b9ecfc0700217fb10044623016e4f3d53c3205000630b08d406120d68e9928f986050001a8aa9ac020200088f07d94040700afbf035941e03009237a3a3c24030008d8a99c406020002e944d2802050005bf9fa8404010001c1b283c04010012c1b28141c01003d0fb08d41c07009ad9ab1942a07009190b185c4202000130b08dc0202008e11b08146c0900022f98ae80201002c378bb780e15000b379caa8061b039fd126d645c17030411ac8c49c0900088f04d940407000088b282c0202000ea059cd4060600328869c740e2a000100b189c020205ef11a58b4fc09000d497d3fc0601000119b10bc0201000b09b18980a0500088f01d94040700088f00d9404070000d8b280406060032c9a4a28120b003827a79ec14050000c9b280c0403013f4192b2836090003a7af9040405000dbf734440603000510b189406060002c064c9c020209dcd731d28b6150021b115d880a0f000191ad15c020b000a87b18280e230001c8a79ec02060035c9455240e07018aa189b843c0f008e4986ba81e05004f9837d4c120601d4d9ae8648c05006ed7a3a381e0526731103405ea2300022f9d2a4020d1abbe766b399e03006aa03ed34161a000900a89d40606000fa915d88060b002250af8fc120600422186ba81209005f01b08842c2105c5f78336c924900071182bcc04090021b114d880a0f26c0d1319ce84170020b73ed380a050033df5bcc80e070002189caac02020057c0ac9641e06001661ac9340c2f006419b106432190000efb18880201002edfb109c1a0d000208a0a6c020a0004c8b188406060002e943d2802050008473fd34040b00038827d6c0216000fa914d88060b000121b10a4020b000ee84dd0406060002f73754c0209000119b1878020d023fbf42d24440101286994b0c340d0083df933241e0300024892b2c0202000cd1853b4060b0003d92b56402190011f7a51dc063f09dcd730d28b615000eb157cd80611000ea7af10c0a010074c1ad004a21b0ab9a991a98f20b001081ad1540a0501d43f83bb84209 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem block_63 : ∀ i : ℕ, i < 256 → A (8*(16128+i)+7) :=
  certified_block 16128 0x000171b500c0603018d6859ce43612000047b500c0201000029b50040201000c1893b440612000ebfb19080a190001a0ad99c0202013f4195b283609023fbf49d2444010000d1b486802010279296dc744c1300088f1dd94040701e24fb10c4720301d82f84bc8422101df2fa325c4e13000fc9b38b40c0300310076c440e0e0020e940d480a050020b745d380a0500082958cec04130014ffac9780a37000257b30bc02170009cfa722c060300bf716b48c220b00a8c9b383c540300d439a0a942c0b0002cf7ec080211008e11a7a1c2409000f6fb38ac0c090035c94b5240e07000867ad99806030003e7b485806030571a15d4bc7e15151eb782965d4030012d8b484c120623b3a053a1e4222000187af16c02010003d0b485406020002ef4d51c020b0315c077c2c5a1200088f1cd9404070006f8b19040616000ab8b48340e0e0002c7674a402090015c7af0fc0a410002c068c9c0202017c91b08f85a0f0001ffa3a6802070002179faa8020500b0dfb18f8360903057955cec54151abbe76ab399e0300a0d7654ac1e0f0007392158402290133efa6a243c09008e4989ba81e05000eb15ccd8061100024895b2c0202000321b4838060900afbf1b5941e0300081756cf4040d000e07b388c0c15000140b28dc020a0000a1b4838020701cd5089b9c42160001c1b483c04010012c1b48141c010002e949d28020500088f1bd940407001469a8a080a05001299b18f40c1b009190b385c4202000ea05dcd40606000fa923d88060b000130b28dc0202008e11b28146c090555817bbf4842110f4c78d24d5609000088b482c0202000081b481802090008d8ab9c40602023fbf48d244401003057b30045a0f000100b389c0202001e906ac8c0a1209dcd738d28b61500da8f9dabc2c07000119b30bc02010000d8b48040606002bd9b092c1405001b71893ac0a050000c9b480c0403000cc1893ac06050002599135c020101241791354320f000ab0a0a94060600038830d6c0216000510b38940606010a87ad1743e1f0003a7b190404050004614b51c021d007f3fb085c3c410005bfa1a84040102a897ae888a21b04fe99a083d441b004a7fb2894242100bf37a2a682a150033df5fcc80e0705ef11a78b4fc0900618fab9b81e0f000191af15c020b00afbf195941e03003827a99ec14050019e1933440a0501d4d9b08648c050116c1a2a683609000f4f4f50c061d0032c9a6a28120b000c079334406010009a0a7a14060e002250b18fc12060d68e9948f986050020df97b0c0c0f0001c8a99ec020600022f9aae802010243015d4c44623014907b08e454150021b121d880a0f0002ef6dc7802110000efb38880201007c39b11042a07002edfb309c1a0d0004c8b38840606029bf896afc5a1e0062c96dc78160b0a6ac89e96d220e0057c0ae9641e06006ed7a5a381e05000121b30a4020b00190097b0c0a0a0002e948d2802050028019bad80e07000fa921d88060b01556869c8c320a0020e93ed480a05006aa043d34161a00088f18d940407000cf9853cc06090002f73d54c02090002c067c9c02021a72296f97e1413000c1892b44061200680055cf41602023fbf47d244401019ecf37554361b000ea7b110c0a01013f4194b28360900027f853cc02030315c076c2c5a1200afbf175941e030021b120d880a0f00084744d34040b001081af1540a05151eb781965d40326c0d1379ce8417000ea05ccd40606000e116f46c06130002189eaac0202116f5189285520d000c9f8ab98060900088f17d940407223fef51345e61b0002e878c2c0212002338a5a340e0e004f983cd4c1206002ba1b38581e090005a9b28a80615000ee851d0406060000d8b386c02060001a0ac99c0202001ccf7d40c0a0501a26197af8421900026894b2c020e00103faf13c0a1d007e9099ae41e1e00d4399fa942c0b02be48a0a446636000be195324061300028f7f3fc02050000d1b38680201000d497f3fc06010003882ed6c0216008e4988ba81e0500088f16d940407000fc9b28b40c0300010fb308c020b0003a8b3844061200218fb3084160b00248fb384c1c070012dfab1bc0a0d01286996b0c340d00079f72c540411000b49b385c0c03000867ac99806030083df953241e030013a1b383c140f00024894b2c02020002179eaa80205000180ae95c02060007577fbf404130001ffa2a6802070003e7b385806030002e947d2802050007d0b384c0a0a0012d8b384c120600088f15d9404070ab9a993a98f20b0003d0b385406020c6169979056c0d03057953cec54150133efa5a243c09000759af93806030020b742d380a050021b11ed880a0f023fbf46d244401011a21a99cc3c0f00b0dfb08f836090279296bc744c130155678939c360900084743d34040b002b08ac98c121200081754cf4040d032031ad0bca21b0beba98cae8fa05004f983bd4c120600bf716948c220b00088f14d94040700680054cf4160200351fa325c1203000eb15acd80611000140b18dc020a000551a99d40417001729b10f40e0700afbf135941e0300117fad1740a1b0001c1b383c04010012c1b38141c010002c7654a4020901556868c8c320a000961b38280e07000277873b402010008d8aa9c40602000130b18dc0202008e11b18146c0900041987ba8021d000ab09fa940606 (by decide +kernel)

theorem finite_check (n : ℕ) (h7 : n%8=7) (hn : n < 131072) : A n := by
  let i := n/8%256
  have hi : i < 256 := Nat.mod_lt _ (by decide)
  have hh : n/8/256 < 64 := by omega
  have he : n = 8*(256*(n/8/256)+i)+7 := by dsimp [i]; omega
  rw [he]
  interval_cases n/8/256
  · exact block_0 i hi
  · exact block_1 i hi
  · exact block_2 i hi
  · exact block_3 i hi
  · exact block_4 i hi
  · exact block_5 i hi
  · exact block_6 i hi
  · exact block_7 i hi
  · exact block_8 i hi
  · exact block_9 i hi
  · exact block_10 i hi
  · exact block_11 i hi
  · exact block_12 i hi
  · exact block_13 i hi
  · exact block_14 i hi
  · exact block_15 i hi
  · exact block_16 i hi
  · exact block_17 i hi
  · exact block_18 i hi
  · exact block_19 i hi
  · exact block_20 i hi
  · exact block_21 i hi
  · exact block_22 i hi
  · exact block_23 i hi
  · exact block_24 i hi
  · exact block_25 i hi
  · exact block_26 i hi
  · exact block_27 i hi
  · exact block_28 i hi
  · exact block_29 i hi
  · exact block_30 i hi
  · exact block_31 i hi
  · exact block_32 i hi
  · exact block_33 i hi
  · exact block_34 i hi
  · exact block_35 i hi
  · exact block_36 i hi
  · exact block_37 i hi
  · exact block_38 i hi
  · exact block_39 i hi
  · exact block_40 i hi
  · exact block_41 i hi
  · exact block_42 i hi
  · exact block_43 i hi
  · exact block_44 i hi
  · exact block_45 i hi
  · exact block_46 i hi
  · exact block_47 i hi
  · exact block_48 i hi
  · exact block_49 i hi
  · exact block_50 i hi
  · exact block_51 i hi
  · exact block_52 i hi
  · exact block_53 i hi
  · exact block_54 i hi
  · exact block_55 i hi
  · exact block_56 i hi
  · exact block_57 i hi
  · exact block_58 i hi
  · exact block_59 i hi
  · exact block_60 i hi
  · exact block_61 i hi
  · exact block_62 i hi
  · exact block_63 i hi

open OldForms

/-- The residual prime circle problem. Only five classes modulo 264 occur. -/
def H1 : Prop :=
  ∀ n : ℕ, 131072 ≤ n → n.Prime → n%264 ∈ ([95,167,215,239,263] : List ℕ) →
    (¬ ∃ r : ℤ, (n:ℤ) ∣ r^2+46 ∧
      jacobiSym (2+r) n = (if n%16=15 then 1 else -1) ∧
      jacobiSym (2-r) n = (if n%16=15 then 1 else -1)) →
    (∀ D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ),
      ∀ a b : ℕ, n ≠ b^2+D*a^2) →
    (¬ ∃ y d z w : ℕ, 0 < y ∧ d ∣ 420*y^3 ∧
      IsSquare (Nat.dist d (420*y^3/d*z)) ∧
      n=y^2+z^2+w^2+Nat.dist d (420*y^3/d*z)) →
    ∃ y d m t w : ℕ, 0 < y ∧ y ≤ n.sqrt ∧ d ∣ 420*y^3 ∧
      2 ≤ m ∧ m ≤ n.sqrt.sqrt ∧ m ≤ t ∧ m*t ≤ n.sqrt ∧ w ≤ n.sqrt ∧
      ∃ e : ℤ, (e=1 ∨ e= -1) ∧
        let Q : ℤ := ((420*y^3/d:ℕ):ℤ)
        IsSquare (e*(Q*t-(d:ℤ)*m)) ∧
        (2*(m:ℤ)^2*t+e*Q)^2+(2*(m:ℤ)*w)^2 =
          Q^2+4*(m:ℤ)^2*((n:ℤ)-y^2+e*d*m)

/-- The residual squarefree composite circle problem. The two prime
obstructions need not be at the same prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 131072 ≤ n → Squarefree n → ¬ n.Prime → n%8=7 →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ IsSquare (-3 : ZMod p)) →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ IsSquare (-22 : ZMod q)) →
    (¬ ∃ r : ℤ, (n:ℤ) ∣ r^2+46 ∧
      jacobiSym (2+r) n = (if n%16=15 then 1 else -1) ∧
      jacobiSym (2-r) n = (if n%16=15 then 1 else -1)) →
    (∀ D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ),
      ∀ a b : ℕ, n ≠ b^2+D*a^2) →
    (¬ ∃ y d z w : ℕ, 0 < y ∧ d ∣ 420*y^3 ∧
      IsSquare (Nat.dist d (420*y^3/d*z)) ∧
      n=y^2+z^2+w^2+Nat.dist d (420*y^3/d*z)) →
    ∃ y d m t w : ℕ, 0 < y ∧ y ≤ n.sqrt ∧ d ∣ 420*y^3 ∧
      2 ≤ m ∧ m ≤ n.sqrt.sqrt ∧ m ≤ t ∧ m*t ≤ n.sqrt ∧ w ≤ n.sqrt ∧
      ∃ e : ℤ, (e=1 ∨ e= -1) ∧
        let Q : ℤ := ((420*y^3/d:ℕ):ℤ)
        IsSquare (e*(Q*t-(d:ℤ)*m)) ∧
        (2*(m:ℤ)^2*t+e*Q)^2+(2*(m:ℤ)*w)^2 =
          Q^2+4*(m:ℤ)^2*((n:ℤ)-y^2+e*d*m)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L165-L188 (via LTS Wiki)
-- First discharge the finite range, the Jacobi criterion, the catalogue,
-- and all witnesses having a unit cofactor. Use the earlier local tests
-- to split the remaining circle problem.
theorem squarefree_case (h₁ : H1) (h₂ : H2) (n : ℕ) (hs : Squarefree n)
    (hn : n%8=7) : A n := by
  by_cases ht : n < 131072
  · exact finite_check n hn ht
  have hl : 131072 ≤ n := le_of_not_gt ht
  by_cases h46 : ∃ r : ℤ, (n:ℤ) ∣ r^2+46 ∧
      jacobiSym (2+r) n = (if n%16=15 then 1 else -1) ∧
      jacobiSym (2-r) n = (if n%16=15 then 1 else -1)
  · obtain ⟨r,hr,hp,hm⟩ := h46
    exact from46 hs hn r hr hp hm
  by_cases h3 : IsSquare (-3 : ZMod n)
  · exact OldForms.from_root n 3 hn (Or.inl rfl) (by simpa using h3)
  by_cases h22 : IsSquare (-22 : ZMod n)
  · exact OldForms.from_root n 22 hn (Or.inr rfl) (by simpa using h22)
  by_cases hcat : ∀ D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ),
      ∀ a b : ℕ, n ≠ b^2+D*a^2
  swap
  · push Not at hcat
    obtain ⟨d,hd,a,b,rfl⟩ := hcat
    exact OldForms.catalogue_ray d a b hd
  by_cases heasy : ∃ y d z w : ℕ, 0 < y ∧ d ∣ 420*y^3 ∧
      IsSquare (Nat.dist d (420*y^3/d*z)) ∧
      n=y^2+z^2+w^2+Nat.dist d (420*y^3/d*z)
  · obtain ⟨y,d,z,w,hy,hd,hq,he⟩ := heasy
    exact one_cofactor n y d z w hy hd hq he
  apply (circle_iff hn heasy).mpr
  by_cases hp : n.Prime
  · obtain ⟨hn3,hn11⟩ := OldForms.prime_classes hp hn h3 h22
    have table : ∀ r : Fin 264, r.val%8=7 → r.val%3=2 →
        r.val%11 ∈ ([2,6,7,8,10] : List ℕ) →
        r.val ∈ ([95,167,215,239,263] : List ℕ) := by decide +kernel
    refine h₁ n hl hp ?_ h46 hcat heasy
    apply table ⟨n%264, Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd n (by decide : 8 ∣ 264)] using hn
    · simpa only [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 264)] using hn3
    · simpa only [Nat.mod_mod_of_dvd n (by decide : 11 ∣ 264)] using hn11
  · refine h₂ n hl hs hp hn ?_ ?_ h46 hcat heasy
    · by_contra! h
      apply h3
      simpa using OldForms.combine_roots (-3) n hs (by simpa using h)
    · by_contra! h
      apply h22
      simpa using OldForms.combine_roots (-22) n hs (by simpa using h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/OeisA280831.conjecture.R1.H2.R1.lean#L190-L212 (via LTS Wiki)
theorem main : H1 → H2 → OMA.R_OeisA280831_conjecture_R1.H2 := by
  intro h₁ h₂ n h7
  obtain ⟨m,s,hm,hs⟩ := Nat.sq_mul_squarefree n
  have odd : s%2=1 := by
    by_contra h
    have he : s=2*(s/2) := by omega
    have h4 : n=4*((s/2)^2*m) := calc
      n = s^2*m := hm.symm
      _ = (2*(s/2))^2*m := by rw [← he]
      _ = _ := by ring
    omega
  have hsq : s^2%8=1 := by
    have : s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 := by omega
    rcases this with h|h|h|h <;> simp [Nat.pow_mod,h]
  have h7m : m%8=7 := by
    rw [← hm, Nat.mul_mod, hsq, one_mul, Nat.mod_mod] at h7
    exact h7
  obtain ⟨x,y,z,w,hsum,r,hr⟩ := squarefree_case h₁ h₂ m hs h7m
  refine ⟨s*x,s*y,s*z,s*w,?_,s^2*r,?_⟩
  · rw [← hm,hsum]; ring
  · calc
      (s*x)^4 + 1680*(s*y)^3*(s*z) = s^4*(x^4+1680*y^3*z) := by ring
      _ = _ := by rw [hr]; ring

end OMA.R_OeisA280831_conjecture_R1_H2_R3
