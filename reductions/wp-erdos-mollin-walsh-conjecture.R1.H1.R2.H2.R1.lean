import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2

-- Reduction wp-erdos-mollin-walsh-conjecture.R1.H1.R2.H2.R1 of step wp-erdos-mollin-walsh-conjecture.R1.H1.R2.H2
-- Credit: @Ethant35

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1

-- Author: Ethan
/-!
For squarefree d congruent to 7 modulo 8, an odd prime p dividing the
abscissa of a positive Pell point exactly once can be certified on the
fundamental point by ruling out a finite set of roots. The prime indices
to test are just the odd prime divisors of the integer part of (p+1)/4.
Frobenius treats both the split and the inert cases.

The prime-radicand branch reduces to norm two. The composite branch also
allows the square centers that the original step deliberately omits.
The theorem converse proves that the two new obligations together are
equivalent to the original one.

The three explicit exclusions below, with 209991 in the parent reduction,
cover the entries congruent to 7 modulo 8 in the table of A. Reinhart,
https://imsc.uni-graz.at/reinhart/mordell.pdf, Section 3. The quadratic
integer chains are certificates. Their correctness requires no assumption
on a continued fraction computation or on the minimality of a large unit.
The same chain gives a Lean proof of the Mordell counterexample.

The fundamental-point arguments use the parent reduction by @William7743.
Source https://github.com/lefttosolve2/open-math-agents/pull/148999
-/

open OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2 hiding H1 H2 main
open OMA.S_wp_erdos_mollin_walsh_conjecture

/-- Evaluate an integral binary quadratic form on a congruence lattice. -/
theorem form_div {D n P x y : ℤ} (lat : n ∣ x - P*y) (C E w : ℤ)
    (h₀ : n^2*w ∣ C*(P^2+D)+2*E*P) (h₁ : n^2*w ∣ 2*n*(C*P+E)) (h₂ : w ∣ C) :
    n^2*w ∣ C*(x^2+D*y^2)+2*E*x*y := by
  obtain ⟨z, hz⟩ := lat
  rw [show x = P*y + n*z by linear_combination hz,
    show C*((P*y+n*z)^2+D*y^2)+2*E*(P*y+n*z)*y =
      (C*(P^2+D)+2*E*P)*y^2 + (2*n*(C*P+E))*(y*z) + (n^2*C)*z^2 by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h₀ _) (dvd_mul_of_dvd_left h₁ _))
    (dvd_mul_of_dvd_left (mul_dvd_mul_left _ h₂) _)

theorem form_residue {D M n x y X Y : ℤ} (hx : x ≡ X [ZMOD M]) (hy : y ≡ Y [ZMOD M])
    {i : ℤ} (hi : i*n^2 ≡ 1 [ZMOD M]) {C E u U : ℤ}
    (hu : C*(x^2+D*y^2)+2*E*x*y = n^2*u)
    (hc : C*(X^2+D*Y^2)+2*E*X*Y ≡ n^2*U [ZMOD M]) :
    u ≡ U [ZMOD M] := by
  have hf := (((hx.pow 2).add ((hy.pow 2).mul_left D)).mul_left C).add
    ((hx.mul_left (2*E)).mul hy)
  rw [hu] at hf
  have h := (hf.trans hc).mul_left i
  rw [← mul_assoc, ← mul_assoc] at h
  simpa only [one_mul] using ((hi.mul_right u).symm.trans h).trans (hi.mul_right U)

/- A certificate step squares a quadratic integer of norm n and multiplies by
(A+B√D)/n². The lattice condition proves integrality even at nonunit steps.
The two final coordinates are tracked only modulo M. -/
set_option maxHeartbeats 800000 in
theorem quad_step {D M n P X Y : ℤ} (A B m Q U V i : ℤ)
    (s : ∃ x y : ℤ, x^2-D*y^2=n ∧ n ∣ x-P*y ∧ x ≡ X [ZMOD M] ∧ y ≡ Y [ZMOD M])
    (checks : n ≠ 0 ∧ A^2-D*B^2=n^2*m ∧
      n^2*1 ∣ A*(P^2+D)+2*(D*B)*P ∧ n^2*1 ∣ 2*n*(A*P+D*B) ∧
      n^2*1 ∣ B*(P^2+D)+2*A*P ∧ n^2*1 ∣ 2*n*(B*P+A) ∧
      n^2*m ∣ (A-Q*B)*(P^2+D)+2*(D*B-Q*A)*P ∧
      n^2*m ∣ 2*n*((A-Q*B)*P+(D*B-Q*A)) ∧ m ∣ A-Q*B ∧
      i*n^2 ≡ 1 [ZMOD M] ∧
      A*(X^2+D*Y^2)+2*(D*B)*X*Y ≡ n^2*U [ZMOD M] ∧
      B*(X^2+D*Y^2)+2*A*X*Y ≡ n^2*V [ZMOD M]) :
    ∃ u v : ℤ, u^2-D*v^2=m ∧ m ∣ u-Q*v ∧ u ≡ U [ZMOD M] ∧ v ≡ V [ZMOD M] := by
  obtain ⟨x,y,hn,hl,hx,hy⟩ := s
  obtain ⟨hn0,hm,a₀,a₁,b₀,b₁,c₀,c₁,c₂,hi,hU,hV⟩ := checks
  have f := form_div (D := D) hl A (D*B) 1 a₀ a₁ (one_dvd _)
  have g := form_div (D := D) hl B A 1 b₀ b₁ (one_dvd _)
  simp only [mul_one] at f g
  obtain ⟨u,hu⟩ := f
  obtain ⟨v,hv⟩ := g
  refine ⟨u,v,?_,?_,form_residue hx hy hi hu hU,form_residue hx hy hi hv hV⟩
  · apply mul_left_cancel₀ (show n^4 ≠ 0 from pow_ne_zero _ hn0)
    calc
      _ = (n^2*u)^2-D*(n^2*v)^2 := by ring
      _ = (A^2-D*B^2)*(x^2-D*y^2)^2 := by rw [← hu, ← hv]; ring
      _ = _ := by rw [hn, hm]; ring
  · apply (mul_dvd_mul_iff_left (show n^2 ≠ 0 from pow_ne_zero _ hn0)).mp
    have h := form_div (D := D) hl (A-Q*B) (D*B-Q*A) m c₀ c₁ c₂
    rwa [show n^2*(u-Q*v)=(A-Q*B)*(x^2+D*y^2)+2*(D*B-Q*A)*x*y by
      linear_combination -hu + Q*hv]

theorem quad_start (D M : ℤ) :
    ∃ x y : ℤ, x^2-D*y^2=1 ∧ (1:ℤ) ∣ x-0*y ∧ x ≡ 1 [ZMOD M] ∧ y ≡ 0 [ZMOD M] :=
  ⟨1,0,by simp,one_dvd _,.refl _,.refl _⟩

theorem quad_finish {D M P X Y : ℤ}
    (s : ∃ x y : ℤ, x^2-D*y^2=1 ∧ (1:ℤ) ∣ x-P*y ∧ x ≡ X [ZMOD M] ∧ y ≡ Y [ZMOD M]) :
    ∃ b : Pell.Solution₁ D, b.x ≡ X [ZMOD M] ∧ b.y ≡ Y [ZMOD M] := by
  obtain ⟨x,y,h,_,hx,hy⟩ := s
  exact ⟨Pell.Solution₁.mk x y h, hx, hy⟩

set_option maxHeartbeats 1000000 in
theorem unit39028039587479 :
    ∃ b : Pell.Solution₁ (39028039587479:ℤ),
      b.x ≡ 1501276507618782316534332343320 [ZMOD 3046375748083656960688140568975] ∧
      b.y ≡ 1995185656892390791204272411234 [ZMOD 3046375748083656960688140568975] := by
  have s0 := quad_start 39028039587479 3046375748083656960688140568975
  have s1 := quad_step 1755475159 281 (-854038) 6143907
    1755475159 281 1 s0 (by decide +kernel)
  have s2 := quad_step 6894514862 1032 8183017 3524878
    112739252353029096 18046242209 31932594758713017995460941729 s1 (by decide +kernel)
  have s3 := quad_step (-32022216259) 6134 (-6616387) 6179716
    2391010766134109891287923977707 382730579717415289446922 1905717582500956948627394531784 s2 (by decide +kernel)
  have s4 := quad_step 9520650511 2469 (-3364142) 5946231
    67580945955165426901662131697 1826907587692008500956303048487 2852389203446390615752696807854 s3 (by decide +kernel)
  have s5 := quad_step 3765259971096 602710 (-10374431) 6050197
    166459515541437794637460006095 148526237829960978928352346692 1284032390949973146823093880534 s4 (by decide +kernel)
  have s6 := quad_step 1196859686854 191639 (-7910563) 5973692
    230246910069845446940683879689 574627735112960784279765391264 2217877597986654217070841536866 s5 (by decide +kernel)
  have s7 := quad_step 964570647540 154397 466681 6085459
    238897774986434968865346398284 156803502561425030535867618760 2637548504205528079424016230554 s6 (by decide +kernel)
  have s8 := quad_step 90666497420 14513 221609 6208369
    19601521049456796337161958830 561605496209466724791064090923 120210849979810699189586171316 s7 (by decide +kernel)
  have s9 := quad_step 2569965940 411 245761 6187781
    2024766964161705246492372070010 2330529571842214547618770314596 1987977613839886614468644402996 s8 (by decide +kernel)
  have s10 := quad_step 12895857105 2066 (-4676219) 2378292
    2230025895280440779422067302425 2240651264154788192780719553519 355279141642035243398705013506 s9 (by decide +kernel)
  have s11 := quad_step 6990806160527 1119023 (-1246342) 5917163
    1774978507178866487048144439633 71779727604295834629038109717 371200705820032099458854144291 s10 (by decide +kernel)
  have s12 := quad_step 34669035046 5526 6537658 4934565
    1783398918423634837607500343047 1156741198844325362499145864888 397009215866335274483045547309 s11 (by decide +kernel)
  have s13 := quad_step 19262193080992 3083310 6874801 2368887
    624277010903135111384924728950 1116543562864896081950607120616 486616262414862119479258286609 s12 (by decide +kernel)
  have s14 := quad_step 501898551142 80335 558989 6227614
    1304781617252293226766195245458 110721723710626706829495625840 1613039800912642742209148053776 s13 (by decide +kernel)
  have s15 := quad_step 91224684542 14605 (-9514291) 5954933
    1498018330877772604527340365178 1202878743831773004756257412475 318824169289430038013864368031 s14 (by decide +kernel)
  have s16 := quad_step 1411529411489 225946 (-313603) 5947637
    2602678486601187904836992426846 2410670213482952573486216303219 2792639587736032172563877398946 s15 (by decide +kernel)
  have s17 := quad_step 5534482051 900 (-9987311) 5694447
    1693138635849143059565447386740 2055990590649705380692703970447 1503657648394939701540937521164 s16 (by decide +kernel)
  have s18 := quad_step 97600971633890 15623049 (-9737699) 3490458
    1033919328420111104520664921175 158434893510798776227164830834 1582382474484584436853399918856 s17 (by decide +kernel)
  have s19 := quad_step 39028029849780 6247241 1 6247242
    1501276507618782316534332343320 1995185656892390791204272411234 46121749426244679830958406501 s18 (by decide +kernel)
  exact quad_finish s19

set_option maxHeartbeats 1000000 in
theorem unit117477414815 :
    ∃ b : Pell.Solution₁ (117477414815:ℤ),
      b.x ≡ 9 [ZMOD 16] ∧
      b.y ≡ 12 [ZMOD 16] := by
  have s0 := quad_start 117477414815 16
  have s1 := quad_step 1427379078546 4164493 (-656819) 341424
    2 13 1 s0 (by decide +kernel)
  have s2 := quad_step 18971868009 55340 360121 308406
    11 8 9 s1 (by decide +kernel)
  have s3 := quad_step 1610022449 4678 164501 315158
    9 6 1 s2 (by decide +kernel)
  have s4 := quad_step 748623380 2173 211265 280150
    8 1 9 s3 (by decide +kernel)
  have s5 := quad_step 23173679925 67610 381085 335005
    11 6 1 s4 (by decide +kernel)
  have s6 := quad_step 14568121565 42500 251921 281933
    9 8 9 s5 (by decide +kernel)
  have s7 := quad_step 22237267452 64879 2929 341871
    12 15 1 s6 (by decide +kernel)
  have s8 := quad_step 7550650 21 606685 330665
    14 11 1 s7 (by decide +kernel)
  have s9 := quad_step 355810248770 1038105 (-31571) 320652
    2 3 9 s8 (by decide +kernel)
  have s10 := quad_step 1589630971 4638 (-135659) 335399
    9 14 9 s9 (by decide +kernel)
  have s11 := quad_step 318071829 928 1 342749
    9 12 9 s10 (by decide +kernel)
  exact quad_finish s11

theorem split_norm {d : ℤ} {K : Type} [Field K] (a : Pell.Solution₁ d) (r : K)
    (hr : r^2 = (d : K)) :
    ((a.x:K) + r*a.y) * ((a.x:K) - r*a.y) = 1 := by
  have h := congrArg (fun z : ℤ => (z : K)) a.prop
  push_cast at h
  rw [← hr] at h
  linear_combination h

theorem split_power {d : ℤ} {K : Type} [Field K] (a : Pell.Solution₁ d) (k : ℕ)
    (r : K) (hr : r^2 = (d : K)) :
    ((a^k).x:K) + r*(a^k).y = ((a.x:K) + r*a.y)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, pow_succ, ← ih]
    push_cast
    rw [← hr]
    ring

/-- A split auxiliary prime can rule out a divisor q of the unknown unit index.
The test works equally well with a negative unit. -/
theorem index_test {d : ℤ} {a b : Pell.Solution₁ d} {k : ℕ} (hb : b = a^k ∨ b = -(a^k))
    (q p t : ℕ) [Fact p.Prime] (r : ZMod p) (hr : r^2 = (d : ZMod p))
    (hp : p-1=q*t) (ht : Even t)
    (hu : ((b.x:ZMod p)+r*b.y)^t ≠ 1) : ¬ q ∣ k := by
  rintro ⟨j, rfl⟩
  have hn : (a.x:ZMod p)+r*a.y ≠ 0 :=
    left_ne_zero_of_mul_eq_one (split_norm a r hr)
  have he : (((a^(q*j)).x:ZMod p)+r*(a^(q*j)).y)^t = 1 := by
    rw [split_power a _ r hr, ← pow_mul, mul_right_comm, ← hp, pow_mul,
      ZMod.pow_card_sub_one_eq_one hn, one_pow]
  apply hu
  rcases hb with rfl | rfl
  · exact he
  · rw [Pell.Solution₁.x_neg, Pell.Solution₁.y_neg, Int.cast_neg, Int.cast_neg,
      mul_neg, ← neg_add, ht.neg_pow]
    exact he

-- The fourth roots of unity descend along a power coprime to m.
theorem trace_descent {d : ℤ} {K : Type} [Field K] {a b : Pell.Solution₁ d} {k : ℕ} (hb : b = a^k ∨ b = -(a^k))
    (m : ℕ) (r : K) (hr : r^2 = (d : K))
    (hp : ((a.x:K)+r*a.y)^(4*m)=1) (h2 : (2:K) ≠ 0) (hcop : m.Coprime k)
    (hx : (b.x:K) = 0) : (a.x:K) = 0 := by
  let u : K := a.x + r*a.y
  have hn : u ≠ 0 := left_ne_zero_of_mul_eq_one (split_norm a r hr)
  have hxk : ((a^k).x:K) = 0 := by
    rcases hb with rfl | rfl
    · exact hx
    · simpa only [Pell.Solution₁.x_neg, Int.cast_neg, neg_eq_zero] using hx
  have hu : (u^k)^2 = -1 := by
    have h := split_norm (a^k) r hr
    unfold u
    rw [← split_power a k r hr, hxk, zero_add]
    rw [hxk, zero_add, zero_sub, mul_neg] at h
    rw [sq, ← neg_eq_iff_eq_neg]
    exact h
  have h4 : u^4=1 := by
    have hm : (u^4)^m=1 := by rw [← pow_mul]; exact hp
    have hk : (u^4)^k=1 := by
      rw [← pow_mul, mul_comm, pow_mul, show (4:ℕ)=2*2 by decide, pow_mul, hu]
      ring
    have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hk)
    rw [hcop.gcd_eq_one, orderOf_dvd_iff_pow_eq_one, pow_one] at ho
    exact ho
  have hu2 : u^2 = -1 := by
    have hne : u^2 ≠ 1 := by
      intro he
      rw [← pow_mul, mul_comm, pow_mul, he, one_pow] at hu
      exact h2 (by linear_combination hu)
    have hprod : (u^2-1)*(u^2+1) = 0 := by linear_combination h4
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))
  apply (mul_eq_zero.mp (show (2:K)* (a.x:K)=0 from ?_)).resolve_left h2
  apply (mul_eq_zero.mp (show u * (2 * (a.x:K)) = 0 from ?_)).resolve_left hn
  unfold u at *
  linear_combination hu2 + split_norm a r hr

/-- Suppose p=4m+1 splits, and the unit index is coprime to m.
A zero first coordinate modulo p then descends to the base unit. -/
theorem descend_zero {d : ℤ} {a b : Pell.Solution₁ d} {k : ℕ} (hb : b = a^k ∨ b = -(a^k))
    (p m : ℕ) [Fact p.Prime] (r : ZMod p) (hr : r^2 = (d : ZMod p))
    (hp : p-1=4*m) (h2 : (2:ZMod p) ≠ 0) (hcop : m.Coprime k)
    (hx : (p:ℤ) ∣ b.x) : (p:ℤ) ∣ a.x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx ⊢
  apply trace_descent hb m r hr _ h2 hcop hx
  rw [← hp]
  exact ZMod.pow_card_sub_one_eq_one (left_ne_zero_of_mul_eq_one (split_norm a r hr))

theorem prime39028039587479 : Nat.Prime 39028039587479 := by
  apply lucas_primality _ (↑(13:ℕ))
  · norm_num
    reduce_mod_char
  intro q hq h
  rw [show 39028039587479-1 = 2*421*3187*3617*4021 by decide] at h
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 421),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3187),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3617),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4021)] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> norm_num <;> reduce_mod_char <;> decide

theorem prime3122243166998321 : Nat.Prime 3122243166998321 := by
  apply lucas_primality _ (↑(3:ℕ))
  · norm_num
    reduce_mod_char
  intro q hq h
  rw [show 3122243166998321-1 = 2*2*2*2*5*39028039587479 by decide] at h
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq prime39028039587479, or_self] at h
  rcases h with (rfl | rfl) | rfl <;> norm_num <;> reduce_mod_char <;> decide

theorem signed_power {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (b : Pell.Solution₁ d) :
    ∃ (c : Pell.Solution₁ d) (k : ℕ), c.x = a.x ∧ (c.y = a.y ∨ c.y = -a.y) ∧
      (b = c^k ∨ b = -(c^k)) := by
  obtain ⟨n, hn⟩ := ha.eq_zpow_or_neg_zpow b
  cases n with
  | ofNat n => exact ⟨a, n, rfl, .inl rfl, by simpa using hn⟩
  | negSucc n =>
    exact ⟨a⁻¹, n+1, Pell.Solution₁.x_inv _, .inr (Pell.Solution₁.y_inv _),
      by simpa only [zpow_negSucc, inv_pow] using hn⟩

theorem ramified_power {p : ℕ} (a : Pell.Solution₁ (p:ℤ)) (n : ℕ) :
    ((a^n).y:ZMod p) * a.x = (n:ZMod p) * (a^n).x * a.y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Pell.Solution₁.y_mul, Pell.Solution₁.x_mul]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero]
    linear_combination (a.x:ZMod p) * ih

theorem ramified_descent {p : ℕ} [Fact p.Prime] {a b : Pell.Solution₁ (p:ℤ)}
    {k : ℕ} (hb : b = a^k ∨ b = -(a^k)) (hn : ¬p ∣ k)
    (hy : (p:ℤ) ∣ b.y) : (p:ℤ) ∣ a.y := by
  have hz : ((a^k).y:ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases hb with rfl | rfl
    · exact hy
    · simpa only [Pell.Solution₁.y_neg, dvd_neg] using hy
  have hx : ((a^k).x:ZMod p) ≠ 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (a^k).prop
    push_cast at h
    intro he
    simp [he, hz] at h
  have hk : (k:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  have h := ramified_power a k
  rw [hz, zero_mul] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hk hx)

/-- The large prime case in A. Reinhart, A counterexample to the Pellian Equation
Conjecture of Mordell, https://imsc.uni-graz.at/reinhart/mordell.pdf.
An independent certificate for the divisibility of the fundamental ordinate
uses 80d+1 as auxiliary prime to avoid proving that the supplied unit is minimal. -/
theorem mordell_ordinate {a : Pell.Solution₁ (39028039587479:ℤ)} (ha : Pell.IsFundamental a) :
    (39028039587479:ℤ) ∣ a.y := by
  let : Fact (Nat.Prime 39028039587479) := ⟨prime39028039587479⟩
  let : Fact (Nat.Prime 3122243166998321) := ⟨prime3122243166998321⟩
  obtain ⟨b,hx,hy⟩ := unit39028039587479
  obtain ⟨c,k,_,hcy,hb⟩ := signed_power ha b
  have hnd : ¬39028039587479 ∣ k := by
    apply index_test hb 39028039587479 3122243166998321 80 940783923394310
      (by decide) (by decide) (by exact ⟨40, rfl⟩)
    have u := (ZMod.intCast_eq_intCast_iff _ _ 3122243166998321).mpr
      (hx.of_dvd (by decide))
    have v := (ZMod.intCast_eq_intCast_iff _ _ 3122243166998321).mpr
      (hy.of_dvd (by decide))
    rw [u,v]
    decide +kernel
  have hdy : (39028039587479:ℤ) ∣ b.y :=
    (hy.of_dvd (by decide : (39028039587479:ℤ) ∣ _)).dvd_iff.mpr (by decide)
  have h := ramified_descent (p := 39028039587479) hb hnd hdy
  rcases hcy with he | he
  · rwa [he] at h
  · rwa [he, dvd_neg] at h

theorem mordell_example :
    Nat.Prime 39028039587479 ∧ 39028039587479 % 4 = 3 ∧
    ∃ a : Pell.Solution₁ (39028039587479:ℤ), Pell.IsFundamental a ∧
      (39028039587479:ℤ) ∣ a.y := by
  obtain ⟨a,ha⟩ := exists_fundamental_of_mod_eight (d := 39028039587479) (by decide)
  exact ⟨prime39028039587479, by decide, a, ha, mordell_ordinate ha⟩

theorem simple_factor {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (p : ℕ) (hp : p.Prime) (hx : (p:ℤ) ∣ a.x)
    (b : Pell.Solution₁ d) (hx₂ : ¬(p:ℤ)^2 ∣ b.x) (hy₂ : ¬(p:ℤ)^2 ∣ b.y) :
    ¬ Powerful a.x.toNat := by
  intro hf
  have h0 := ha.x_pos
  have hxn : p ∣ a.x.toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg h0.le]
    exact hx
  have h2 := hf p (Nat.mem_primeFactors.mpr ⟨hp,hxn,by omega⟩)
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg h0.le, Nat.cast_pow] at h2
  exact (dvd_coord_of_fundamental ha h2 b).elim hx₂ hy₂

/-- At Reinhart's prime, 5 divides the fundamental abscissa exactly once. -/
theorem obstruction39028039587479 {a : Pell.Solution₁ (39028039587479:ℤ)}
    (ha : Pell.IsFundamental a) : ¬Powerful a.x.toNat := by
  obtain ⟨b,hx,hy⟩ := unit39028039587479
  obtain ⟨c,k,hcx,_,hb⟩ := signed_power ha b
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf : (5:ℤ) ∣ a.x := by
    rw [← hcx]
    exact descend_zero hb 5 1 2 (by decide) (by decide) (by decide)
      (Nat.coprime_one_left _) ((hx.of_dvd (by decide : (5:ℤ) ∣ _)).dvd_iff.mpr (by decide))
  apply simple_factor ha 5 (by decide) hf b
  · rw [(hx.of_dvd (by decide : (↑(5:ℕ):ℤ)^2 ∣ _)).dvd_iff]
    decide
  · rw [(hy.of_dvd (by decide : (↑(5:ℕ):ℤ)^2 ∣ _)).dvd_iff]
    decide

/-- At this composite radicand the relevant prime is 701. The auxiliary
primes 61 and 29 rule out 5 and 7 as divisors of the unit index. -/
theorem obstruction4099215 {a : Pell.Solution₁ (4099215:ℤ)}
    (ha : Pell.IsFundamental a) : ¬Powerful a.x.toNat := by
  let b := Pell.Solution₁.mk (d := 4099215)
    179784248540261720933717275307349853452493807225709008240438748235173454612609215996568096528066597886608903086961202826693607419247563810009098615761060747707904512388295534181151738333885074597018691093195456596933456700435124
    88797612801324763663461176430433623945738065366142957025775077607213519113867213685157937417087578913686280667664485149887151164667163604752315683478467408748036619796833159898856304466263945231456913593944419084835966054145 (by decide)
  obtain ⟨k,hk⟩ := ha.eq_pow_of_nonneg (a := b) (by decide) (by decide)
  have hb : b = a^k ∨ b = -(a^k) := .inl hk
  let : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 701) := ⟨by norm_num⟩
  have h5 := index_test hb 5 61 12 25 (by decide) (by decide) ⟨6,rfl⟩ (by decide +kernel)
  have h7 := index_test hb 7 29 4 6 (by decide) (by decide) ⟨2,rfl⟩ (by decide +kernel)
  have hc : Nat.Coprime 175 k := by
    rw [show (175:ℕ) = 5^2*7 by decide, Nat.coprime_mul_iff_left]
    exact ⟨(((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr h5).pow_left 2,
      (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7⟩
  have hf := descend_zero hb 701 175 276 (by decide) (by decide) (by decide) hc (by decide)
  exact simple_factor ha 701 (by norm_num) hf b (by decide) (by decide)

theorem obstruction117477414815 {a : Pell.Solution₁ (117477414815:ℤ)}
    (ha : Pell.IsFundamental a) : ¬(4:ℤ) ∣ a.x := by
  obtain ⟨b,hx,hy⟩ := unit117477414815
  let c := Pell.Solution₁.mk (d := 117477414815) |b.x| |b.y| (by
    rw [sq_abs,sq_abs]; exact b.prop)
  have hbx : ¬(4:ℤ) ∣ b.x := by rw [(hx.of_dvd (by decide : (4:ℤ) ∣ 16)).dvd_iff]; decide
  have hby : ¬(8:ℤ) ∣ b.y := by rw [(hy.of_dvd (by decide : (8:ℤ) ∣ 16)).dvd_iff]; decide
  intro h4
  have hpos : 0 < c.x := abs_pos.mpr (fun e => hbx (e.symm ▸ dvd_zero _))
  rcases four_or_eight (b := c) ha h4 hpos (abs_nonneg _) with h | h
  · change (4:ℤ) ∣ |b.x| at h
    rcases le_total 0 b.x with he | he
    · exact hbx (by rwa [abs_of_nonneg he] at h)
    · exact hbx (by rwa [abs_of_nonpos he, dvd_neg] at h)
  · change (8:ℤ) ∣ |b.y| at h
    rcases le_total 0 b.y with he | he
    · exact hby (by rwa [abs_of_nonneg he] at h)
    · exact hby (by rwa [abs_of_nonpos he, dvd_neg] at h)

theorem odd_char_two_ne (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hodd : Odd p) : (2:K) ≠ 0 := by
  have h : ¬p ∣ 2 := by
    intro hp
    have he := (Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp hp
    rw [he, Nat.odd_iff] at hodd
    contradiction
  simpa using (mt (CharP.cast_eq_zero_iff K p 2).mp h)

/-- Frobenius sends a norm-one element to itself or to its inverse.
A trace-zero power forces its order to be divisible by four. Hence in both
the split and inert cases the order divides 4 times the integer part of (p+1)/4. -/
theorem period_bound {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {d : ℤ} (a : Pell.Solution₁ d) (r : K) (hr : r^2 = (d:K))
    (hodd : Odd p) (k : ℕ) (hx : ((a^k).x:K) = 0) :
    ((a.x:K)+r*a.y)^(4*((p+1)/4))=1 := by
  let u : K := (a.x:K)+r*a.y
  have hn : u ≠ 0 := left_ne_zero_of_mul_eq_one (split_norm a r hr)
  have h2 := odd_char_two_ne K hodd
  have hpow : (u^k)^2 = -1 := by
    have h := split_norm (a^k) r hr
    unfold u
    rw [← split_power a k r hr, hx, zero_add]
    rw [hx, zero_add, zero_sub, mul_neg] at h
    rw [sq, ← neg_eq_iff_eq_neg]
    exact h
  have he (t : ℕ) : u^(4*t+2) ≠ 1 := by
    intro h
    have eq : (u^k)^(4*t+2) = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
    rw [show 4*t+2 = 2*(2*t+1) by omega, pow_mul, hpow, pow_succ, pow_mul,
      neg_sq, one_pow, one_pow, one_mul] at eq
    exact h2 (by linear_combination -eq)
  have hf : (frobenius K p r)^2=r^2 := by rw [← map_pow, hr, map_intCast]
  have hu : u^p = (a.x:K)+frobenius K p r*a.y := by
    rw [← frobenius_def]
    unfold u
    rw [map_add, map_mul, map_intCast, map_intCast]
  have hp := (Fact.out : Nat.Prime p).one_lt
  obtain ⟨j,hj⟩ := hodd
  change u^_ = 1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf with hh | hh
  · rw [hh] at hu
    have h : u^(p-1)=1 := by
      apply mul_right_cancel₀ hn
      rw [← pow_succ, Nat.sub_add_cancel hp.le, one_mul]
      exact hu
    by_cases hz : p % 4 = 1
    · rwa [show 4*((p+1)/4)=p-1 by omega]
    · exact (he ((p-1)/4) (by rwa [show 4*((p-1)/4)+2=p-1 by omega])).elim
  · rw [hh, neg_mul, ← sub_eq_add_neg] at hu
    have h : u^(p+1)=1 := by
      rw [pow_succ, hu, mul_comm]
      exact split_norm a r hr
    by_cases hz : p % 4 = 3
    · rwa [show 4*((p+1)/4)=p+1 by omega]
    · exact (he ((p+1)/4) (by rwa [show 4*((p+1)/4)+2=p+1 by omega])).elim

theorem descend_any_prime {d : ℤ} (a : Pell.Solution₁ d) (k p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (hc : ((p+1)/4).Coprime k)
    (hx : (p:ℤ) ∣ (a^k).x) : (p:ℤ) ∣ a.x := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (d:K) (by decide : 0 < 2)
  have h2 := odd_char_two_ne K hodd
  rw [← CharP.intCast_eq_zero_iff K p] at hx ⊢
  exact trace_descent (a := a) (k := k) (Or.inl rfl) _ r hr
    (period_bound a r hr hodd k hx) h2 hc hx

/-- A simple prime test on any positive unit, with a finite set of
forbidden prime power indices. No minimality of that unit is assumed. -/
theorem no_powerful_of_test {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (b : Pell.Solution₁ d) (hbx : 0 < b.x) (hby : 0 ≤ b.y)
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hx : (p:ℤ) ∣ b.x)
    (hx₂ : ¬(p:ℤ)^2 ∣ b.x)
    (ht : ∀ q : ℕ, q.Prime → q ∣ (p+1)/4 →
      ∀ c : Pell.Solution₁ d, 0 < c.x → 0 ≤ c.y → b ≠ c^q) :
    ¬Powerful a.x.toNat := by
  obtain ⟨k,hk⟩ := ha.eq_pow_of_nonneg hbx hby
  have hcop : ((p+1)/4).Coprime k := by
    apply Nat.coprime_of_dvd
    rintro q hq hqd ⟨t,he⟩
    refine ht q hq hqd (a^t) (Pell.Solution₁.x_pow_pos ha.x_pos _) ?_ ?_
    · cases t with
      | zero => simp
      | succ n => exact (Pell.Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 n).le
    · rw [hk, he, mul_comm, pow_mul]
  have ha' := descend_any_prime a k p hp hodd hcop (by rwa [← hk])
  apply simple_factor ha p hp ha' b hx₂
  intro hy
  have hp1 : (p:ℤ) ∣ 1 := by
    rw [← b.prop]
    exact dvd_sub (dvd_pow hx (by decide)) (dvd_mul_of_dvd_right
      (dvd_pow ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hy) (by decide)) _)
  exact hp.not_dvd_one (by exact_mod_cast hp1)

theorem pell_nat {d : ℕ} {a : Pell.Solution₁ (d:ℤ)} (ha : Pell.IsFundamental a) :
    a.x.toNat^2 = 1+d*a.y.toNat^2 := by
  have hx := Int.toNat_of_nonneg ha.x_pos.le
  have hy := Int.toNat_of_nonneg ha.2.1.le
  exact_mod_cast (show (a.x.toNat:ℤ)^2 = 1+(d:ℤ)*(a.y.toNat:ℤ)^2 by rw [hx,hy,a.prop_x])

theorem factors_coprime {u p : ℕ} (hu : 1 ≤ u) (hp : p.Prime) (ho : Odd p)
    (hm : p ∣ u-1) (hn : p ∣ u+1) : False := by
  have h2 : p ∣ 2 := by
    simpa only [show u+1-(u-1)=2 by omega] using Nat.dvd_sub hn hm
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  rw [he, Nat.odd_iff] at ho
  contradiction

/-- For a prime radicand the square factor is forced to be x+1.
Taking its square root reduces the prime case to norm two. -/
theorem prime_norm {x y d : ℕ} (hd : d.Prime) (h4 : 4 ∣ x)
    (hy : 0 < y) (he : x^2=1+d*y^2) :
    ∃ u v : ℕ, 0 < v ∧ x+1 = u^2 ∧ y=u*v ∧ u^2=2+d*v^2 := by
  have hd0 := hd.pos
  have hx : 1 < x := by nlinarith [show 0 < d*y^2 by positivity]
  have hprod : (x+1)*(x-1) = d*y^2 := by
    rw [← Nat.sq_sub_sq, he]; simp
  have hcop : Nat.Coprime (x+1) (x-1) := by
    apply Nat.coprime_of_dvd
    intro p hp hn hm
    have hne : p ≠ 2 := by rintro rfl; omega
    exact factors_coprime hx.le hp (hp.odd_of_ne_two hne) hm hn
  have aux {m n : ℕ} (h : m*n=d*y^2) (hc : m.Coprime n) (hdn : d ∣ n) :
      ∃ u v : ℕ, m=u^2 ∧ y=u*v ∧ n=d*v^2 := by
    obtain ⟨t,ht⟩ := hdn
    have heq : m*t=y^2 := by
      apply Nat.eq_of_mul_eq_mul_left hd0
      rw [← h, ht]
      ring
    have hct : m.Coprime t := hc.of_dvd_right (by rw [ht]; exact dvd_mul_left _ _)
    obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
      (show IsUnit (gcd m t) from Nat.isUnit_iff.mpr hct.gcd_eq_one) heq
    obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow
      (show IsUnit (gcd t m) from Nat.isUnit_iff.mpr hct.symm.gcd_eq_one)
      (show t*m=y^2 by rwa [mul_comm])
    refine ⟨u,v,hu, Nat.pow_left_injective (by decide : 2 ≠ 0) ?_, by rw [ht,hv]⟩
    change y^2=(u*v)^2
    rw [mul_pow, ← hu, ← hv, heq]
  have hdv : d ∣ (x+1)*(x-1) := by rw [hprod]; exact dvd_mul_right _ _
  rcases hd.dvd_mul.mp hdv with h | h
  · obtain ⟨u,_,hu,_,_⟩ := aux (by rwa [mul_comm (x-1) (x+1)]) hcop.symm h
    have : u^2 % 4 = 3 := by omega
    rw [Nat.pow_mod] at this
    have hu4 := Nat.mod_lt u (show 0<4 by decide)
    interval_cases u % 4 <;> norm_num at this
  · obtain ⟨u,v,hu,hyu,hv⟩ := aux hprod hcop h
    refine ⟨u,v,?_,hu,hyu,?_⟩
    · by_contra! hz
      simp [show v=0 by omega] at hyu
      omega
    · omega

theorem norm_point {u v d : ℕ} (h : u^2=2+d*v^2) :
    ∃ b : Pell.Solution₁ (d:ℤ), b.x=(u:ℤ)^2-1 ∧ b.y=(u:ℤ)*v := by
  have h' : (u:ℤ)^2=2+(d:ℤ)*v^2 := by exact_mod_cast h
  exact ⟨Pell.Solution₁.mk ((u:ℤ)^2-1) ((u:ℤ)*v)
    (by linear_combination (u:ℤ)^2*h'),rfl,rfl⟩

theorem all_norm_dvd {d : ℕ} (hd : d.Prime) (hm : d%8=7)
    (hdv : ∀ b : Pell.Solution₁ (d:ℤ), (d:ℤ) ∣ b.y)
    (u v : ℕ) (h : u^2=2+d*v^2) : d ∣ v := by
  obtain ⟨b,_,hy⟩ := norm_point h
  have hdy := hdv b
  rw [hy, ← Nat.cast_mul, Int.natCast_dvd_natCast] at hdy
  rcases hd.dvd_mul.mp hdy with hh | hh
  · have h2 : d ∣ 2 := by
      apply (Nat.dvd_add_iff_left (dvd_mul_right d (v^2))).mpr
      rw [← h]
      exact dvd_pow hh (by decide)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · exact hh

theorem neighbor_not_sq {x u : ℕ} (hx : 0 < x) (hu : x+1=u^2) : ¬IsSquare x := by
  rintro ⟨t,ht⟩
  have htu : t < u := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have := Nat.pow_le_pow_left (show t+1 ≤ u by omega) 2
  nlinarith

theorem odd_ordinate_four {d : ℕ} (hm : d%8=7)
    {a : Pell.Solution₁ (d:ℤ)} (ha : Pell.IsFundamental a)
    (b : Pell.Solution₁ (d:ℤ)) (hy : ¬(2:ℤ) ∣ b.y) : (4:ℤ) ∣ a.x := by
  have hna : ¬(2:ℤ) ∣ a.y := fun h => hy (dvd_y_of_fundamental ha h b)
  have hny : ¬2 ∣ a.y.toNat := by
    intro h
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg ha.2.1.le] at h
    exact hna h
  let x := a.x.toNat
  let y := a.y.toNat
  have hy8 : y^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    change ¬2 ∣ y at hny
    have hb : y%8=1 ∨ y%8=3 ∨ y%8=5 ∨ y%8=7 := by omega
    rcases hb with h | h | h | h <;> rw [h]
  have hx8 : x^2 % 8=0 := by
    rw [show x^2=1+d*y^2 from pell_nat ha, Nat.add_mod, Nat.mul_mod, hy8, hm]
  have hx4 : 4 ∣ x := by
    rw [Nat.pow_mod] at hx8
    have hlt := Nat.mod_lt x (show 0<8 by decide)
    have hh : x%8=0 ∨ x%8=4 := by
      interval_cases x % 8 <;> norm_num at hx8 <;> decide
    omega
  change 4 ∣ a.x.toNat at hx4
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg ha.x_pos.le] at hx4
  exact hx4

theorem nonsquare_center {h s : ℕ} (hsf : Squarefree h) (hh : 1<h) (hs : s ≠ 0) :
    ¬IsSquare (h^3*s^2) := by
  rintro ⟨t,ht⟩
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hh.ne'
  have hodd := congrArg (fun n : ℕ => n.factorization p)
    (show h^3*s^2=t^2 by rwa [sq t])
  simp only [Nat.factorization_mul (pow_ne_zero 3 hsf.ne_zero) (pow_ne_zero 2 hs),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hsf hp hpd] at hodd
  omega

theorem first_point {d : ℤ} {a b : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (hbx : 0 < b.x) (hby : 0 < b.y) (hdiv : b.y ∣ a.y) : b=a := by
  have hd := ha.d_pos
  have hbx1 : 1 < b.x := by nlinarith [b.prop, show 0 < d*b.y^2 by positivity]
  have he : b.y=a.y := le_antisymm (Int.le_of_dvd ha.2.1 hdiv) (ha.y_le_y hbx1 hby)
  have hx : b.x=a.x := by
    have h : b.x^2=a.x^2 := by rw [b.prop_x, a.prop_x, he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
    · exact e
    · have := ha.x_pos; omega
  exact Pell.Solution₁.ext hx he

/-- At the fundamental point the divisor test only needs to exclude a
nonsquare powerful first coordinate. -/
theorem witness_of_first {d : ℕ} {a : Pell.Solution₁ (d:ℤ)} (ha : Pell.IsFundamental a)
    (hf : (d:ℤ) ∣ a.y → (4:ℤ) ∣ a.x → ¬IsSquare a.x.toNat → ¬Powerful a.x.toNat) :
    ∃ X Y : ℕ, 0 < Y ∧ X^2=1+d*Y^2 ∧
      ∀ h s z : ℕ, Squarefree h → 1<h → h^3*s^2 ∈ X.divisors ∪ Y.divisors →
        d*z ∈ Y.divisors → 4 ∣ h^3*s^2 → h^6*s^4 ≠ 1+d^3*z^2 := by
  have hay := ha.2.1
  refine ⟨a.x.toNat,a.y.toNat,by omega,pell_nat ha,?_⟩
  intro h s z hsf hh _ hmem h4 he
  have hdiv := (Nat.mem_divisors.mp hmem).1
  have hdv : ((d:ℤ)*(z:ℤ)) ∣ a.y := by
    rw [← Nat.cast_mul, ← Int.toNat_of_nonneg hay.le, Int.natCast_dvd_natCast]
    exact hdiv
  have hdz : 0 < (d:ℤ)*(z:ℤ) := by
    have hn : (d:ℤ)*(z:ℤ) ≠ 0 := fun e => hay.ne' (zero_dvd_iff.mp (e ▸ hdv))
    exact lt_of_le_of_ne (by positivity) hn.symm
  have hs : s ≠ 0 := by rintro rfl; simp at he; omega
  have heq : ((h:ℤ)^3*s^2)^2 = 1 + (d:ℤ)*((d:ℤ)*z)^2 := by
    have ht : (h:ℤ)^6*s^4 = 1 + (d:ℤ)^3*z^2 := by exact_mod_cast he
    linear_combination ht
  let b : Pell.Solution₁ (d:ℤ) := Pell.Solution₁.mk ((h:ℤ)^3*s^2) ((d:ℤ)*z)
    (by linear_combination heq)
  have he' := first_point (b := b) ha (by change 0 < (h:ℤ)^3*s^2; positivity) hdz hdv
  have ha4 : (4:ℤ) ∣ a.x := by
    rw [← he']
    change (4:ℤ) ∣ (h:ℤ)^3*s^2
    exact_mod_cast h4
  have hc : a.x.toNat=h^3*s^2 := by
    rw [← he']
    change ((h:ℤ)^3*s^2).toNat=h^3*s^2
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, Int.toNat_natCast]
  have hu := hf ((dvd_mul_right _ _).trans hdv) ha4
  rw [hc] at hu
  exact hu (nonsquare_center hsf hh hs) (powerful_cubic_mul_sq h s)

/-- Conversely, every positive witness contains the fundamental coordinates
among its divisors. This direction preserves the nonsquare restriction. -/
theorem first_of_witness (hw : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2.H2)
    {d : ℕ} (hd : Squarefree d) (hm : d%8=7) {a : Pell.Solution₁ (d:ℤ)}
    (ha : Pell.IsFundamental a) (hdy : (d:ℤ) ∣ a.y) (h4 : (4:ℤ) ∣ a.x)
    (hns : ¬IsSquare a.x.toNat) : ¬Powerful a.x.toNat := by
  intro hp
  have hne : d ≠ 209991 := by rintro rfl; exact exception209991 ha h4
  obtain ⟨X,Y,hy,he,hc⟩ := hw d hd hm hne (fun k _ t => near_square ha hdy (k:ℤ) t)
  have hx : 0 < X := by nlinarith
  have he' : (X:ℤ)^2=1+(d:ℤ)*Y^2 := by exact_mod_cast he
  let b : Pell.Solution₁ (d:ℤ) := Pell.Solution₁.mk X Y (by linear_combination he')
  have hcoord := dvd_coord_of_fundamental ha (dvd_refl _) b
  have hydiv := dvd_y_of_fundamental ha (dvd_refl _) b
  have hax := Int.toNat_of_nonneg ha.x_pos.le
  have hay := Int.toNat_of_nonneg ha.2.1.le
  change a.x ∣ (X:ℤ) ∨ a.x ∣ (Y:ℤ) at hcoord
  change a.y ∣ (Y:ℤ) at hydiv
  rw [← hax] at hcoord h4
  rw [← hay] at hdy hydiv
  obtain ⟨z,hz⟩ := Int.natCast_dvd_natCast.mp hdy
  have hmem : a.x.toNat ∈ X.divisors ∪ Y.divisors := by
    rcases hcoord with h | h
    · exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp h,hx.ne'⟩)
    · exact Finset.mem_union_right _ (Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp h,hy.ne'⟩)
  have hmem' := Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp hydiv, hy.ne'⟩
  have h4n : 4 ∣ a.x.toNat := by exact_mod_cast h4
  obtain ⟨h,s,hsf,hh,hs⟩ := exists_cubic_mul_sq (by have := ha.x_pos; omega) hp hns
  apply hc h s z hsf hh (hs ▸ hmem) (hz ▸ hmem') (hs ▸ h4n)
  have heq := pell_nat ha
  rw [hz,hs] at heq
  linear_combination heq

theorem norm_odd {u v d : ℕ} (hm : d%8=7) (he : u^2=2+d*v^2) :
    ¬(2:ℤ) ∣ (u:ℤ)*v := by
  have he' := congrArg (fun n : ℕ => (n:ZMod 4)) he
  push_cast at he'
  have hd : (d:ZMod 4) = (3:ℕ) := (ZMod.natCast_eq_natCast_iff' d 3 4).mpr (by omega)
  rw [hd] at he'
  have h : ∀ a b : ZMod 4, a^2=2+(3:ℕ)*b^2 → 2*(a*b) ≠ 0 := by decide
  intro hdiv
  obtain ⟨z,hz⟩ := hdiv
  have ht := congrArg (fun n : ℤ => (n:ZMod 4)) hz
  push_cast at ht
  apply h _ _ he'
  rw [ht, ← mul_assoc, show (2:ZMod 4)*2=0 by decide, zero_mul]

theorem smaller_impossible {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (c : Pell.Solution₁ d) (hx : 0<c.x) (hy : 0<c.y) (hlt : c.y < a.y) : False := by
  have hd := ha.d_pos
  have h1 : 1 < c.x := by nlinarith [c.prop, show 0 < d*c.y^2 by positivity]
  exact hlt.not_ge (ha.y_le_y h1 hy)

/-- Only smaller positive roots and odd prime indices need to be checked.
For p = 3, 5, 7, 17 and other primes with (p+1)/4 a power of two,
the last condition is empty. -/
theorem finite_test {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (b : Pell.Solution₁ d) (hbx : 0 < b.x) (hby : 0 < b.y) (ho : ¬ (2:ℤ) ∣ b.y)
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hx : (p:ℤ) ∣ b.x)
    (hx₂ : ¬(p:ℤ)^2 ∣ b.x)
    (ht : ∀ q : ℕ, q.Prime → Odd q → q ∣ (p+1)/4 →
      ∀ c : Pell.Solution₁ d, 0 < c.x → 0 < c.y → c.y < b.y → (c^q).x ≠ b.x) :
    ¬Powerful a.x.toNat := by
  apply no_powerful_of_test ha b hbx hby.le p hp hodd hx hx₂
  intro q hq hqd c hcx hcy he
  have hne : q ≠ 2 := by
    intro e
    apply ho
    rw [he,e,pow_two,Pell.Solution₁.y_mul]
    exact ⟨c.x*c.y, by ring⟩
  obtain ⟨t,htc⟩ := ha.eq_pow_of_nonneg hcx hcy
  have hpos : 0 < t := by
    by_contra! h
    simp [he,htc,show t=0 by omega] at hby
  have hcy' : 0 < c.y := by
    rw [htc]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact Pell.Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 i
  have hlt : c.y < b.y := by
    have h : t < t*q := by nlinarith [hq.one_lt]
    have hh := ha.y_strictMono (show (t:ℤ) < ↑(t*q) by exact_mod_cast h)
    rw [he,htc,← pow_mul]
    simpa only [zpow_natCast] using hh
  exact ht q hq (hq.odd_of_ne_two hne) hqd c hcx hcy' hlt (congrArg Pell.Solution₁.x he.symm)

theorem simple_of_not_powerful {a : ℤ} (h4 : 4 ∣ a) (hpos : 0 < a)
    (h : ¬Powerful a.toNat) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p:ℤ) ∣ a ∧ ¬(p:ℤ)^2 ∣ a := by
  unfold Powerful at h
  push Not at h
  obtain ⟨p, hmem, hn⟩ := h
  obtain ⟨hp,hpdiv,_⟩ := Nat.mem_primeFactors.mp hmem
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos.le, Nat.cast_pow] at hn
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos.le] at hpdiv
  have hne : p ≠ 2 := by rintro rfl; exact hn h4
  exact ⟨p,hp,hp.odd_of_ne_two hne,hpdiv,hn⟩

theorem odd_y_of_four {d : ℤ} {a : Pell.Solution₁ d} (h4 : (4:ℤ) ∣ a.x) :
    ¬(2:ℤ) ∣ a.y := by
  intro hy
  have h2 : (2:ℤ) ∣ a.x := (by decide : (2:ℤ) ∣ 4).trans h4
  have : (2:ℤ) ∣ 1 := by
    rw [← a.prop]
    exact dvd_sub (dvd_pow h2 (by decide)) (dvd_mul_of_dvd_right (dvd_pow hy (by decide)) _)
  contradiction

/-- The prime case is a norm-two problem. Find a simple odd prime of
(u-1)(u+1) and rule out only the indicated smaller prime power roots. -/
def H1 : Prop :=
  ∀ d : ℕ, d.Prime → d%8=7 → d ≠ 39028039587479 →
    (∃ u v : ℕ, 0<v ∧ u^2=2+d*v^2) →
    (∀ u v : ℕ, u^2=2+d*v^2 → d ∣ v) →
    ∃ u z p : ℕ, 0<z ∧ u^2=2+d^3*z^2 ∧ p.Prime ∧ Odd p ∧
      (p:ℤ) ∣ (u:ℤ)^2-1 ∧ ¬(p:ℤ)^2 ∣ (u:ℤ)^2-1 ∧
      ∀ q : ℕ, q.Prime → Odd q → q ∣ (p+1)/4 →
        ∀ c : Pell.Solution₁ (d:ℤ), 0<c.x → 0<c.y →
          c.y < (u:ℤ)*(d*z) → (c^q).x ≠ (u:ℤ)^2-1

/-- For composite d, one may use a square abscissa with a universal ordinate
divisor, or any positive point carrying a simple prime with the finite root test. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → ¬d.Prime → d%8=7 →
    d ≠ 209991 → d ≠ 4099215 → d ≠ 117477414815 →
    (∀ c : Pell.Solution₁ (d:ℤ), (d:ℤ) ∣ c.y) →
    (∃ c : Pell.Solution₁ (d:ℤ), ¬(2:ℤ) ∣ c.y) →
    ∃ b : Pell.Solution₁ (d:ℤ), 0<b.x ∧ 0<b.y ∧ ¬(2:ℤ) ∣ b.y ∧
      ((IsSquare b.x.toNat ∧ ∀ c : Pell.Solution₁ (d:ℤ), b.y ∣ c.y) ∨
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p:ℤ) ∣ b.x ∧ ¬(p:ℤ)^2 ∣ b.x ∧
          ∀ q : ℕ, q.Prime → Odd q → q ∣ (p+1)/4 →
            ∀ c : Pell.Solution₁ (d:ℤ), 0<c.x → 0<c.y → c.y<b.y → (c^q).x ≠ b.x)

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 d hd hm hne _
  obtain ⟨a,ha⟩ := exists_fundamental_of_mod_eight hm
  apply witness_of_first ha
  intro hdy h4 hns
  have hall := dvd_y_of_fundamental ha hdy
  have h4n : 4 ∣ a.x.toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg ha.x_pos.le]
    exact h4
  by_cases hprime : d.Prime
  · by_cases hmord : d = 39028039587479
    · subst d
      exact obstruction39028039587479 ha
    obtain ⟨u,v,hv,_,_,he⟩ := prime_norm hprime h4n (by have := ha.2.1; omega) (pell_nat ha)
    obtain ⟨s,z,p,hz,hs,hp,hpo,hps,hps₂,ht⟩ :=
      h1 d hprime hm hmord ⟨u,v,hv,he⟩ (all_norm_dvd hprime hm hall)
    have he' : s^2=2+d*(d*z)^2 := by rw [hs]; ring
    obtain ⟨b,hx,hy⟩ := norm_point he'
    have hd0 := hprime.pos
    have hs0 : 0 < s := by nlinarith
    have hbx : 0 < b.x := by
      rw [hx, sub_pos]
      exact_mod_cast (show 1<s^2 by omega)
    have hby : 0 < b.y := by rw [hy]; positivity
    have ho := norm_odd hm he'
    rw [← hy] at ho
    apply finite_test ha b hbx hby ho p hp hpo
    · rwa [hx]
    · rwa [hx]
    · rw [hx,hy,Nat.cast_mul]
      exact ht
  · by_cases he : d=4099215
    · subst d
      exact obstruction4099215 ha
    have he' : d ≠ 117477414815 := by rintro rfl; exact obstruction117477414815 ha h4
    obtain ⟨b,hbx,hby,ho,hb⟩ :=
      h2 d hd hprime hm hne he he' hall ⟨a,odd_y_of_four h4⟩
    rcases hb with ⟨hs,hdiv⟩ | ⟨p,hp,hpo,hx,hx₂,ht⟩
    · have hh := first_point ha hbx hby (hdiv a)
      exact (hns (hh ▸ hs)).elim
    · exact finite_test ha b hbx hby ho p hp hpo hx hx₂ ht

/-- Both certificate problems are necessary. A fundamental point has no
smaller positive root, so it passes the finite index checks automatically. -/
theorem converse (hw : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2.H2) :
    H1 ∧ H2 := by
  constructor
  · intro d hd hm _ hn hv
    obtain ⟨s,t,_,hst⟩ := hn
    obtain ⟨b,_,hby⟩ := norm_point hst
    obtain ⟨a,ha⟩ := exists_fundamental_of_mod_eight hm
    have h4 := odd_ordinate_four hm ha b (by rw [hby]; exact norm_odd hm hst)
    have h4n : 4 ∣ a.x.toNat := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg ha.x_pos.le]
      exact h4
    obtain ⟨u,v,hv0,hux,huy,hu⟩ :=
      prime_norm hd h4n (by have := ha.2.1; omega) (pell_nat ha)
    obtain ⟨z,hz⟩ := hv u v hu
    have hdy : (d:ℤ) ∣ a.y := by
      rw [← Int.toNat_of_nonneg ha.2.1.le, Int.natCast_dvd_natCast, huy, hz]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hns := neighbor_not_sq (by have := ha.x_pos; omega) hux
    have hnp := first_of_witness hw (Nat.prime_iff.mp hd).squarefree hm ha hdy h4 hns
    obtain ⟨p,hp,hpo,hx,hx₂⟩ := simple_of_not_powerful h4 ha.x_pos hnp
    have hx' : a.x = (u:ℤ)^2-1 := by
      have he : (a.x.toNat:ℤ)+1=(u:ℤ)^2 := by exact_mod_cast hux
      rw [Int.toNat_of_nonneg ha.x_pos.le] at he
      omega
    have hy' : a.y = (u:ℤ)*(d*z) := by
      rw [← Int.toNat_of_nonneg ha.2.1.le,huy,hz,Nat.cast_mul,Nat.cast_mul]
    refine ⟨u,z,p,?_,?_,hp,hpo,by rwa [← hx'],by rwa [← hx'],?_⟩
    · by_contra! h
      simp [show z=0 by omega] at hz
      omega
    · rw [hu,hz]; ring
    · intro q _ _ _ c hcx hcy hc
      exact (smaller_impossible ha c hcx hcy (by rwa [hy'])).elim
  · intro d hd _ hm _ _ _ hdy ho
    obtain ⟨b,hb⟩ := ho
    obtain ⟨a,ha⟩ := exists_fundamental_of_mod_eight hm
    have h4 := odd_ordinate_four hm ha b hb
    refine ⟨a,ha.x_pos,ha.2.1,odd_y_of_four h4,?_⟩
    by_cases hs : IsSquare a.x.toNat
    · exact Or.inl ⟨hs,dvd_y_of_fundamental ha (dvd_refl _)⟩
    have hnp := first_of_witness hw hd hm ha (hdy a) h4 hs
    obtain ⟨p,hp,hpo,hx,hx₂⟩ := simple_of_not_powerful h4 ha.x_pos hnp
    exact Or.inr ⟨p,hp,hpo,hx,hx₂,fun _ _ _ _ c hx hy hlt =>
      (smaller_impossible ha c hx hy hlt).elim⟩

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1
