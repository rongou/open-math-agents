-- Credit: @MBimrose
import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H2_R1

/-!
# A reduction of the Section 5 sieve bound in Erdős 402

Balasubramanian and Soundararajan, Acta Arith. 75 (1996), §§5–6.
The two external estimates are stated over natural primes in explicit intervals.
-/

namespace Erdos402.SectionFive.Fixed


private theorem roundedProduct_succ :
  let localFixedRoundedProduct (n : ℕ) : ℕ :=
    Nat.rec 1000000000000 (fun k c => if (k+1).Prime then c + (c/((k+1)*k)+1) else c) n
  ∀ (k : ℕ),
    localFixedRoundedProduct (k+1) =
      (if (k+1).Prime then localFixedRoundedProduct k+(localFixedRoundedProduct k/((k+1)*k)+1) else localFixedRoundedProduct k) := by
  intro localFixedRoundedProduct k
  exact rfl


private lemma roundedProduct_upper :
  let localFixedRoundedProduct (n : ℕ) : ℕ :=
    Nat.rec 1000000000000 (fun k c => if (k+1).Prime then c + (c/((k+1)*k)+1) else c) n
  ∀ (n : ℕ),
    (∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1+((p:ℝ)*((p-1:ℕ):ℝ))⁻¹)) *
      1000000000000 ≤ (@Nat.cast ℝ inferInstance (localFixedRoundedProduct n)) := by
  intro localFixedRoundedProduct n
  have localFixedRoundedProduct_succ :
    ∀ (k : ℕ),
      localFixedRoundedProduct (k+1) =
        (if (k+1).Prime then localFixedRoundedProduct k+(localFixedRoundedProduct k/((k+1)*k)+1) else localFixedRoundedProduct k) := @Erdos402.SectionFive.Fixed.roundedProduct_succ
  induction n with
  | zero => norm_num [localFixedRoundedProduct]
  | succ k ih =>
    by_cases small : k=0
    · subst k; norm_num [localFixedRoundedProduct]
    have kp : 0<k := by omega
    have ins : Finset.Icc 2 (k+1) = insert (k+1) (Finset.Icc 2 k) := by
      ext x
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    have fresh : k+1 ∉ (Finset.Icc 2 k).filter Nat.Prime := by simp
    rw [ins,Finset.filter_insert]
    by_cases pr : (k+1).Prime
    · rw [if_pos pr,Finset.prod_insert fresh, mul_assoc,localFixedRoundedProduct_succ,if_pos pr]
      let d := (k+1)*k
      have dp : 0<d := Nat.mul_pos (by omega) kp
      have dr : 0<(d:ℝ) := by exact_mod_cast dp
      have divlt := Nat.lt_mul_div_succ (localFixedRoundedProduct k) dp
      have estimate : (@Nat.cast ℝ inferInstance (localFixedRoundedProduct k)) ≤ (d:ℝ)*((↑(localFixedRoundedProduct k/d):ℝ)+1) := by
        exact_mod_cast divlt.le
      have dcast : ((k+1:ℕ):ℝ)*((k+1-1:ℕ):ℝ) = (d:ℝ) := by dsimp [d]; push_cast; ring
      rw [dcast]
      apply (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      push_cast
      change (1+(d:ℝ)⁻¹)*(@Nat.cast ℝ inferInstance (localFixedRoundedProduct k)) ≤ (@Nat.cast ℝ inferInstance (localFixedRoundedProduct k))+((↑(localFixedRoundedProduct k/d):ℝ)+1)
      have h := (div_le_iff₀ dr).mpr (estimate.trans_eq (mul_comm ..))
      rw [div_eq_mul_inv] at h
      linarith only [h]
    · rw [if_neg pr,localFixedRoundedProduct_succ,if_neg pr]
      exact ih

/-- Exact finite integer computation, followed by a telescoping estimate of
all omitted Euler factors. The threshold 200 is only used for this certificate. -/

theorem eulerProduct_upper {n : ℕ} (hn : 200≤n) : (∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1+((p:ℝ)*((p-1:ℕ):ℝ))⁻¹)) ≤
  1.96*(1-1/(n:ℝ)) := by
  let localFixedRoundedProduct (n : ℕ) : ℕ :=
    Nat.rec 1000000000000 (fun k c => if (k+1).Prime then c + (c/((k+1)*k)+1) else c) n
  have localFixedRoundedProduct_upper :
    ∀ (n : ℕ),
      (∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1+((p:ℝ)*((p-1:ℕ):ℝ))⁻¹)) *
        1000000000000 ≤ (@Nat.cast ℝ inferInstance (localFixedRoundedProduct n)) := @Erdos402.SectionFive.Fixed.roundedProduct_upper
  induction n,hn using Nat.le_induction with
  | base =>
    have b := localFixedRoundedProduct_upper 200
    have cert : localFixedRoundedProduct 200 ≤ 1950200000000 := by
      set_option maxRecDepth 6200 in
      set_option maxHeartbeats 4000000 in
      decide +kernel
    have r : (@Nat.cast ℝ inferInstance (localFixedRoundedProduct 200)) ≤ 1950200000000 := by exact_mod_cast cert
    norm_num only [Nat.cast_ofNat] at *
    linarith only [b,r]
  | succ n hn ih =>
    have nr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    let F (p : ℕ) := (1+((p:ℝ)*((p-1:ℕ):ℝ))⁻¹)
    let P := (Finset.Icc 2 n).filter Nat.Prime
    have ins : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
      ext x
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    have hi : (∏ p ∈ (Finset.Icc 2 (n+1)).filter Nat.Prime, F p) ≤
        (∏ p ∈ P,F p)*F (n+1) := by
      rw [ins,Finset.filter_insert]
      split_ifs
      · have fresh : n+1 ∉ (Finset.Icc 2 n).filter Nat.Prime := by simp
        rw [Finset.prod_insert fresh,mul_comm]
      · apply le_mul_of_one_le_right (Finset.prod_nonneg (fun _ _ => by dsimp [F]; positivity))
        dsimp [F]; exact le_add_of_nonneg_right (by positivity)
    apply hi.trans ((mul_le_mul_of_nonneg_right ih (by dsimp [F]; positivity)).trans ?_)
    dsimp [F]
    push_cast
    field_simp
    nlinarith only [nr]

end Erdos402.SectionFive.Fixed

namespace Erdos402.SectionFive

open OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Controlling the floor endpoints costs less than one cofactor per divisor. -/

private lemma floor_strip {n W y : ℕ} (short : W ≤ n) (yp : 0 < y) : ((n/y^2 - (n-W)/y^2 : ℕ) : ℝ) ≤ (W:ℝ)/(y:ℝ)^2+1 := by
  have above := Nat.div_mul_le_self n (y^2)
  have below := Nat.lt_mul_div_succ (n-W) (show 0<y^2 by positivity)
  have dif : (n/y^2 - (n-W)/y^2)*(y^2) ≤ W+y^2 := by
    rw [Nat.sub_mul]
    rw [Nat.mul_succ] at below
    rw [Nat.mul_comm (y^2) ((n-W)/y^2)] at below
    omega
  have yr : 0<(y:ℝ)^2 := by positivity
  calc
    _ ≤ ((W:ℝ)+(y:ℝ)^2)/(y:ℝ)^2 := (le_div_iff₀ yr).mpr (by exact_mod_cast dif)
    _ = _ := by rw [add_div,div_self yr.ne']


private lemma cell_bound :
  let localCell (n W y : ℕ) := (n/y^2 - (n-W)/y^2)*(W*y/n)
  ∀ {n W D y : ℕ} {G : ℝ} (_np : 0<n) (_short : W≤n)
      (_yp : 0<y) (_yd : y≤D) (_wcap : (W:ℝ)≤2*G) (_small : G*D≤n),
    (localCell n W y : ℝ) ≤ (W:ℝ)^3/(n:ℝ)^2 + 2 := by
  intro localCell n W D y G np short yp yd wcap small
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have yr : 0<(y:ℝ) := by exact_mod_cast yp
  by_cases h : W*y/n = 0
  · simp [localCell,h]; positivity
  have support : n ≤ W*y := by
    have one : 1≤ W*y/n := Nat.pos_of_ne_zero h
    simpa using (Nat.le_div_iff_mul_le np).mp one
  have supportR : (n:ℝ)≤(W:ℝ)*y := by exact_mod_cast support
  have hgap : ((W*y/n:ℕ):ℝ)≤(W:ℝ)*y/n := by
    apply (le_div_iff₀ nr).mpr
    exact_mod_cast Nat.div_mul_le_self (W*y) n
  have gp : 0≤G := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hvar : G*y≤n := (mul_le_mul_of_nonneg_left (by exact_mod_cast yd) gp).trans small
  have localWidth : (W:ℝ)*y/n≤2 := (div_le_iff₀ nr).mpr (by nlinarith [mul_le_mul_of_nonneg_right wcap yr.le])
  have reciprocal : (W:ℝ)^2/((n:ℝ)*y) ≤ (W:ℝ)^3/(n:ℝ)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left supportR (show 0≤(W:ℝ)^2*n by positivity)]
  calc
    (localCell n W y : ℝ) ≤ ((W:ℝ)/(y:ℝ)^2+1)*((W:ℝ)*y/n) := by
      unfold localCell
      push_cast
      exact mul_le_mul (floor_strip short yp) hgap (by positivity) (by positivity)
    _ = (W:ℝ)^2/((n:ℝ)*y) + (W:ℝ)*y/n := by field_simp
    _ ≤ _ := add_le_add reciprocal localWidth


private lemma floor_sum_small :
  let localCell (n W y : ℕ) := (n/y^2 - (n-W)/y^2)*(W*y/n)
  ∀ {n W D : ℕ} {G : ℝ} (_np : 0<n) (_short : W≤n)
      (_gp : 0<G) (_gw : G≤W) (_wcap : (W:ℝ)≤2*G) (_geom : 25*(n:ℝ)^2≤G^3)
      (_small : G*D≤n),
    ((∑ y ∈ Finset.Icc 2 D, localCell n W y : ℕ):ℝ) ≤ 5*W*G/n := by
  intro localCell n W D G np short gp gw wcap geom small
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have card : (Finset.Icc 2 D).card ≤ D := by rw [Nat.card_Icc]; omega
  have cap : (D:ℝ)≤n/G := (le_div_iff₀ gp).mpr (by rwa [mul_comm])
  have w2 : (W:ℝ)^2 ≤ 4*G^2 := by
    nlinarith only [mul_self_le_mul_self (show 0≤(W:ℝ) by positivity) wcap]
  calc
    _ = ∑ y ∈ Finset.Icc 2 D, (localCell n W y : ℝ) := by simp
    _ ≤ ∑ y ∈ Finset.Icc 2 D, ((W:ℝ)^3/(n:ℝ)^2+2) := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hy
      exact cell_bound np short (by omega) hi wcap small
    _ = ((Finset.Icc 2 D).card:ℝ)*((W:ℝ)^3/(n:ℝ)^2+2) := by simp [mul_add]
    _ ≤ (n/G)*((W:ℝ)^3/(n:ℝ)^2+2) := by
      exact mul_le_mul_of_nonneg_right ((show ((Finset.Icc 2 D).card:ℝ)≤D by exact_mod_cast card).trans cap) (by positivity)
    _ ≤ 5*W*G/n := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right w2 (show 0≤(W:ℝ) by positivity),
        mul_le_mul_of_nonneg_right gw (sq_nonneg G), geom]

/-- In the upper half of each complementary pair the divisor count is zero
when the normalized height satisfies GD ≤ n. -/

private lemma upper_empty :
  let localPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  ∀ {n p a D : ℕ} {G : ℝ}
      (_np : 0<n) (_hp : p ∈ localWindow n G) (_ha : a ∈ Finset.Ioc (p/2) n)
      (_small : G*D≤n),
    localPairs n D a = ∅ := by
  intro localPairs localWindow n p a D G np hp ha small
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro h
  obtain ⟨lower,upper⟩ := Finset.mem_Ioc.mp ha
  have gap := height_of_divisor_pair upper h
  have gapR : (n:ℝ) ≤ ((n:ℝ)-a)*D := by exact_mod_cast gap
  have pr : 2*(n:ℝ)-2*G≤p := (Finset.mem_filter.mp hp).2.2.1
  have ar : (p:ℝ)<2*a := by exact_mod_cast (show p<2*a by omega)
  by_cases d0 : D=0
  · simp [d0] at gap; omega
  have strict := mul_lt_mul_of_pos_right (show (n:ℝ)-a<G by linarith) (show 0<(D:ℝ) by exact_mod_cast Nat.pos_of_ne_zero d0)
  linarith


private lemma coefficient_ge_width :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localCoefficient (n : ℕ) : ℝ :=
    if Real.log n < 50 then (3.6/10)/(Real.log n)^2
    else if Real.log n < 2000 then (3.72/60)/Real.log n else (20*2.9)/(Real.log n)^2
  ∀ {n : ℕ} (_hn : 2220000000000 < n),
    localWidth n/n ≤ localCoefficient n := by
  intro localWidth localCoefficient n hn
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lr : 0<Real.log n := by linarith [log_gt_28_of_large hn]
  unfold localWidth localCoefficient
  split_ifs <;> field_simp <;> nlinarith [sq_pos_of_pos lr]

/-- The whole Section 5 bound at small height, for all three choices of G.
The statement quantifies over every natural height D. -/

theorem small_height_upper :
  let localPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localCoefficient (n : ℕ) : ℝ :=
    if Real.log n < 50 then (3.6/10)/(Real.log n)^2
    else if Real.log n < 2000 then (3.72/60)/Real.log n else (20*2.9)/(Real.log n)^2
  let localSumK (n D : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
      let u := (localPairs n D a).card
      let v := (localPairs n D (p-a)).card
      u + v + u*v
  let localMass (n : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, (2*n-p)
  ∀ {n D : ℕ} (_hn : 2220000000000 < n) (_small : localWidth n*D ≤ n),
    (localSumK n D (localWidth n):ℝ) ≤ localCoefficient n * ((localMass n (localWidth n):ℝ)*Real.log D) := by
  intro localPairs localWindow localWidth localCoefficient localSumK localMass n D hn small
  let localCell (n W y : ℕ) := (n/y^2 - (n-W)/y^2)*(W*y/n)
  have localUpper_empty :
    ∀ {n p a D : ℕ} {G : ℝ}
        (np : 0<n) (hp : p ∈ localWindow n G) (ha : a ∈ Finset.Ioc (p/2) n)
        (small : G*D≤n),
      localPairs n D a = ∅ := @Erdos402.SectionFive.upper_empty
  let G := localWidth n
  have np : 0<n := by omega
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  obtain ⟨gp,thin,_⟩ := paperWidth_bounds hn
  change 0<G at gp
  change 1000*G≤n at thin
  change G*D≤n at small
  have five := paperWidth_five_sqrt hn
  change 5*(n:ℝ)≤G*Real.sqrt G at five
  have geom : 25*(n:ℝ)^2≤G^3 := by
    have sq := mul_self_le_mul_self (by positivity) five
    nlinarith only [sq, mul_le_mul_of_nonneg_left (Real.sq_sqrt gp.le).le (sq_nonneg G)]
  have logd : 0 ≤ Real.log D := by
    rcases D with _|d
    · simp
    · apply Real.log_nonneg; exact_mod_cast (show 1≤d+1 by omega)
  have C : G/n≤localCoefficient n := coefficient_ge_width hn
  have c0 : 0 ≤ localCoefficient n := (div_nonneg gp.le nr.le).trans C
  let terms (p : ℕ) := ∑ y ∈ Finset.Icc 2 D, localCell n (2*n-p) y
  have nat_bound : localSumK n D G ≤ ∑ p ∈ localWindow n G, terms p := by
    apply (divisorMajorant_le_floors_and_correlation (show 10≤n by omega)).trans
    apply Finset.sum_le_sum
    intro p hp
    have zero : (∑ a ∈ Finset.Ioc (p/2) n, (localPairs n D a).card*(localPairs n D (p-a)).card) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [localUpper_empty np hp ha small]
    change ((∑ y ∈ Finset.Icc 2 D, (n/y^2-(p-n)/y^2)*((2*n-p)*y/n)) + (∑ a ∈ Finset.Ioc (p/2) n, (localPairs n D a).card*(localPairs n D (p-a)).card)) ≤ terms p
    obtain ⟨np',pn⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    simp [zero,terms,localCell,show n-(2*n-p)=p-n by omega]
  have per (p : ℕ) (hp : p∈localWindow n G) :
      (terms p:ℝ) ≤ localCoefficient n * ((2*n-p : ℕ):ℝ) * Real.log D := by
    obtain ⟨iw,_,pl,pu⟩ := Finset.mem_filter.mp hp
    obtain ⟨np',pn⟩ := Finset.mem_Ioc.mp iw
    let W := 2*n-p
    have wr : (W:ℝ) = 2*(n:ℝ)-p := by dsimp [W]; rw [Nat.cast_sub pn]; push_cast; rfl
    have gw : G≤W := by rw [wr]; linarith
    have wc : (W:ℝ)≤2*G := by rw [wr]; linarith
    by_cases hd : D<500
    · have tiny : (W:ℝ)*D<n := by
        calc
          _ ≤ 2*G*D := mul_le_mul_of_nonneg_right wc (by positivity)
          _ < 1000*G := by nlinarith only [mul_lt_mul_of_pos_left (show (D:ℝ)<500 by exact_mod_cast hd) gp]
          _ ≤ _ := thin
      have zeros : terms p = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have wy : W*y<n := by
          exact_mod_cast (mul_le_mul_of_nonneg_left (show (y:ℝ)≤D by exact_mod_cast (Finset.mem_Icc.mp hy).2) (show 0≤(W:ℝ) by positivity)).trans_lt tiny
        simp [localCell,Nat.div_eq_of_lt wy,← show W = 2*n-p from rfl]
      rw [zeros]; push_cast; positivity
    · have dl : 5≤Real.log D := by
        apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0<D by omega))).mpr
        calc
          Real.exp 5 = Real.exp 1 ^ (5:ℕ) := by simp [← Real.exp_nat_mul]
          _ ≤ ((11:ℝ)/4)^5 := by gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
          _ ≤ 500 := by norm_num
          _ ≤ D := by exact_mod_cast (show 500≤D by omega)
      have upper := floor_sum_small (D := D) np (show W≤n by dsimp [W];omega) gp gw wc geom small
      change (terms p:ℝ) ≤ 5*W*G/n at upper
      refine upper.trans ?_
      change 5*W*G/n ≤ localCoefficient n*W*Real.log D
      calc
        _ = (G/n)*W*5 := by ring
        _ ≤ localCoefficient n*W*Real.log D := mul_le_mul (mul_le_mul_of_nonneg_right C (by positivity)) dl (by norm_num) (by positivity)
  calc
    _ ≤ ((∑ p ∈ localWindow n G, terms p : ℕ):ℝ) := by exact_mod_cast nat_bound
    _ = ∑ p ∈ localWindow n G, (terms p:ℝ) := by simp
    _ ≤ ∑ p ∈ localWindow n G, localCoefficient n*((2*n-p : ℕ):ℝ)*Real.log D := Finset.sum_le_sum per
    _ = _ := by simp [localMass,← Finset.sum_mul,← Finset.mul_sum,G,mul_assoc]

/-- A proof restricted to strictly large repeat height proves the exact platform H3. -/

theorem H3_of_large_height :
  let localPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localCoefficient (n : ℕ) : ℝ :=
    if Real.log n < 50 then (3.6/10)/(Real.log n)^2
    else if Real.log n < 2000 then (3.72/60)/Real.log n else (20*2.9)/(Real.log n)^2
  let localSumK (n D : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
      let u := (localPairs n D a).card
      let v := (localPairs n D (p-a)).card
      u + v + u*v
  let localMass (n : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, (2*n-p)
  let localLargeHeightTarget : Prop :=
    ∀ (n : ℕ) (A : Finset ℕ), 2220000600000 < n →
      A.card = n → 0 ∉ A → A.gcd id = 1 →
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n) →
      let G := localWidth n
      let P := localWindow n G
      let occurs (D : ℕ) := ∃ p ∈ P, ∃ a ∈ Finset.Ioc (p/2) n, ∃ d e : ℕ,
        d < e ∧ a*d ∈ A ∧ (p-a)*d ∈ A ∧ a*e ∈ A ∧ (p-a)*e ∈ A ∧ e/d.gcd e = D
      ∀ D : ℕ, occurs D → (∀ E : ℕ, occurs E → E ≤ D) →
        (n:ℝ) < G*D → (localSumK n D G : ℝ) ≤ localCoefficient n*((localMass n G : ℝ)*Real.log D)
  ∀ (_large : localLargeHeightTarget),
    OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.H3 := by
  intro localPairs localWindow localWidth localCoefficient localSumK localMass localLargeHeightTarget large n A hn size zero prim smooth compat L G C P occurs D hd hm
  by_cases h : localWidth n * D ≤ n
  · exact small_height_upper (by omega) h
  · exact large n A hn size zero prim smooth compat D hd hm (lt_of_not_ge h)

end Erdos402.SectionFive

namespace Erdos402.SectionFive.Geometry


private theorem mem_layer :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W D q l x y : ℕ},
    (x,y) ∈ localGeometryLayer n W D q l ↔
      (x ∈ Finset.Icc 2 D ∧ y ∈ Finset.Icc 2 D) ∧
      x < y ∧ n-W ≤ l*x*y ∧ l*y^2 ≤ n ∧ q.Coprime (l*x*y) := by
  intro localGeometryLayer n W D q l x y
  simp [localGeometryLayer]

/-- Exact reindexing of the coprime-filtered sum by the cofactor `l=m/(x*y)`. -/

theorem sum_eq_layers :
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W : ℕ} (_short : W < n) (D q : ℕ),
    (∑ m ∈ (Finset.Icc (n-W) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card) =
      ∑ l ∈ Finset.Icc 1 n, (localGeometryLayer n W D q l).card := by
  intro localGeometryDivisorPairs localGeometryLayer n W short D q
  let M := (Finset.Icc (n-W) n).filter q.Coprime
  let P := (k : ℕ) × (ℕ × ℕ)
  let enc : P → P := fun z => ⟨z.1 / (z.2.1 * z.2.2), z.2⟩
  let dec : P → P := fun z => ⟨z.1 * z.2.1 * z.2.2, z.2⟩
  have forward {m x y : ℕ} (hm : m ∈ M) (hp : (x,y) ∈ localGeometryDivisorPairs n D m) :
      let l := m/(x*y)
      m = l*x*y ∧ l ∈ Finset.Icc 1 n ∧ (x,y) ∈ localGeometryLayer n W D q l := by
    obtain ⟨hi,cp⟩ := Finset.mem_filter.mp hm
    obtain ⟨low,top⟩ := Finset.mem_Icc.mp hi
    obtain ⟨box,lt,_,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨bx,by'⟩ := Finset.mem_product.mp box
    obtain ⟨l,lp,eq,cap,_,_⟩ :=
      OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic.divisor_pair_parameters
        (by omega) top (show n-m ≤ W by omega) hp
    have xp : 0<x := by have := (Finset.mem_Icc.mp bx).1; omega
    have yp : 0<y := by change x<y at lt; omega
    have den : 0<x*y := by positivity
    have val : m/(x*y)=l := by rw [eq,mul_assoc,Nat.mul_div_cancel _ den]
    dsimp only
    rw [val]
    refine ⟨eq,Finset.mem_Icc.mpr ⟨lp,?_⟩,mem_layer.mpr ⟨⟨bx,by'⟩,lt,eq ▸ low,cap,eq ▸ cp⟩⟩
    exact val ▸ (Nat.div_le_self m (x*y)).trans top
  change (∑ m ∈ M, _) = _
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  apply Finset.card_nbij' enc dec
  · rintro ⟨m,x,y⟩ h
    obtain ⟨hm,hp⟩ := Finset.mem_sigma.mp h
    obtain ⟨_,hl,hxy⟩ := forward hm hp
    exact Finset.mem_sigma.mpr ⟨hl,hxy⟩
  · rintro ⟨l,x,y⟩ h
    obtain ⟨_,hp⟩ := Finset.mem_sigma.mp h
    obtain ⟨box,lt,low,cap,cp⟩ := mem_layer.mp hp
    have top : l*x*y ≤ n := calc
      l*x*y ≤ l*y*y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lt.le)
      _ ≤ n := by simpa [pow_two,mul_assoc] using cap
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨low,top⟩,cp⟩,?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr box,lt,⟨l,by dsimp [dec]; ring⟩,?_⟩
    change l*x*y*y ≤ n*x
    calc
      _ = (l*y^2)*x := by ring
      _ ≤ n*x := Nat.mul_le_mul_right _ cap
  · rintro ⟨m,x,y⟩ h
    obtain ⟨hm,hp⟩ := Finset.mem_sigma.mp h
    change (⟨m/(x*y)*x*y, (x,y)⟩ : P) = ⟨m,(x,y)⟩
    rw [← (forward hm hp).1]
  · rintro ⟨l,x,y⟩ h
    obtain ⟨_,hp⟩ := Finset.mem_sigma.mp h
    obtain ⟨box,lt,_⟩ := mem_layer.mp hp
    have xp : 0<x := by have := (Finset.mem_Icc.mp box.1).1; omega
    have yp : 0<y := by omega
    simp [dec,enc,mul_assoc,Nat.mul_div_cancel _ (show 0<x*y by positivity)]

/-- Both coordinates are at most `B=⌊√(n/l)⌋`. The entire interval from the
smaller coordinate to `B` satisfies the square-diameter bound. -/

theorem layer_geometry :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W D q l x y : ℕ} (_short : W < n) (_lp : 0 < l)
      (_hp : (x,y) ∈ localGeometryLayer n W D q l),
    let B := (n/l).sqrt
    x < y ∧ y ≤ B ∧ n*l*(B-x)^2 ≤ W^2 ∧ n-W ≤ l*D^2 := by
  intro localGeometryLayer n W D q l x y short lp hp
  obtain ⟨box,lt,low,cap,_⟩ := mem_layer.mp hp
  let B := (n/l).sqrt
  have top : y ≤ B := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le lp).mpr
    (by simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using cap))
  have sq : l*B^2 ≤ n := by
    have := (Nat.le_div_iff_mul_le lp).mp (Nat.sqrt_le' (n/l))
    simpa [B,mul_comm] using this
  have lowB : n-W ≤ l*x*B := low.trans (Nat.mul_le_mul_left _ top)
  have xb : x≤B := lt.le.trans top
  have sep : n*(B-x) ≤ W*B := by
    have H := Nat.mul_le_mul_right B lowB
    have K := Nat.mul_le_mul_right x sq
    have L : (n-W)*B + W*B = n*B := by rw [← Nat.add_mul,Nat.sub_add_cancel short.le]
    have R : n*(B-x) + n*x = n*B := by rw [← Nat.mul_add,Nat.sub_add_cancel xb]
    nlinarith only [H,K,L,R]
  have S := Nat.mul_le_mul_left l (Nat.mul_self_le_mul_self sep)
  have U := Nat.mul_le_mul_left (W^2) sq
  have diameter : n*l*(B-x)^2 ≤ W^2 := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ (by omega)
    nlinarith only [S,U]
  have dtop := (Finset.mem_Icc.mp box.2).2
  have cutoff : n-W ≤ l*D^2 := low.trans (by
    calc
      l*x*y ≤ l*D*D := Nat.mul_le_mul (Nat.mul_le_mul_left _ (lt.le.trans dtop)) dtop
      _ = _ := by ring)
  exact ⟨lt,top,diameter,cutoff⟩

/-- The upper cofactor cutoff for arbitrary moduli. -/

theorem layer_cofactor_le :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W D q l : ℕ} (_short : W < n) (_lp : 0 < l)
      (_h : (localGeometryLayer n W D q l).Nonempty),
    l ≤ W^2/n := by
  intro localGeometryLayer n W D q l short lp h
  have localGeometryLayer_geometry :
    ∀ {n W D q l x y : ℕ} (short : W < n) (lp : 0 < l)
        (hp : (x,y) ∈ localGeometryLayer n W D q l),
      let B := (n/l).sqrt
      x < y ∧ y ≤ B ∧ n*l*(B-x)^2 ≤ W^2 ∧ n-W ≤ l*D^2 := @Erdos402.SectionFive.Geometry.layer_geometry
  obtain ⟨⟨x,y⟩,hp⟩ := h
  obtain ⟨lt,top,diam,_⟩ := localGeometryLayer_geometry short lp hp
  have step : 1 ≤ ((n/l).sqrt-x)^2 := by
    have : 1 ≤ (n/l).sqrt-x := by omega
    simpa only [← pow_two,one_pow] using Nat.mul_self_le_mul_self this
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  simpa [mul_comm n l] using (show n*l ≤ W^2 from
    (by simpa using Nat.mul_le_mul_left (n*l) step : n*l ≤ n*l*((n/l).sqrt-x)^2).trans diam)

/-- Above the quarter cutoff the integer interval has diameter strictly below
two, hence its possible ordered pair is unique. -/

theorem layer_card_le_one :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W D q l : ℕ} (_short : W < n) (_lp : 0 < l)
      (_large : W^2 < 4*n*l),
    (localGeometryLayer n W D q l).card ≤ 1 := by
  intro localGeometryLayer n W D q l short lp large
  have localGeometryLayer_geometry :
    ∀ {n W D q l x y : ℕ} (short : W < n) (lp : 0 < l)
        (hp : (x,y) ∈ localGeometryLayer n W D q l),
      let B := (n/l).sqrt
      x < y ∧ y ≤ B ∧ n*l*(B-x)^2 ≤ W^2 ∧ n-W ≤ l*D^2 := @Erdos402.SectionFive.Geometry.layer_geometry
  let B := (n/l).sqrt
  have coords {x y : ℕ} (hp : (x,y) ∈ localGeometryLayer n W D q l) : x+1=B ∧ y=B := by
    obtain ⟨lt,top,diam,_⟩ := localGeometryLayer_geometry short lp hp
    change y ≤ B at top
    change n*l*(B-x)^2 ≤ W^2 at diam
    have narrow : B-x < 2 := by
      by_contra! wide
      have bound := Nat.mul_le_mul_left (n*l) (Nat.mul_self_le_mul_self wide)
      nlinarith only [bound,diam,large]
    omega
  apply Finset.card_le_one.mpr
  rintro ⟨x,y⟩ h ⟨u,v⟩ h'
  obtain ⟨hx,hy⟩ := coords h
  obtain ⟨hu,hv⟩ := coords h'
  exact Prod.ext (by simpa using hx.trans hu.symm) (hy.trans hv.symm)


private theorem residues_six {a : ℕ} (h : Nat.Coprime 6 a) : a%6=1 ∨ a%6=5 := by
  change Nat.gcd 6 a = 1 at h
  rw [Nat.gcd_rec] at h
  have small := Nat.mod_lt a (by decide : 0<6)
  generalize a%6 = r at *
  interval_cases r <;> norm_num [Nat.gcd] at *


private theorem layer_six_residues :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W D l x y : ℕ} (_hp : (x,y) ∈ localGeometryLayer n W D 6 l),
    (x%6 = 1 ∨ x%6 = 5) ∧ (y%6 = 1 ∨ y%6 = 5) := by
  intro localGeometryLayer n W D l x y hp
  have cp := (mem_layer.mp hp).2.2.2.2
  rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at cp
  exact ⟨residues_six cp.1.2,residues_six cp.2⟩

/-- Two admissible factors coprime to six differ by at least two. -/

theorem layer_six_cofactor_le :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W D l : ℕ} (_short : W < n) (_lp : 0 < l)
      (_h : (localGeometryLayer n W D 6 l).Nonempty),
    l ≤ W^2/(4*n) := by
  intro localGeometryLayer n W D l short lp h
  have localGeometryLayer_geometry :
    ∀ {n W D q l x y : ℕ} (short : W < n) (lp : 0 < l)
        (hp : (x,y) ∈ localGeometryLayer n W D q l),
      let B := (n/l).sqrt
      x < y ∧ y ≤ B ∧ n*l*(B-x)^2 ≤ W^2 ∧ n-W ≤ l*D^2 := @Erdos402.SectionFive.Geometry.layer_geometry
  obtain ⟨⟨x,y⟩,hp⟩ := h
  obtain ⟨lt,top,diam,_⟩ := localGeometryLayer_geometry short lp hp
  obtain ⟨hx,hy⟩ := layer_six_residues hp
  have gap : 2 ≤ (n/l).sqrt-x := by rcases hx with hx|hx <;> rcases hy with hy|hy <;> omega
  have bound := Nat.mul_le_mul_left (n*l) (Nat.mul_self_le_mul_self gap)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  nlinarith only [bound,diam]

/-- Remove empty cofactor layers using any established upper cutoff. -/

theorem sum_eq_supported_layers :
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  let localGeometryCofactors (n W D q U : ℕ) : Finset ℕ :=
    (Finset.Icc 1 U).filter (fun l => n-W ≤ l*D^2 ∧ q.Coprime l)
  ∀ {n W D q U : ℕ} (_short : W<n) (_un : U≤n)
      (_bound : ∀ l, 0<l → (localGeometryLayer n W D q l).Nonempty → l≤U),
    (∑ m ∈ (Finset.Icc (n-W) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card) =
      ∑ l ∈ localGeometryCofactors n W D q U, (localGeometryLayer n W D q l).card := by
  intro localGeometryDivisorPairs localGeometryLayer localGeometryCofactors n W D q U short un bound
  have localGeometryLayer_geometry :
    ∀ {n W D q l x y : ℕ} (short : W < n) (lp : 0 < l)
        (hp : (x,y) ∈ localGeometryLayer n W D q l),
      let B := (n/l).sqrt
      x < y ∧ y ≤ B ∧ n*l*(B-x)^2 ≤ W^2 ∧ n-W ≤ l*D^2 := @Erdos402.SectionFive.Geometry.layer_geometry
  rw [sum_eq_layers short]
  symm
  apply Finset.sum_subset
  · intro l hl
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
    exact Finset.mem_Icc.mpr ⟨lo,hi.trans un⟩
  · intro l hl outside
    apply Finset.card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro pop
    obtain ⟨lo,_⟩ := Finset.mem_Icc.mp hl
    obtain ⟨⟨x,y⟩,hp⟩ := pop
    have lower := (localGeometryLayer_geometry short lo hp).2.2.2
    have cp := (mem_layer.mp hp).2.2.2.2
    rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at cp
    exact outside (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨lo,bound l lo ⟨_,hp⟩⟩,lower,cp.1.1⟩)

/-- A unit bound per large cofactor leaves just the count of reduced residues
in the tail interval. -/

theorem sum_le_split :
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  let localGeometryCofactors (n W D q U : ℕ) : Finset ℕ :=
    (Finset.Icc 1 U).filter (fun l => n-W ≤ l*D^2 ∧ q.Coprime l)
  ∀ {n W D q L U : ℕ} (_short : W<n) (_un : U≤n)
      (_bound : ∀ l, 0<l → (localGeometryLayer n W D q l).Nonempty → l≤U)
      (_unit : ∀ l, L<l → (localGeometryLayer n W D q l).card≤1),
    (∑ m ∈ (Finset.Icc (n-W) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card) ≤
      (∑ l ∈ localGeometryCofactors n W D q L, (localGeometryLayer n W D q l).card) +
        ((Finset.Ioc L U).filter q.Coprime).card := by
  intro localGeometryDivisorPairs localGeometryLayer localGeometryCofactors n W D q L U short un bound unit
  rw [sum_eq_supported_layers short un bound]
  let S := localGeometryCofactors n W D q U
  rw [← Finset.sum_filter_add_sum_filter_not S (fun l => l≤L)]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      obtain ⟨hs,small⟩ := Finset.mem_filter.mp hl
      obtain ⟨hi,hrest⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,small⟩,hrest⟩
    · intros; positivity
  · apply (Finset.sum_le_card_nsmul _ _ 1 (by
      intro l hl; exact unit l (by simpa using (Finset.mem_filter.mp hl).2))).trans
    simp only [smul_eq_mul,mul_one]
    apply Finset.card_le_card
    intro l hl
    obtain ⟨hs,large⟩ := Finset.mem_filter.mp hl
    obtain ⟨hi,_,cp⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by simpa using large,(Finset.mem_Icc.mp hi).2⟩,cp⟩

end Erdos402.SectionFive.Geometry

namespace Erdos402.SectionFive.Triangle

open Finset


private lemma quotient_le {F a : ℕ} (l : ℕ) (ha : a ≤ F) : a / l ≤ (F - a % l) / l := by
  have h := Nat.mod_add_div a l
  by_cases hl : l = 0
  · simp [hl]
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hl)).2
  rw [Nat.mul_comm]
  omega


private lemma steps_bound :
  let localTriangleSteps (F l a : ℕ) := (F - a % l) / l - a / l
  ∀ {F a : ℕ} (l : ℕ) (_ha : a ≤ F),
    a + l * localTriangleSteps F l a ≤ F := by
  intro localTriangleSteps F a l ha
  have h₁ := Nat.mod_add_div a l
  have h₂ := Nat.div_mul_le_self (F - a % l) l
  have h₃ := Nat.mul_le_mul_left l (quotient_le l ha)
  rw [Nat.mul_comm] at h₂
  unfold localTriangleSteps
  rw [Nat.mul_sub]
  omega


private lemma residue_steps_injective :
  let localTriangleSteps (F l a : ℕ) := (F - a % l) / l - a / l
  ∀ {F l a b : ℕ} (_ha : a ≤ F) (_hb : b ≤ F)
      (_hr : a % l = b % l) (_hq : localTriangleSteps F l a = localTriangleSteps F l b),
    a = b := by
  intro localTriangleSteps F l a b ha hb hr hq
  have h₁ := quotient_le l ha
  have h₂ := quotient_le l hb
  unfold localTriangleSteps at hq
  rw [← hr] at hq h₂
  have eq : a / l = b / l := by omega
  calc
    a = a % l + l * (a / l) := (Nat.mod_add_div ..).symm
    _ = b % l + l * (b / l) := by rw [hr, eq]
    _ = b := Nat.mod_add_div ..


private lemma twice_card_indices :
  let localTriangleIndices (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
    (range (k + 1)).sigma (fun t => range (t + 1))
  ∀ (k : ℕ),
    2 * (localTriangleIndices k).card = (k + 1) * (k + 2) := by
  intro localTriangleIndices k
  simp only [localTriangleIndices, card_sigma, card_range]
  induction k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ]
    ring_nf at *
    omega

/-- A coprime, ordered triangle of integer points, grouped by residues
of each coordinate modulo `l`. Its hypotenuse is included. -/

private theorem four_mul_card_le :
  let localTriangleSteps (F l a : ℕ) := (F - a % l) / l - a / l
  ∀ {S : Finset (ℕ × ℕ)} {F l k : ℕ} (_hl : 0 < l)
      (_hS : ∀ z ∈ S, z.1 < z.2 ∧ z.2 ≤ F ∧ l.Coprime z.1 ∧ l.Coprime z.2 ∧
        localTriangleSteps F l z.1 + localTriangleSteps F l z.2 ≤ k),
    4 * S.card ≤ l.totient ^ 2 * (k + 1) * (k + 2) := by
  intro localTriangleSteps S F l k hl hS
  let localTriangleIndices (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
    (range (k + 1)).sigma (fun t => range (t + 1))
  have localTriangleResidue_steps_injective :
    ∀ {F l a b : ℕ} (ha : a ≤ F) (hb : b ≤ F)
        (hr : a % l = b % l) (hq : localTriangleSteps F l a = localTriangleSteps F l b),
      a = b := @Erdos402.SectionFive.Triangle.residue_steps_injective
  let U := S ∪ S.image Prod.swap
  have disj : Disjoint S (S.image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ hz hz'
    obtain ⟨⟨c,d⟩,hm,he⟩ := mem_image.mp hz'
    change (d,c) = (a,b) at he
    cases he
    exact (Nat.lt_asymm (hS _ hz).1 (hS _ hm).1)
  have size : U.card = 2 * S.card := by
    rw [show U = S ∪ S.image Prod.swap from rfl, card_union_of_disjoint disj,
      card_image_of_injective _ Prod.swap_injective]
    omega
  have props : ∀ z ∈ U, z.1 ≤ F ∧ z.2 ≤ F ∧ l.Coprime z.1 ∧ l.Coprime z.2 ∧
      localTriangleSteps F l z.1 + localTriangleSteps F l z.2 ≤ k := by
    intro z hz
    rcases mem_union.mp hz with hs | hs
    · obtain ⟨lt,le,ha,hb,ht⟩ := hS z hs
      exact ⟨lt.le.trans le, le, ha, hb, ht⟩
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hs
      obtain ⟨lt,le,ha,hb,ht⟩ := hS _ hab
      exact ⟨le, lt.le.trans le, hb, ha, by simpa [add_comm] using ht⟩
  let residues := (range l).filter l.Coprime
  let encode (z : ℕ × ℕ) : (ℕ × ℕ) × (Σ _ : ℕ, ℕ) :=
    ((z.1 % l, z.2 % l), ⟨localTriangleSteps F l z.1 + localTriangleSteps F l z.2, localTriangleSteps F l z.1⟩)
  have memR {a : ℕ} (ha : l.Coprime a) : a % l ∈ residues := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hl), ?_⟩
    exact (ZMod.coprime_mod_iff_coprime _ _ |>.mpr ha.symm).symm
  have cardle : U.card ≤ ((residues ×ˢ residues) ×ˢ localTriangleIndices k).card := by
    apply card_le_card_of_injOn encode
    · intro z hz
      obtain ⟨_,_,ha,hb,ht⟩ := props z hz
      exact mem_product.mpr ⟨mem_product.mpr ⟨memR ha, memR hb⟩,
        mem_sigma.mpr ⟨mem_range.mpr (by dsimp [encode]; omega),
          mem_range.mpr (by dsimp [encode]; omega)⟩⟩
    · intro a ha b hb eq
      obtain ⟨ha₁,ha₂,_⟩ := props a ha
      obtain ⟨hb₁,hb₂,_⟩ := props b hb
      have r₁ := congrArg (fun z => z.1.1) eq
      have r₂ := congrArg (fun z => z.1.2) eq
      have total := congrArg (fun z => z.2.1) eq
      have first := congrArg (fun z => z.2.2) eq
      dsimp [encode] at total first
      exact Prod.ext (localTriangleResidue_steps_injective ha₁ hb₁ r₁ first)
        (localTriangleResidue_steps_injective ha₂ hb₂ r₂ (by omega))
  simp only [card_product, size] at cardle
  change 2 * S.card ≤ (l.totient * l.totient) * (localTriangleIndices k).card at cardle
  calc
    4 * S.card = (2 * S.card) * 2 := by ring
    _ ≤ ((l.totient * l.totient) * (localTriangleIndices k).card) * 2 := Nat.mul_le_mul_right _ cardle
    _ = l.totient ^ 2 * (2 * (localTriangleIndices k).card) := by ring
    _ = _ := by rw [twice_card_indices]; ring

/-- Lattice points below the hypotenuse `(R-a)+(R-b)=H`, restricted to
`a<b` and to reduced residue classes in both coordinates. -/

theorem coprime_triangle_card_le {S : Finset (ℕ × ℕ)} {R H : ℝ} {l : ℕ}
    (hl : 0 < l) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, z.1 < z.2 ∧ (z.2 : ℝ) ≤ R ∧
      l.Coprime z.1 ∧ l.Coprime z.2 ∧ 2 * R - z.1 - z.2 ≤ H) : (S.card : ℝ) ≤ ((l.totient : ℝ) / l) ^ 2 / 4 * (H + l) * (H + 2 * l) := by
  let localTriangleSteps (F l a : ℕ) := (F - a % l) / l - a / l
  let F := ⌊R⌋₊
  let k := ⌊H / l⌋₊
  have lpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hF : (F : ℝ) ≤ R := Nat.floor_le hR
  have hk : (k : ℝ) ≤ H / l := Nat.floor_le (by positivity)
  have c : 4 * S.card ≤ l.totient ^ 2 * (k + 1) * (k + 2) := by
    apply four_mul_card_le (F := F) hl
    intro z hz
    obtain ⟨lt,le,h₁,h₂,ht⟩ := hS z hz
    have hb : z.2 ≤ F := Nat.le_floor le
    have ha := lt.le.trans hb
    refine ⟨lt, hb, h₁, h₂, Nat.le_floor ?_⟩
    apply (le_div_iff₀ lpos).mpr
    have e₁ : (z.1 : ℝ) + l * (localTriangleSteps F l z.1 : ℝ) ≤ F := by
      exact_mod_cast steps_bound l ha
    have e₂ : (z.2 : ℝ) + l * (localTriangleSteps F l z.2 : ℝ) ≤ F := by
      exact_mod_cast steps_bound l hb
    push_cast
    nlinarith
  have creal : 4 * (S.card : ℝ) ≤ (l.totient : ℝ) ^ 2 * (k + 1 : ℝ) * (k + 2 : ℝ) := by
    exact_mod_cast c
  have up : (l.totient : ℝ) ^ 2 * (k + 1 : ℝ) * (k + 2 : ℝ) ≤
      (l.totient : ℝ) ^ 2 * (H / l + 1) * (H / l + 2) := by gcongr
  calc
    (S.card : ℝ) ≤ (l.totient : ℝ) ^ 2 * (H / l + 1) * (H / l + 2) / 4 := by linarith
    _ = _ := by field_simp

/-- The curved product constraint for one cofactor implies a linear
constraint on the sum of the two deficits from `√(N/q)`. -/

theorem sum_deficits_le {N x q a b : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hx : 0.99 * N ≤ x) (hxN : x ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : x ≤ q * a * b) : 2 * Real.sqrt (N / q) - a - b ≤ 1.003 * ((N - x) / Real.sqrt (N * q)) := by
  let R := Real.sqrt (N / q)
  let r := Real.sqrt (x / q)
  have hx' : 0 < x := by linarith
  have Rpos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have rpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have R2 : R ^ 2 = N / q := Real.sq_sqrt (by positivity)
  have r2 : r ^ 2 = x / q := Real.sq_sqrt (by positivity)
  have RN := (eq_div_iff hq.ne').mp R2
  have rx := (eq_div_iff hq.ne').mp r2
  have lowerSq : (0.9945 * R) ^ 2 ≤ r ^ 2 := by
    apply le_of_mul_le_mul_right (a := q)
    · nlinarith [show 0 ≤ R ^ 2 * q by positivity]
    · exact hq
  have lower : 0.9945 * R ≤ r := by
    exact (sq_le_sq₀ (by positivity) rpos.le).mp lowerSq
  have rle : r ≤ R := by
    change Real.sqrt (x / q) ≤ Real.sqrt (N / q)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hxN hq.le)
  have amgm : 2 * r ≤ a + b := by
    have prod : r ^ 2 ≤ a * b := by
      rw [r2, div_le_iff₀ hq]
      linarith
    have sq : (2*r)^2 ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp sq
  have den : Real.sqrt (N * q) = R * q := by
    rw [show N*q = (N/q)*q^2 by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le]
  have d : 0 < R * q := mul_pos Rpos hq
  rw [den, ← mul_div_assoc, le_div_iff₀ d]
  have c₁ : 2 * R ≤ 1.003 * (R + r) := by linarith
  have c₂ := mul_le_mul_of_nonneg_right c₁ (sub_nonneg.mpr rle)
  have c₃ := mul_le_mul_of_nonneg_right c₂ hq.le
  have c₄ := mul_le_mul_of_nonneg_right amgm d.le
  change (2 * R - a - b) * (R * q) ≤ _
  nlinarith only [c₃, c₄, RN, rx]

/-- A strengthened form of the per-cofactor bound on p. 23 of the paper.
The two correction terms are `l` and `2l`. The bound holds for every
positive modulus, including `1, 2, 3, 6`, and for real window endpoints. -/

theorem factor_pairs_card_le {S : Finset (ℕ × ℕ)} {N x q : ℝ} {l : ℕ}
    (hN : 0 < N) (hq : 0 < q) (hx : 0.99 * N ≤ x) (hxN : x ≤ N) (hl : 0 < l)
    (hS : ∀ z ∈ S, z.1 < z.2 ∧ q * (z.2 : ℝ) ^ 2 ≤ N ∧
      x ≤ q * z.1 * z.2 ∧ l.Coprime z.1 ∧ l.Coprime z.2) : let t := (N - x) / Real.sqrt (N * q)
(S.card : ℝ) ≤ 1.01 / 4 * ((l.totient : ℝ) / l) ^ 2 * (t + l) * (t + 2 * l) := by
  intro t
  let ρ := (l.totient : ℝ) / l
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxN) (Real.sqrt_nonneg _)
  have tmp : (S.card : ℝ) ≤ ρ ^ 2 / 4 * (1.003*t + l) * (1.003*t + 2*l) := by
    apply coprime_triangle_card_le (R := Real.sqrt (N / q)) hl (Real.sqrt_nonneg _) (by positivity)
    intro z hz
    obtain ⟨lt, cap, prod, c₁, c₂⟩ := hS z hz
    have le : (z.2 : ℝ) ≤ Real.sqrt (N / q) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      apply (le_div_iff₀ hq).mpr
      linarith
    exact ⟨lt, le, c₁, c₂, sum_deficits_le hN hq hx hxN (by positivity) (by positivity) prod⟩
  calc
    (S.card : ℝ) ≤ ρ ^ 2 / 4 * (1.003*t + l) * (1.003*t + 2*l) := tmp
    _ ≤ ρ ^ 2 / 4 * (1.003 * (t + l)) * (1.003 * (t + 2*l)) := by
      gcongr <;> linarith
    _ = (1.003 ^ 2 / 4) * ρ ^ 2 * (t + l) * (t + 2*l) := by ring
    _ ≤ _ := by
      change _ ≤ 1.01 / 4 * ρ ^ 2 * (t + l) * (t + 2*l)
      gcongr
      norm_num

end Erdos402.SectionFive.Triangle

namespace Erdos402.SectionFive.Weights


private theorem chain {s : Finset ℕ} {w v : ℕ → ℝ}
    (start : ∀ i ∈ s, w i ≤ v i)
    (step : ∀ i ∈ s, ∀ j ∈ s, i < j → v i + w j ≤ v j)
    (hs : s.Nonempty) : ∑ i ∈ s, w i ≤ v (s.max' hs) := by
  induction s using Finset.induction_on_max with
  | empty => simp at hs
  | insert k s hk ih =>
    have fresh : k ∉ s := fun h => (lt_irrefl _ (hk k h))
    rw [Finset.sum_insert fresh]
    by_cases h : s.Nonempty
    · have M := s.max'_mem h
      have bound := ih (fun i hi => start i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj => step i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) h
      rw [Finset.max'_insert _ _ h, max_eq_left (hk _ M).le]
      linarith [step _ (Finset.mem_insert_of_mem M) k (Finset.mem_insert_self _ _) (hk _ M)]
    · have se := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simpa using start k (by simp)


theorem by_residue {l : ℕ} (hl : 0 < l) (s : Finset ℕ) (w v : ℕ → ℝ) (C : ℝ)
    (cop : ∀ i ∈ s, i.Coprime l) (zero : 0 ≤ C)
    (start : ∀ i ∈ s, w i ≤ v i) (cap : ∀ i ∈ s, v i ≤ C)
    (step : ∀ i ∈ s, ∀ j ∈ s, i+l ≤ j → v i + w j ≤ v j) : ∑ i ∈ s, w i ≤ l.totient * C := by
  let residues := (Finset.range l).filter (fun r => l.Coprime r)
  have maps (i : ℕ) (hi : i ∈ s) : i%l ∈ residues := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hl),?_⟩
    change Nat.gcd l (i%l) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact (cop i hi).symm
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _ ∈ residues, C := by
      apply Finset.sum_le_sum
      intro r _
      let t := s.filter (fun k => k%l=r)
      change ∑ i ∈ t, w i ≤ C
      by_cases h : t.Nonempty
      · apply (chain (s:=t) (v:=v) (fun i hi => start i (Finset.mem_filter.mp hi).1) ?_ h).trans
          (cap _ (Finset.mem_filter.mp (t.max'_mem h)).1)
        intro i hi j hj ij
        obtain ⟨is,ir⟩ := Finset.mem_filter.mp hi
        obtain ⟨js,jr⟩ := Finset.mem_filter.mp hj
        have modEq : Nat.ModEq l i j := ir.trans jr.symm
        have dvd := (Nat.modEq_iff_dvd' ij.le).mp modEq
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt ij) dvd
        exact step i is j js (by omega)
      · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using zero
    _ = _ := by simp [residues, Nat.totient_eq_card_coprime]

/-- Page 23, all three cofactor weights simultaneously. Here a = T/N and
b = (N-x)²/(4N). The condition a ≤ 4b includes the large-height branch
and guarantees a nonnegative right side even when the cofactor range is empty. -/

theorem cofactor_bounds {l : ℕ} (hl : 0 < l) {a b : ℝ} (ap : 0<a) (bp : 0<b)
    (size : a ≤ 4*b) (s : Finset ℕ)
    (mem : ∀ i ∈ s, 0 < i ∧ i.Coprime l ∧ (99/100:ℝ)*a ≤ i ∧ (i:ℝ)≤b) : (∑ i ∈ s, (1:ℝ)/i) ≤ (l.totient:ℝ)/l*(Real.log (3*b/a)+l) ∧
(∑ i ∈ s, (1:ℝ)/Real.sqrt i) ≤ (l.totient:ℝ)/l*(2*Real.sqrt b+l) ∧
(s.card:ℝ) ≤ (l.totient:ℝ)/l*(b+l) := by
  have lp : 0<(l:ℝ) := by exact_mod_cast hl
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have cop := fun i hi => (mem i hi).2.1
  have pos := fun (i : ℕ) hi => (show (0:ℝ)<(i:ℝ) by exact_mod_cast (mem i hi).1)
  have one := fun (i : ℕ) hi => (show (1:ℝ)≤(i:ℝ) by exact_mod_cast (mem i hi).1)
  have lb : ∀ i ∈ s, Real.log (a/3) ≤ Real.log i := by
    intro i hi
    apply Real.log_le_log (by positivity)
    linarith [(mem i hi).2.2.1]
  have logeq : Real.log (3*b/a) = Real.log b - Real.log (a/3) := by
    rw [show 3*b/a = b/(a/3) by ring, Real.log_div bp.ne' (by positivity)]
  have loglower : -1 ≤ Real.log (3*b/a) := by
    have y := Real.log_le_sub_one_of_pos (div_pos ap (show 0<3*b by positivity))
    have eq : Real.log (a/(3*b)) = -Real.log (3*b/a) := by
      rw [← Real.log_inv, inv_div]
    rw [eq] at y
    have frac : a/(3*b) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  constructor
  · have H := by_residue hl s (fun i => (l:ℝ)*(1/i))
        (fun i => (l:ℝ)+Real.log i-Real.log (a/3)) (l+Real.log (3*b/a)) cop
        (by linarith) (by
          intro i hi
          have q := (div_le_one (pos i hi)).mpr (one i hi)
          nlinarith only [mul_le_mul_of_nonneg_left q lp.le,lb i hi]) (by
          intro i hi
          rw [logeq]
          linarith [Real.log_le_log (pos i hi) (mem i hi).2.2.2]) (by
          intro i hi j hj ij
          have ir := pos i hi
          have jr := pos j hj
          have y := Real.log_le_sub_one_of_pos (div_pos ir jr)
          rw [Real.log_div ir.ne' jr.ne'] at y
          have d : (l:ℝ)/j ≤ 1-(i:ℝ)/j := by
            have le : (i:ℝ)+l≤j := by exact_mod_cast ij
            apply (le_sub_iff_add_le).mpr
            rw [← add_div]
            exact (div_le_one jr).mpr (by linarith)
          linarith only [y,show (l:ℝ)*(1/j) ≤ 1-(i:ℝ)/j by simpa [div_eq_mul_inv] using d])
    rw [← Finset.mul_sum] at H
    calc
      _ ≤ ((l.totient:ℝ)*(l+Real.log (3*b/a))) / l := (le_div_iff₀ lp).mpr (by linarith only [H])
      _ = _ := by ring
  constructor
  · have H := by_residue hl s (fun i => (l:ℝ)*(1/Real.sqrt i))
      (fun i => (l:ℝ)+2*Real.sqrt i) (l+2*Real.sqrt b) cop (by positivity) (by
        intro i hi
        have y : 1 ≤ Real.sqrt (i:ℝ) := by apply Real.le_sqrt_of_sq_le; simpa using one i hi
        have q := (div_le_one (Real.sqrt_pos.mpr (pos i hi))).mpr y
        nlinarith only [mul_le_mul_of_nonneg_left q lp.le, Real.sqrt_nonneg (i:ℝ)]) (by
        intro i hi
        linarith [Real.sqrt_le_sqrt (mem i hi).2.2.2]) (by
        intro i hi j hj ij
        have d : (i:ℝ)+l≤j := by exact_mod_cast ij
        have sr := Real.sqrt_pos.mpr (pos j hj)
        have sdiff : (l:ℝ)/Real.sqrt j ≤ 2*(Real.sqrt j-Real.sqrt i) := by
          apply (div_le_iff₀ sr).mpr
          nlinarith only [d,Real.sq_sqrt (pos i hi).le,Real.sq_sqrt (pos j hj).le,
            sq_nonneg (Real.sqrt j-Real.sqrt i)]
        linarith only [show (l:ℝ)*(1/Real.sqrt j) ≤ _ by simpa [div_eq_mul_inv] using sdiff])
    rw [← Finset.mul_sum] at H
    calc
      _ ≤ ((l.totient:ℝ)*(l+2*Real.sqrt b)) / l := (le_div_iff₀ lp).mpr (by linarith only [H])
      _ = _ := by ring
  · have H := by_residue hl s (fun _ => (l:ℝ)) (fun i => (l:ℝ)+i) (l+b) cop
        (by positivity) (fun i _ => by linarith [Nat.cast_nonneg (α:=ℝ) i])
        (fun i hi => by linarith [(mem i hi).2.2.2]) (by
          intro i hi j hj ij
          have h : (i:ℝ)+l≤j := by exact_mod_cast ij
          linarith)
    simp only [Finset.sum_const, nsmul_eq_mul] at H
    calc
      _ ≤ ((l.totient:ℝ)*(l+b)) / l := (le_div_iff₀ lp).mpr (by linarith only [H])
      _ = _ := by ring

/-- The number of reduced residues in an arbitrary real interval. -/

theorem cardinal_interval {q : ℕ} (qp : 0 < q) (s : Finset ℕ) {a b : ℝ}
    (ab : a ≤ b) (h : ∀ i ∈ s, i.Coprime q ∧ a ≤ (i:ℝ) ∧ (i:ℝ) ≤ b) : (s.card : ℝ) ≤ (q.totient:ℝ)/q * (b-a+q) := by
  have qr : 0 < (q:ℝ) := by exact_mod_cast qp
  have H := by_residue qp s (fun _ => (q:ℝ)) (fun i => (q:ℝ)+i-a) (b-a+q)
    (fun i hi => (h i hi).1) (by linarith)
    (fun i hi => by linarith [(h i hi).2.1]) (fun i hi => by linarith [(h i hi).2.2]) (by
      intro i hi j hj sep
      have : (i:ℝ)+q ≤ j := by exact_mod_cast sep
      linarith)
  simp only [Finset.sum_const, nsmul_eq_mul] at H
  calc
    _ ≤ (q.totient:ℝ)*(b-a+q)/q := (le_div_iff₀ qr).mpr H
    _ = _ := by ring

end Erdos402.SectionFive.Weights

namespace Erdos402.SectionFive.WeightedSum


theorem sum_triangles_to {q : ℕ} (qp : 0 < q) {U a b : ℝ} (up : 0<U) (ap : 0<a)
    (bp : 0<b) (size : a ≤ 4*b) (s : Finset ℕ) (count : ℕ → ℕ)
    (support : ∀ i ∈ s, 0 < i ∧ i.Coprime q ∧ (99/100:ℝ)*a ≤ i ∧ (i:ℝ)≤b)
    (bound : ∀ i ∈ s, (count i : ℝ) ≤
      1.01/4*((q.totient:ℝ)/q)^2*(U/Real.sqrt i+q)*(U/Real.sqrt i+2*q)) : let r := (q.totient:ℝ)/q
(∑ i ∈ s, (count i:ℝ)) ≤ 1.01/4*r^3*
  (U^2*(Real.log (3*b/a)+q) + 3*q*U*(2*Real.sqrt b+q) + 2*(q:ℝ)^2*(b+q)) := by
  intro r
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨recip,root,num⟩ := Weights.cofactor_bounds qp ap bp size s support
  change _ ≤ r*_ at recip root num
  have est := calc
    (∑ i ∈ s, (count i:ℝ)) ≤ ∑ i ∈ s, 1.01/4*r^2 *
      (U^2*(1/(i:ℝ)) + (3*(q:ℝ)*U)*(1/Real.sqrt i) + 2*(q:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro i hi
        refine (bound i hi).trans_eq ?_
        change 1.01/4*r^2*_ * _ = _
        have ip : 0 < (i:ℝ) := by exact_mod_cast (support i hi).1
        have sr := Real.sqrt_pos.mpr ip
        have sq : (U/Real.sqrt i)^2 = U^2/i := by rw [div_pow,Real.sq_sqrt ip.le]
        linear_combination (1.01/4*r^2)*sq
    _ = 1.01/4*r^2*(U^2*(∑ i ∈ s, (1:ℝ)/i) +
        (3*(q:ℝ)*U)*(∑ i ∈ s, (1:ℝ)/Real.sqrt i) + 2*(q:ℝ)^2*s.card) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
        ring
    _ ≤ 1.01/4*r^2*(U^2*(r*(Real.log (3*b/a)+q)) +
        (3*(q:ℝ)*U)*(r*(2*Real.sqrt b+q)) + 2*(q:ℝ)^2*(r*(b+q))) := by gcongr
  exact est.trans_eq (by ring)


theorem sum_triangles :
  let localWeightedSumCore (q : ℕ) (U a : ℝ) : ℝ :=
    let r := (q.totient : ℝ)/q
    1.01/4 * r^3 *
      (U^2*(Real.log (3*(U^2/4)/a)+q) + 3*q*U*(U+q) + 2*q^2*(U^2/4+q))
  ∀ {q : ℕ} (_qp : 0 < q) {U a : ℝ} (_up : 0<U) (_ap : 0<a)
      (_size : a ≤ U^2) (s : Finset ℕ) (count : ℕ → ℕ)
      (_support : ∀ i ∈ s, 0 < i ∧ i.Coprime q ∧ (99/100:ℝ)*a ≤ i ∧ (i:ℝ)≤U^2/4)
      (_bound : ∀ i ∈ s, (count i : ℝ) ≤
        1.01/4*((q.totient:ℝ)/q)^2*(U/Real.sqrt i+q)*(U/Real.sqrt i+2*q)),
    (∑ i ∈ s, (count i:ℝ)) ≤ localWeightedSumCore q U a := by
  intro localWeightedSumCore q qp U a up ap size s count support bound
  have h := sum_triangles_to qp up ap (show 0<U^2/4 by positivity)
    (show a ≤ 4*(U^2/4) by linarith) s count support bound
  have sqr : 2 * Real.sqrt (U^2/4) = U := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq up.le]
    norm_num; ring
  simpa only [sqr,localWeightedSumCore] using h

/-- If q=6, the spacing of reduced residues eliminates the singleton tail
entirely. This leaves room for the 0.51 error on page 20. -/

theorem core_six :
  let localWeightedSumCore (q : ℕ) (U a : ℝ) : ℝ :=
    let r := (q.totient : ℝ)/q
    1.01/4 * r^3 *
      (U^2*(Real.log (3*(U^2/4)/a)+q) + 3*q*U*(U+q) + 2*q^2*(U^2/4+q))
  ∀ {U a : ℝ} (_big : 100 ≤ U) (_ap : 0<a),
    localWeightedSumCore 6 U a ≤ 1.01/108*U^2*Real.log (3*U^2/a) + 0.51*U^2 := by
  intro localWeightedSumCore U a big ap
  have up : 0 < U := by linarith
  have logle : Real.log (3*(U^2/4)/a) ≤ Real.log (3*U^2/a) := by
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ ap.le
    nlinarith only [sq_nonneg U]
  have tot : Nat.totient 6 = 2 := by decide
  unfold localWeightedSumCore
  rw [tot]
  norm_num only [Nat.cast_ofNat]
  have extra := mul_le_mul_of_nonneg_right logle (sq_nonneg U)
  nlinarith only [extra, sq_nonneg (U-100),big]

end Erdos402.SectionFive.WeightedSum

namespace Erdos402.SectionFive.Lemma51

open Erdos402.SectionFive.Geometry


private theorem supported :
  let localGeometryCofactors (n W D q U : ℕ) : Finset ℕ :=
    (Finset.Icc 1 U).filter (fun l => n-W ≤ l*D^2 ∧ q.Coprime l)
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  ∀ {n K D q l L : ℕ} {W : ℝ} (__np : 0<n) (_dp : 0<D)
      (_kp : (K:ℝ)≤W) (_thin : W≤(1/100:ℝ)*n)
      (_lp : l ∈ localGeometryCofactors n K D q L),
    0 < l ∧ l.Coprime q ∧ (99/100:ℝ)*localLemma51Ratio n D ≤ l := by
  intro localGeometryCofactors localLemma51Ratio n K D q l L W _np dp kp thin lp
  have ⟨h,cut,cp⟩ := Finset.mem_filter.mp lp
  obtain ⟨lo,_⟩ := Finset.mem_Icc.mp h
  have kr : K ≤ n := by exact_mod_cast (show (K:ℝ)≤n by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have cutR : (n:ℝ)-K ≤ l*(D:ℝ)^2 := by
    rw [← Nat.cast_sub kr]
    exact_mod_cast cut
  refine ⟨lo,cp.symm,?_⟩
  have lr : 1≤(l:ℝ) := by exact_mod_cast lo
  have dd : 0<(D:ℝ)^2 := by exact_mod_cast (show 0<D^2 by positivity)
  unfold localLemma51Ratio
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤99/100)]
  apply max_le (by linarith)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ dd).mpr
  linarith

/-- The triangle estimate at one cofactor in either sieve. -/

theorem layer_bound :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n K D q l : ℕ} {W : ℝ}
      (_np : 0<n) (_lp : 0<l) (_qp : 0<q) (_kp : (K:ℝ)≤W)
      (_thin : W≤(1/100:ℝ)*n),
    ((localGeometryLayer n K D q l).card : ℝ) ≤ 1.01/4*((q.totient:ℝ)/q)^2*
      ((W/Real.sqrt n)/Real.sqrt l+q)*((W/Real.sqrt n)/Real.sqrt l+2*q) := by
  intro localGeometryLayer n K D q l W np lp qp kp thin
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have lr : 0<(l:ℝ) := by exact_mod_cast lp
  have w0 := (Nat.cast_nonneg K (α:=ℝ)).trans kp
  have kn : K≤n := by exact_mod_cast (show (K:ℝ)≤n by linarith)
  have h := Triangle.factor_pairs_card_le (S:=localGeometryLayer n K D q l) (N:=(n:ℝ)) (x:=(n:ℝ)-W)
    nr lr (by linarith) (by linarith) qp (by
      rintro ⟨x,y⟩ hz
      change (x,y)∈ ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter _ at hz
      obtain ⟨_,xy,low,top,cp⟩ := Finset.mem_filter.mp hz
      change q.Coprime (l*x*y) at cp
      rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at cp
      refine ⟨xy,by exact_mod_cast top,?_,cp.1.2,cp.2⟩
      have lowR : ((n-K:ℕ):ℝ)≤(l:ℝ)*x*y := by exact_mod_cast low
      rw [Nat.cast_sub kn] at lowR
      linarith)
  dsimp only at h
  rw [sub_sub_cancel,Real.sqrt_mul nr.le,← div_div] at h
  exact h


private theorem small_sum :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  let localGeometryCofactors (n W D q U : ℕ) : Finset ℕ :=
    (Finset.Icc 1 U).filter (fun l => n-W ≤ l*D^2 ∧ q.Coprime l)
  let localWeightedSumCore (q : ℕ) (U a : ℝ) : ℝ :=
    let r := (q.totient : ℝ)/q
    1.01/4 * r^3 *
      (U^2*(Real.log (3*(U^2/4)/a)+q) + 3*q*U*(U+q) + 2*q^2*(U^2/4+q))
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  ∀ {n K D q : ℕ} {W : ℝ}
      (_np : 0<n) (_dp : 0<D) (_qp : 0<q) (_kp : (K:ℝ)≤W) (_thin : W≤(1/100:ℝ)*n)
      (_up : 0<W/Real.sqrt n) (_size : localLemma51Ratio n D ≤ (W/Real.sqrt n)^2),
    let U := W/Real.sqrt n
    let L := ⌊U^2/4⌋₊
    (∑ l ∈ localGeometryCofactors n K D q L, ((localGeometryLayer n K D q l).card:ℝ)) ≤ localWeightedSumCore q U (localLemma51Ratio n D) := by
  intro localGeometryLayer localGeometryCofactors localWeightedSumCore localLemma51Ratio n K D q W np dp qp kp thin up size U L
  apply WeightedSum.sum_triangles qp up (lt_of_lt_of_le zero_lt_one (le_max_left ..)) size
  · intro l hl
    obtain ⟨pos,cp,cut⟩ := supported np dp kp thin hl
    have top := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
    exact ⟨pos,cp,cut,(by exact_mod_cast top : (l:ℝ)≤L).trans (Nat.floor_le (by positivity))⟩
  · intro l hl
    exact layer_bound np (supported np dp kp thin hl).1 qp kp thin


private theorem unit_sq {n : ℕ} (_np : 0<n) (W : ℝ) : (W/Real.sqrt n)^2 = W^2/n := by
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]


private theorem endpoints {n : ℕ} {W : ℝ} (np : 0<n) (wp : 0<W) (thin : W≤(1/100:ℝ)*n) : ⌊W⌋₊ < n ∧ ⌊(W/Real.sqrt n)^2/4⌋₊ ≤ n := by
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have wn : W≤n := by linarith
  have sq := mul_self_le_mul_self wp.le wn
  constructor
  · exact_mod_cast (Nat.floor_le wp.le).trans_lt (show W < (n:ℝ) by linarith)
  · apply Nat.floor_le_of_le
    rw [unit_sq np]
    apply (div_le_iff₀ (by norm_num)).mpr
    apply (div_le_iff₀ nr).mpr
    nlinarith only [sq,sq_nonneg (n:ℝ)]

/-- The triangle sum with its singleton tail kept explicit. -/

theorem linear_with_tail :
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localWeightedSumCore (q : ℕ) (U a : ℝ) : ℝ :=
    let r := (q.totient : ℝ)/q
    1.01/4 * r^3 *
      (U^2*(Real.log (3*(U^2/4)/a)+q) + 3*q*U*(U+q) + 2*q^2*(U^2/4+q))
  let localLemma51Linear (n D q : ℕ) (W : ℝ) : ℕ :=
    ∑ m ∈ (Finset.Icc (n-⌊W⌋₊) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  ∀ {n D q : ℕ} {W : ℝ} (_np : 0<n) (_dp : 0<D) (_qp : 0<q)
      (_wp : 0<W) (_thin : W≤(1/100:ℝ)*n)
      (_size : localLemma51Ratio n D ≤ (W/Real.sqrt n)^2),
    (localLemma51Linear n D q W:ℝ) ≤ localWeightedSumCore q (W/Real.sqrt n) (localLemma51Ratio n D) +
       (q.totient:ℝ)/q*(3*((W/Real.sqrt n)^2/4)+q) := by
  intro localGeometryDivisorPairs localWeightedSumCore localLemma51Linear localLemma51Ratio n D q W np dp qp wp thin size
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  let localGeometryCofactors (n W D q U : ℕ) : Finset ℕ :=
    (Finset.Icc 1 U).filter (fun l => n-W ≤ l*D^2 ∧ q.Coprime l)
  let K := ⌊W⌋₊
  let U := W/Real.sqrt n
  let L := ⌊U^2/4⌋₊
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have kp : (K:ℝ)≤W := Nat.floor_le wp.le
  have usq : U^2 = W^2/n := unit_sq np W
  have ksq : (K:ℝ)^2 ≤ W^2 := by gcongr
  obtain ⟨short,_⟩ := endpoints np wp thin
  have E := sum_le_split (D:=D) (q:=q) (L:=L) (U:=K^2/n) short
    (by apply Nat.div_le_of_le_mul; nlinarith only [Nat.mul_self_le_mul_self short.le])
    (fun _ => layer_cofactor_le short) (by
      intro l high
      have highR : U^2/4 < (l:ℝ) := (Nat.floor_lt (by positivity)).mp high
      rw [usq] at highR
      have h := (div_lt_iff₀ (show (0:ℝ)<4 by norm_num)).mp highR
      have h' := (div_lt_iff₀ nr).mp h
      apply layer_card_le_one short (Nat.zero_le _ |>.trans_lt high)
      exact_mod_cast (show (K:ℝ)^2 < 4*n*l by nlinarith only [h',ksq]))
  let tail := (Finset.Ioc L (K^2/n)).filter q.Coprime
  have T := Weights.cardinal_interval qp tail (a:=U^2/4) (b:=U^2) (by nlinarith only [sq_nonneg U]) (by
    intro i hi
    obtain ⟨box,hc⟩ := Finset.mem_filter.mp hi
    obtain ⟨bot,top⟩ := Finset.mem_Ioc.mp box
    have z := (Nat.le_div_iff_mul_le np).mp top
    have z' : (i:ℝ)*n ≤ (K:ℝ)^2 := by exact_mod_cast z
    exact ⟨hc.symm, ((Nat.floor_lt (by positivity)).mp bot).le,
      usq ▸ (le_div_iff₀ nr).mpr (z'.trans ksq)⟩)
  have S := small_sum np dp qp kp thin (show 0<U by dsimp [U]; positivity) size
  have castE : (localLemma51Linear n D q W:ℝ) ≤
      (∑ l ∈ localGeometryCofactors n K D q L, ((localGeometryLayer n K D q l).card:ℝ)) + tail.card := by
    exact_mod_cast E
  rw [show U^2-U^2/4+(q:ℝ) = 3*(U^2/4)+q by ring] at T
  exact castE.trans (add_le_add S T)

/-- The strengthened modulus-six inequality on p. 20. Odd coprime factors
are at least two apart, so every nonempty cofactor already lies in the small sum. -/

theorem linear_six :
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localLemma51Linear (n D q : ℕ) (W : ℝ) : ℕ :=
    ∑ m ∈ (Finset.Icc (n-⌊W⌋₊) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  ∀ {n D : ℕ} {W : ℝ} (_np : 0<n) (_dp : 0<D)
      (_wp : 0<W) (_thin : W≤(1/100:ℝ)*n) (_big : 100≤W/Real.sqrt n)
      (_size : localLemma51Ratio n D ≤ (W/Real.sqrt n)^2),
    (localLemma51Linear n D 6 W:ℝ) ≤ 1.01/108*(W/Real.sqrt n)^2*
      Real.log (3*(W/Real.sqrt n)^2/localLemma51Ratio n D) + 0.51*(W/Real.sqrt n)^2 := by
  intro localGeometryDivisorPairs localLemma51Linear localLemma51Ratio n D W np dp wp thin big size
  let K := ⌊W⌋₊
  let U := W/Real.sqrt n
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have kp : (K:ℝ)≤W := Nat.floor_le wp.le
  have ksq : (K:ℝ)^2 ≤ W^2 := by gcongr
  obtain ⟨short,top⟩ := endpoints np wp thin
  have E := sum_eq_supported_layers (q:=6) (D:=D) short top (by
    intro l lp pop
    have z := (Nat.le_div_iff_mul_le (show 0<4*n by omega)).mp (layer_six_cofactor_le short lp pop)
    apply Nat.le_floor
    rw [unit_sq np W]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    apply (le_div_iff₀ nr).mpr
    have zr : (l:ℝ)*(4*n) ≤ (K:ℝ)^2 := by exact_mod_cast z
    nlinarith)
  have S := small_sum np dp (q:=6) (by decide) kp thin (show 0<U by dsimp [U]; positivity) size
  change (↑(∑ m ∈ _, (localGeometryDivisorPairs n D m).card) : ℝ) ≤ _
  rw [E, Nat.cast_sum]
  exact S.trans (WeightedSum.core_six big (lt_of_lt_of_le zero_lt_one (le_max_left ..)))

end Erdos402.SectionFive.Lemma51

namespace Erdos402.SectionFive.Lemma51

open OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- All geometric conditions for the large-height branch, with any window
between G and 2G. This is where the hypotheses of the original H3 enter. -/

theorem large_width :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  ∀ {n D : ℕ} {W : ℝ} (_hn : 2220000600000 < n)
      (_large : (n:ℝ)<localWidth n*D) (_low : localWidth n≤W) (_high : W≤2*localWidth n),
    0<n ∧ 0<D ∧ 0<W ∧ W≤(1/100:ℝ)*n ∧ 100≤W/Real.sqrt n ∧ localLemma51Ratio n D≤(W/Real.sqrt n)^2 := by
  intro localWidth localLemma51Ratio n D W hn large low high
  have nh : 2220000000000 < n := by omega
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨gp,thin,_⟩ := paperWidth_bounds nh
  change 0<localWidth n at gp
  change 1000*localWidth n≤n at thin
  have five := paperWidth_five_sqrt nh
  change 5*(n:ℝ)≤localWidth n*Real.sqrt (localWidth n) at five
  have geom : 25*(n:ℝ)^2≤(localWidth n)^3 := by
    have sq := mul_self_le_mul_self (by positivity) five
    nlinarith only [sq,mul_le_mul_of_nonneg_left (Real.sq_sqrt gp.le).le (sq_nonneg (localWidth n))]
  have geom' : 25000*(n:ℝ) ≤ (localWidth n)^2 := by
    apply le_of_mul_le_mul_right (a:= (n:ℝ)) _ nr
    nlinarith only [geom,mul_le_mul_of_nonneg_right thin (sq_nonneg (localWidth n))]
  have dp : 0<D := by
    by_contra! h
    have e : D=0 := by omega
    simp [e] at large
    linarith
  have dr : 0<(D:ℝ) := by exact_mod_cast dp
  have ws := (sq_le_sq₀ gp.le (gp.le.trans low)).mpr low
  have wu : 100*Real.sqrt n ≤ W := by
    apply (sq_le_sq₀ (by positivity) (gp.le.trans low)).mp
    nlinarith only [geom',ws,Real.sq_sqrt nr.le,nr]
  have size : (n:ℝ)^2 ≤ (W*(D:ℝ))^2 := by
    apply (sq_le_sq₀ nr.le (by have := gp.trans_le low; positivity)).mpr
    exact large.le.trans (mul_le_mul_of_nonneg_right low dr.le)
  refine ⟨by omega,dp,gp.trans_le low,by linarith,(le_div_iff₀ (Real.sqrt_pos.mpr nr)).mpr wu,?_⟩
  rw [div_pow,Real.sq_sqrt nr.le]
  apply max_le
  · apply (le_div_iff₀ nr).mpr
    nlinarith only [geom',ws,nr]
  · apply (div_le_div_iff₀ (sq_pos_of_pos dr) nr).mpr
    nlinarith only [size]


private theorem scaled_core :
  let localWeightedSumCore (q : ℕ) (U a : ℝ) : ℝ :=
    let r := (q.totient : ℝ)/q
    1.01/4 * r^3 *
      (U^2*(Real.log (3*(U^2/4)/a)+q) + 3*q*U*(U+q) + 2*q^2*(U^2/4+q))
  ∀ {q : ℕ} {U a : ℝ} (_up : 100 ≤ U) (_ap : 0<a),
    let r := (q.totient:ℝ)/q
    localWeightedSumCore q U a + r*(3*(U^2/4)+q) ≤
      1.01/4*r^3*U^2*Real.log (3*U^2/a) +
      (1.01/4*r^3*(q + 3*q*(1+q/100) + 2*q^2*(1/4+q/10000)) +
        r*(3/4+q/10000))*U^2 := by
  intro localWeightedSumCore q U a up ap r
  have r0 : 0≤r := by dsimp [r]; positivity
  have qr : 0≤(q:ℝ) := by positivity
  have un : 0≤U := by linarith
  have uu : 10000≤U^2 := by nlinarith only [sq_nonneg (U-100),up]
  have lgle : Real.log (3*(U^2/4)/a) ≤ Real.log (3*U^2/a) := by
    apply Real.log_le_log (by
      have pos : 0<U := by linarith
      positivity)
    apply div_le_div_of_nonneg_right _ ap.le
    nlinarith only [sq_nonneg U]
  have su : U ≤ U^2/100 := by nlinarith only [mul_nonneg un (sub_nonneg.mpr up)]
  have sum : U*(U+q) ≤ (1+(q:ℝ)/100)*U^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right su qr]
  have fixed : (q:ℝ) ≤ (q:ℝ)/10000*U^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left uu qr]
  have tail : 3*(U^2/4)+(q:ℝ) ≤ (3/4+(q:ℝ)/10000)*U^2 := by linarith
  change 1.01/4*r^3*(U^2*(Real.log (3*(U^2/4)/a)+q)+3*q*U*(U+q)+2*(q:ℝ)^2*(U^2/4+q)) + _ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left lgle (show 0≤r^3*U^2 by positivity),
    mul_le_mul_of_nonneg_left sum (show 0≤r^3*q by positivity),
    mul_le_mul_of_nonneg_left fixed (show 0≤r^3*(q:ℝ)^2 by positivity),mul_le_mul_of_nonneg_left tail r0]

/-- The four constants for the mixed term, pp. 33–34, on the real endpoint G. -/

theorem four_at_width :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localLemma51Linear (n D q : ℕ) (W : ℝ) : ℕ :=
    ∑ m ∈ (Finset.Icc (n-⌊W⌋₊) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  ∀ {n D : ℕ} (_hn : 2220000600000<n) (_large : (n:ℝ)<localWidth n*D),
    let G := localWidth n
    let V := G^2/(n:ℝ)
    let logFactor := Real.log (3*V/localLemma51Ratio n D)
    (localLemma51Linear n D 1 G:ℝ) ≤ 1.01/4*V*logFactor + 4.01*V ∧
    (localLemma51Linear n D 2 G:ℝ) ≤ 1.01/32*V*logFactor + 1.3*V ∧
    (localLemma51Linear n D 3 G:ℝ) ≤ 2.02/27*V*logFactor + 4.5*V ∧
    (localLemma51Linear n D 6 G:ℝ) ≤ 1.01/108*V*logFactor + 0.51*V := by
  intro localWidth localGeometryDivisorPairs localLemma51Linear localLemma51Ratio n D hn large
  let localWeightedSumCore (q : ℕ) (U a : ℝ) : ℝ :=
    let r := (q.totient : ℝ)/q
    1.01/4 * r^3 *
      (U^2*(Real.log (3*(U^2/4)/a)+q) + 3*q*U*(U+q) + 2*q^2*(U^2/4+q))
  have localLemma51Linear_with_tail :
    ∀ {n D q : ℕ} {W : ℝ} (np : 0<n) (dp : 0<D) (qp : 0<q)
        (wp : 0<W) (thin : W≤(1/100:ℝ)*n)
        (size : localLemma51Ratio n D ≤ (W/Real.sqrt n)^2),
      (localLemma51Linear n D q W:ℝ) ≤ localWeightedSumCore q (W/Real.sqrt n) (localLemma51Ratio n D) +
         (q.totient:ℝ)/q*(3*((W/Real.sqrt n)^2/4)+q) := @Erdos402.SectionFive.Lemma51.linear_with_tail
  have localLemma51Large_width :
    ∀ {n D : ℕ} {W : ℝ} (hn : 2220000600000 < n)
        (large : (n:ℝ)<localWidth n*D) (low : localWidth n≤W) (high : W≤2*localWidth n),
      0<n ∧ 0<D ∧ 0<W ∧ W≤(1/100:ℝ)*n ∧ 100≤W/Real.sqrt n ∧ localLemma51Ratio n D≤(W/Real.sqrt n)^2 := @Erdos402.SectionFive.Lemma51.large_width
  dsimp only
  have nh : 2220000000000 < n := by omega
  have gp := (paperWidth_bounds nh).1
  change 0<localWidth n at gp
  obtain ⟨np,dp,wp,thin,big,size⟩ := localLemma51Large_width hn large (le_refl _) (by linarith : localWidth n≤2*localWidth n)
  let U := localWidth n/Real.sqrt n
  have ap : 0<localLemma51Ratio n D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have sq : U^2 = localWidth n^2/(n:ℝ) := by dsimp [U]; rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have get (q : ℕ) (pos : 0<q) := (localLemma51Linear_with_tail np dp pos wp thin size).trans (scaled_core (q:=q) big ap)
  rw [← sq]
  have u0 := sq_nonneg U
  have h1 := get 1 (by decide)
  have h2 := get 2 (by decide)
  have h3 := get 3 (by decide)
  have t1 : Nat.totient 1 = 1 := by decide
  have t2 : Nat.totient 2 = 1 := by decide
  have t3 : Nat.totient 3 = 2 := by decide
  dsimp [U] at *
  norm_num [t1,t2,t3] at h1 h2 h3
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h1,u0]
  · linarith only [h2,u0]
  · linarith only [h3,u0]
  · exact linear_six np dp wp thin big size

end Erdos402.SectionFive.Lemma51

namespace Erdos402.SectionFive.Special

open Finset


private lemma cells_count :
  let localSpecialCells (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
    (range (k+1)).sigma (fun s => range ((s+1)/2))
  ∀ (k : ℕ),
    4 * (localSpecialCells k).card + (k+1)%2 = (k+1)^2 := by
  intro localSpecialCells k
  simp only [localSpecialCells, card_sigma, card_range]
  induction k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ, Nat.mul_add]
    ring_nf at *
    omega

/-- The exact integer-triangle estimate for strictly ordered pairs. It
retains the diagonal correction at both inclusive endpoints. -/

theorem strict_triangle {S : Finset (ℕ × ℕ)} {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, z.1 < z.2 ∧ (z.2 : ℝ) ≤ R ∧ 2*R - z.1 - z.2 ≤ H) : 4 * (S.card : ℝ) ≤ (H+1)^2 := by
  let localSpecialCells (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
    (range (k+1)).sigma (fun s => range ((s+1)/2))
  have localSpecialCells_count :
    ∀ (k : ℕ),
      4 * (localSpecialCells k).card + (k+1)%2 = (k+1)^2 := @Erdos402.SectionFive.Special.cells_count
  let F := ⌊R⌋₊
  let k := ⌊H⌋₊
  have bounds {z} (hz : z ∈ S) : z.1 < z.2 ∧ z.2 ≤ F ∧ (F-z.1)+(F-z.2) ≤ k := by
    obtain ⟨lt, le, d⟩ := hS z hz
    have le' : z.2 ≤ F := Nat.le_floor le
    refine ⟨lt, le', Nat.le_floor ?_⟩
    rw [Nat.cast_add, Nat.cast_sub (lt.le.trans le'), Nat.cast_sub le']
    have hF : (F : ℝ) ≤ R := Nat.floor_le hR
    linarith
  let code (z : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨(F-z.1)+(F-z.2), F-z.2⟩
  have inj : S.card ≤ (localSpecialCells k).card := by
    apply card_le_card_of_injOn code
    · intro z hz
      obtain ⟨h₁,h₂,h₃⟩ := bounds hz
      apply mem_sigma.mpr
      simp only [mem_range, code]
      omega
    · intro a ha b hb he
      obtain ⟨la,ua,_⟩ := bounds ha
      obtain ⟨lb,ub,_⟩ := bounds hb
      have X := congrArg Sigma.fst he
      have Y := congrArg (fun z => z.2) he
      dsimp [code] at X Y
      exact Prod.ext (by omega) (by omega)
  have bound : 4*S.card ≤ (k+1)^2 := by have := localSpecialCells_count k; omega
  calc
    4*(S.card:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast bound
    _ ≤ _ := by gcongr; exact Nat.floor_le hH

/-- A cofactor triangle with its precise curved boundary. -/

theorem factor_triangle {S : Finset (ℕ × ℕ)} {N W q : ℝ} (hN : 0 < N)
    (hq : 0 < q) (hW : 0 ≤ W) (hWN : W < N)
    (hS : ∀ z ∈ S, z.1 < z.2 ∧ q * (z.2:ℝ)^2 ≤ N ∧ N-W ≤ q*z.1*z.2) : 4*(S.card:ℝ) ≤ (2*(Real.sqrt (N/q) - Real.sqrt ((N-W)/q)) + 1)^2 := by
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  have localWidth : 0 ≤ 2*(Real.sqrt (N/q) - Real.sqrt ((N-W)/q)) := by
    have := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (show N-W ≤ N by linarith) hq.le)
    linarith
  apply strict_triangle (R := Real.sqrt (N/q)) (Real.sqrt_nonneg _) localWidth
  intro z hz
  obtain ⟨lt,cap,prod⟩ := hS z hz
  obtain ⟨a,b⟩ := z
  simp only at lt cap prod ⊢
  have le : (b:ℝ) ≤ Real.sqrt (N/q) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    apply (le_div_iff₀ hq).mpr
    linarith
  have sq := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hWN.le) hq.le)
  have p : (N-W)/q ≤ (a:ℝ)*b := by
    apply (div_le_iff₀ hq).mpr
    linarith
  have bound : (2 * Real.sqrt ((N-W)/q))^2 ≤ ((a:ℝ)+b)^2 := by
    nlinarith [sq_nonneg ((a:ℝ)-b)]
  have am := (sq_le_sq₀ (by positivity) (by positivity)).mp bound
  exact ⟨lt, le, by linarith⟩

/-- Upper bound on the length of the cofactor interval for two consecutive
factors. The constant 4/27 is the maximum of (t-1)/t³ for t≥1. -/

theorem adjacent_interval_length {N W b : ℝ} (hW : 0 < W) (hWN : W < N)
    (hbelow : N / W ≤ b) : N / b^2 - (N-W)/(b*(b-1)) ≤ (4/27) * W^3 / N^2 / (1-W/N) := by
  have hN := hW.trans hWN
  have one : 1 < N/W := (lt_div_iff₀ hW).mpr (by linarith)
  have hb := one.trans_le hbelow
  have b0 : 0 < b := by linarith
  have b1 : 0 < b-1 := by linarith
  have d : 0 < 1-W/N := by have := (div_lt_one hN).mpr hWN; linarith
  have below := (div_le_iff₀ hW).mp hbelow
  have mx : (W*b-N)/b^3 ≤ 4/27 * W^3/N^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sq_nonneg (2*(W*b)-3*N)) (show 0 ≤ W*b+3*N by positivity)]
  have factor : 1-W/N ≤ (b-1)/b := by
    apply (le_div_iff₀ b0).mpr
    field_simp
    linarith
  have fpos : 0 ≤ 4/27 * W^3 / N^2 := by positivity
  calc
    N / b^2 - (N-W)/(b*(b-1)) = ((W*b-N)/b^3) / ((b-1)/b) := by field_simp; ring
    _ ≤ (4/27 * W^3/N^2) / ((b-1)/b) := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left fpos d factor

/-- Count integer columns of a strip with column-dependent lower endpoints. -/

private theorem strip_card {S : Finset (ℕ × ℕ)} {A L C : ℝ} (f : ℕ → ℝ)
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hs : ∀ z ∈ S, A ≤ z.1 ∧ (z.1 : ℝ) ≤ A+L ∧ f z.1 ≤ z.2 ∧ (z.2 : ℝ) ≤ f z.1 + C) : (S.card:ℝ) ≤ (L+1)*(C+1) := by
  let enc (z : ℕ × ℕ) := (z.1-⌈A⌉₊, z.2-⌈f z.1⌉₊)
  have cardle : S.card ≤ ((range (⌊L⌋₊+1)) ×ˢ (range (⌊C⌋₊+1))).card := by
    apply card_le_card_of_injOn enc
    · intro z hz
      obtain ⟨a,b,c,d⟩ := hs z hz
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))⟩
      · dsimp [enc]
        rw [Nat.cast_sub (Nat.ceil_le.mpr a)]
        linarith [Nat.le_ceil A]
      · dsimp [enc]
        rw [Nat.cast_sub (Nat.ceil_le.mpr c)]
        linarith [Nat.le_ceil (f z.1)]
    · intro a ha b hb eq
      obtain ⟨a₁,_,a₂,_⟩ := hs a ha
      obtain ⟨b₁,_,b₂,_⟩ := hs b hb
      have x := congrArg Prod.fst eq
      have y := congrArg Prod.snd eq
      dsimp [enc] at x y
      have aa := Nat.ceil_le.mpr a₁
      have bb := Nat.ceil_le.mpr b₁
      have Aeq : a.1 = b.1 := by omega
      have aa' := Nat.ceil_le.mpr a₂
      have bb' := Nat.ceil_le.mpr b₂
      rw [Aeq] at y aa'
      exact Prod.ext Aeq (by omega)
  simp only [card_product,card_range] at cardle
  calc
    (S.card:ℝ) ≤ ((⌊L⌋₊:ℝ)+1)*((⌊C⌋₊:ℝ)+1) := by exact_mod_cast cardle
    _ ≤ _ := by gcongr <;> apply Nat.floor_le <;> assumption

/-- Large cofactors grouped by upper factor rather than cofactor. In a
pair (b,q), b is the upper factor, q the cofactor, and the lower factor is b−1. -/

theorem large_adjacent_card {S : Finset (ℕ × ℕ)} {N W : ℝ} (hW : 0 < W) (hWN : W < N)
    (hs : ∀ z ∈ S, W^2/(4*N) < z.2 ∧ (z.2:ℝ)*z.1^2 ≤ N ∧ N-W ≤ (z.2:ℝ)*z.1*(z.1-1:ℝ)) : (S.card:ℝ) ≤ (N/W+1)*(4/27 * W^3/N^2/(1-W/N) + 1) := by
  have hN := hW.trans hWN
  have d : 0 < 1-W/N := by have := (div_lt_one hN).mpr hWN; linarith
  apply strip_card (A := N/W) (L := N/W) (fun b => (N-W)/((b:ℝ)*(b-1))) (by positivity)
    (by positivity)
  intro z hz
  obtain ⟨cut,cap,prod⟩ := hs z hz
  let b := (z.1:ℝ)
  let q := (z.2:ℝ)
  change W^2/(4*N) < q at cut
  change q*b^2 ≤ N at cap
  change N-W ≤ q*b*(b-1) at prod
  have b0 : 0 ≤ b := by positivity
  have q0 : 0 < q := lt_trans (by positivity) cut
  have b1 : 1 < b := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg q0.le b0) (sub_nonpos.mpr h)
    linarith
  have below : N/W ≤ b := by
    apply (div_le_iff₀ hW).mpr
    have P := mul_le_mul_of_nonneg_right prod b0
    have Q := mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr b1.le)
    nlinarith only [P,Q]
  have above : b ≤ N/W+N/W := by
    have C := (div_lt_iff₀ (show 0 < 4*N by positivity)).mp cut
    have P := mul_le_mul_of_nonneg_right C.le (sq_nonneg b)
    have Q := mul_le_mul_of_nonneg_right cap (show 0 ≤ 4*N by positivity)
    have sq : (b*W)^2 ≤ (2*N)^2 := by nlinarith only [P,Q]
    have u := (sq_le_sq₀ (mul_nonneg b0 hW.le) (by positivity)).mp sq
    have v := (le_div_iff₀ hW).mpr u
    rw [← add_div, ← two_mul]
    exact v
  have bpos : 0 < b := by linarith
  have pos : 0 < b*(b-1) := mul_pos bpos (sub_pos.mpr b1)
  have lo : (N-W)/(b*(b-1)) ≤ q := by apply (div_le_iff₀ pos).mpr; linarith
  have hi : q ≤ N/b^2 := (le_div_iff₀ (sq_pos_of_pos bpos)).mpr cap
  exact ⟨below,above,lo,by have := adjacent_interval_length hW hWN below; change q ≤ _; linarith⟩

/-- Retaining the window dependence of the curvature loss keeps the
logarithmic term uniform for the paper's three choices of window. -/

theorem curvature {N W q : ℝ} (hN : 0 < N) (hq : 0 < q) (hW : 0 ≤ W) (thin : 5*W ≤ N) : 2*(Real.sqrt (N/q) - Real.sqrt ((N-W)/q)) ≤
  (1 + W/(3*N)) * (W / Real.sqrt (N*q)) := by
  let s := W/N
  let r := Real.sqrt (1-s)
  let R := Real.sqrt (N/q)
  have hs : 0 ≤ s := div_nonneg hW hN.le
  have st : s ≤ 1/5 := (div_le_iff₀ hN).mpr (by linarith)
  have rs : r^2 = 1-s := Real.sq_sqrt (by linarith)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have lower : 1-3*s/5 ≤ r := by
    apply (sq_le_sq₀ (by linarith) rp).mp
    nlinarith only [rs, mul_nonneg hs (show 0 ≤ 1/5-s by linarith), hs]
  have ratio : 2 ≤ (1+s/3)*(1+r) := by
    have P := mul_le_mul_of_nonneg_left lower (show 0 ≤ 1+s/3 by positivity)
    nlinarith only [P, mul_nonneg hs (show 0 ≤ 1/5-s by linarith), hs]
  have ru : r ≤ 1 := by nlinarith [sq_nonneg (r-1)]
  have curve := mul_le_mul_of_nonneg_right ratio (sub_nonneg.mpr ru)
  have cr : 2*(1-r) ≤ (1+s/3)*s := by
    nlinarith only [curve, rs, congrArg (fun z => s*z) rs]
  have rN : R^2 * q = N := (eq_div_iff hq.ne').mp (Real.sq_sqrt (by positivity))
  have sN : s * N = W := (div_mul_cancel₀ _ hN.ne')
  have RR : Real.sqrt ((N-W)/q) = R*r := by
    unfold R r
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp [s]
    field_simp
  have den : Real.sqrt (N*q) = R*q := by
    rw [show N*q = (N/q)*q^2 by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le]
  have rp' : 0 < R := Real.sqrt_pos.mpr (by positivity)
  rw [RR,den, ← mul_div_assoc, le_div_iff₀ (mul_pos rp' hq)]
  change 2*(R-R*r)*(R*q) ≤ _
  have scale := mul_le_mul_of_nonneg_right cr hN.le
  rw [show W/(3*N) = s/3 by dsimp [s]; ring]
  calc
    2*(R-R*r)*(R*q) = 2*(1-r)*(R^2*q) := by ring
    _ = 2*(1-r)*N := by rw [rN]
    _ ≤ (1+s/3)*s*N := scale
    _ = (1+s/3)*W := by rw [mul_assoc,sN]

/-- Harmonic numbers past 16 with the endpoint constant needed for
the unweighted prime-window inequality. -/

theorem harmonic_le_log_add {n : ℕ} (hn : 16 ≤ n) : (harmonic n:ℝ) ≤ Real.log n + 0.61 := by
  have e := Real.strictAnti_eulerMascheroniSeq'.antitone hn
  have nz : n ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', nz, if_false, Nat.cast_ofNat, reduceCtorEq] at e
  have shift : Real.log 16 = 4*Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  rw [shift] at e
  norm_num at e
  linarith [Real.log_two_gt_d9]

/-- An upper bound for the reciprocal mass at the lower cofactor cut.
The maximum permits an empty support above the small-cofactor cutoff. -/

theorem reciprocal_mass {s : Finset ℕ} {A B : ℝ} (hA : 16 ≤ A) (hB : 0 < B)
    (bounds : ∀ i ∈ s, 0.998*B ≤ i ∧ (i:ℝ) ≤ A) : ∑ i ∈ s, (1:ℝ)/i ≤ max (Real.log (A/B)) 0 + 0.613 := by
  by_cases non : s.Nonempty
  · let m := ⌈0.998*B⌉₊
    let n := ⌊A⌋₊
    have mpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
    have cap (i : ℕ) (hi : i ∈ s) : m ≤ i ∧ i ≤ n :=
      ⟨Nat.ceil_le.mpr (bounds i hi).1, Nat.le_floor (bounds i hi).2⟩
    obtain ⟨i,hi⟩ := non
    have mn := (cap i hi).1.trans (cap i hi).2
    have disj : Disjoint s (Icc 1 (m-1)) := by
      apply disjoint_left.mpr
      intro j hj hj'
      have := (cap j hj).1
      have := (mem_Icc.mp hj').2
      omega
    have sub : s ∪ Icc 1 (m-1) ⊆ Icc 1 n := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · have c := cap j hj
        exact mem_Icc.mpr ⟨mpos.trans_le c.1, c.2⟩
      · have := mem_Icc.mp hj
        exact mem_Icc.mpr ⟨this.1, by omega⟩
    have total := sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (j:ℝ)⁻¹) sub (by intros; positivity)
    rw [sum_union disj] at total
    have eq (k : ℕ) : (∑ j ∈ Icc 1 k, (j:ℝ)⁻¹) = (harmonic k:ℝ) := by
      simp [harmonic_eq_sum_Icc]
    rw [eq,eq] at total
    have upper := harmonic_le_log_add (n := n) (Nat.le_floor (by exact_mod_cast hA))
    have lower := log_add_one_le_harmonic (m-1)
    rw [show m-1+1=m by omega] at lower
    have mlo : 0.998*B ≤ (m:ℝ) := Nat.le_ceil _
    have nlo : (0:ℝ) < n := by exact_mod_cast mpos.trans_le mn
    have lc := Real.log_le_log (show 0 < 0.998*B by positivity) mlo
    have lt := Real.log_le_log nlo (show (n:ℝ) ≤ A from Nat.floor_le (by linarith))
    have lκ : -0.003 ≤ Real.log 0.998 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : 0 < (0.998:ℝ)⁻¹)
      rw [Real.log_inv] at this
      norm_num at this ⊢
      linarith
    rw [Real.log_mul (by norm_num) hB.ne'] at lc
    rw [Real.log_div (by linarith) hB.ne']
    simp only [one_div]
    linarith [le_max_left (Real.log A-Real.log B) (0:ℝ)]
  · simp only [not_nonempty_iff_eq_empty.mp non, sum_empty]
    linarith [le_max_right (Real.log (A/B)) (0:ℝ)]

/-- The inverse-square-root mass including its endpoint without a
constant loss. -/

theorem inverse_sqrt_mass {s : Finset ℕ} {A : ℝ} (hA : 0 ≤ A)
    (bounds : ∀ i ∈ s, 0 < i ∧ (i:ℝ) ≤ A) : ∑ i ∈ s, (1:ℝ)/Real.sqrt i ≤ 2*Real.sqrt A := by
  have full (n : ℕ) : ∑ j ∈ Icc 1 n, (1:ℝ)/Real.sqrt j ≤ 2*Real.sqrt n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega)]
      have p : 0 < Real.sqrt (n+1:ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h : 1/Real.sqrt (n+1:ℝ) ≤ 2*(Real.sqrt (n+1:ℝ)-Real.sqrt n) := by
        apply (div_le_iff₀ p).mpr
        nlinarith only [Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
          Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity), sq_nonneg (Real.sqrt (n+1:ℝ)-Real.sqrt n)]
      push_cast
      linarith
  have sub : s ⊆ Icc 1 ⌊A⌋₊ := fun i hi => mem_Icc.mpr ⟨(bounds i hi).1,Nat.le_floor (bounds i hi).2⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans
  apply (full _).trans
  gcongr
  exact Nat.floor_le hA

/-- The normalized remainder of the large-cofactor strip under the
size assumptions of Section 5. -/

theorem large_strip_scalar {N W : ℝ} (hN : 0 < N) (hW : 0 < W)
    (thin : 500*W ≤ N) (cubic : 25*N^2 ≤ W^3) : (N/W+1)*(4/27 * W^3/N^2/(1-W/N) + 1) ≤ 0.758*(W^2/(4*N)) := by
  let u := N/W
  let v := W^3/N^2
  have hu : 500 ≤ u := (le_div_iff₀ hW).mpr thin
  have hv : 25 ≤ v := (le_div_iff₀ (by positivity)).mpr cubic
  have frac : W/N ≤ 1/500 := (div_le_iff₀ hN).mpr (by linarith)
  have den : 0 < 1-W/N := by linarith
  have cf : (4/27)/(1-W/N) ≤ 0.149 := (div_le_iff₀ den).mpr (by linarith)
  have max₁ : u+1 ≤ 1.002*u := by linarith
  have max₂ : 4/27*W^3/N^2/(1-W/N)+1 ≤ 0.189*v := by
    have mx := mul_le_mul_of_nonneg_right cf (by linarith : 0 ≤ v)
    rw [show 4/27*W^3/N^2/(1-W/N) = (4/27/(1-W/N))*v by dsimp [v]; ring]
    linarith
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  calc
    _ ≤ (1.002*u)*(0.189*v) := mul_le_mul max₁ max₂ (by positivity) (by positivity)
    _ ≤ 0.758*(u*v/4) := by nlinarith only [mul_nonneg u0.le v0.le]
    _ = _ := by dsimp [u,v]; field_simp

/-- Sum the sharpened triangular fibers over their cofactor support.
Here A=W²/(4N) and c=1+W/(3N). -/

theorem small_mass {s : Finset ℕ} {A B c : ℝ} (hA : 16 ≤ A) (hB : 0 < B) (hc : 0 ≤ c)
    (bounds : ∀ i ∈ s, 0.998*B ≤ i ∧ (i:ℝ) ≤ A)
    (f : ℕ → ℝ) (fiber : ∀ i ∈ s, f i ≤ (c*Real.sqrt A/Real.sqrt i + 1/2)^2) : ∑ i ∈ s, f i ≤ A*(c^2*(max (Real.log (A/B)) 0 + 0.613) + 2*c + 1/4) := by
  have ap : 0 < A := by linarith
  have pos (i : ℕ) (hi : i ∈ s) : 0 < (i:ℝ) :=
    (show 0 < 0.998*B by positivity).trans_le (bounds i hi).1
  have bounds' (i : ℕ) (hi : i ∈ s) : 0 < i ∧ (i:ℝ) ≤ A :=
    ⟨by exact_mod_cast pos i hi, (bounds i hi).2⟩
  have cardle : (s.card:ℝ) ≤ A := by
    have sub : s ⊆ Icc 1 ⌊A⌋₊ := fun i hi => mem_Icc.mpr ⟨(bounds' i hi).1,Nat.le_floor (bounds i hi).2⟩
    have le := card_le_card sub
    simp only [Nat.card_Icc, Nat.add_one_sub_one] at le
    exact (by exact_mod_cast le : (s.card:ℝ) ≤ ⌊A⌋₊).trans (Nat.floor_le ap.le)
  have harm := reciprocal_mass hA hB bounds
  have root := inverse_sqrt_mass ap.le bounds'
  calc
    _ ≤ ∑ i ∈ s, (c^2*A*(1/(i:ℝ)) + c*Real.sqrt A*(1/Real.sqrt i) + 1/4) := by
      apply sum_le_sum
      intro i hi
      apply (fiber _ hi).trans_eq
      rw [add_sq, div_pow, mul_pow, Real.sq_sqrt ap.le, Real.sq_sqrt (pos i hi).le]
      ring
    _ = c^2*A*(∑ i ∈ s, 1/(i:ℝ)) + c*Real.sqrt A*(∑ i ∈ s, 1/Real.sqrt i) + s.card/4 := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
      simp [div_eq_mul_inv]
    _ ≤ c^2*A*(max (Real.log (A/B)) 0 + 0.613) + c*Real.sqrt A*(2*Real.sqrt A) + A/4 := by gcongr
    _ = _ := by nlinarith only [congrArg (fun z => c*z) (Real.sq_sqrt ap.le)]

/-- Normalize a small-cofactor fiber to A=W²/(4N). The statement also
holds outside the small-cofactor range. -/

theorem normalized_fiber {S : Finset (ℕ × ℕ)} {N W q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hW : 0 ≤ W) (thin : 5*W ≤ N)
    (hS : ∀ z ∈ S, z.1 < z.2 ∧ q * (z.2:ℝ)^2 ≤ N ∧ N-W ≤ q*z.1*z.2) : (S.card:ℝ) ≤ ((1+W/(3*N))*Real.sqrt (W^2/(4*N))/Real.sqrt q + 1/2)^2 := by
  have st : W < N := by linarith
  have geo := factor_triangle hN hq hW st hS
  have cv := curvature hN hq hW thin
  have hge : 0 ≤ 2*(Real.sqrt (N/q)-Real.sqrt ((N-W)/q)) := by
    have := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (show N-W ≤ N by linarith) hq.le)
    linarith
  have sq : (2*(Real.sqrt (N/q)-Real.sqrt ((N-W)/q))+1)^2 ≤
      ((1+W/(3*N))*(W/Real.sqrt (N*q))+1)^2 :=
    (sq_le_sq₀ (by linarith) (by positivity)).mpr (by linarith only [cv])
  have den : Real.sqrt (W^2/(4*N)) = W/(2*Real.sqrt N) := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq hW,Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]
    norm_num
  rw [den]
  rw [Real.sqrt_mul hN.le] at sq
  have h := geo.trans sq
  calc
    (S.card:ℝ) ≤ (((1+W/(3*N))*(W/(Real.sqrt N*Real.sqrt q)) + 1)^2)/4 := by linarith
    _ = _ := by ring

/-- The unweighted cofactor aggregation, with the paper's constant 40.
The window contributes the dimensionless curvature parameter δ=W/N.
In applications A=W²/(4N), B=T/N and Y=G²/N. -/

theorem prime_window_aggregate {s : Finset ℕ} {A B Y δ tail : ℝ}
    (hA : 16 ≤ A) (hB : 0 < B) (aY : A ≤ Y) (bY : B ≤ Y)
    (hδ : 0 ≤ δ) (thin : δ ≤ 1/500) (budget : δ*max (Real.log (A/B)) 0 ≤ 1/15)
    (bounds : ∀ i ∈ s, 0.998*B ≤ i ∧ (i:ℝ) ≤ A)
    (f : ℕ → ℝ)
    (fiber : ∀ i ∈ s, f i ≤ ((1+δ/3)*Real.sqrt A/Real.sqrt i + 1/2)^2)
    (tailBound : tail ≤ 0.758*A) : (∑ i ∈ s, f i) + tail ≤ A * Real.log (40*Y/B) := by
  let L := max (Real.log (A/B)) 0
  let c := 1+δ/3
  have ap : 0 < A := by linarith
  have yp : 0 < Y := hB.trans_le bY
  have cpos : 0 ≤ c := by dsimp [c]; positivity
  have cup : c ≤ 1.001 := by dsimp [c]; linarith
  have c2 : c^2 ≤ 1+0.668*δ := by
    dsimp [c]
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr thin),hδ]
  have L0 : 0 ≤ L := le_max_right _ _
  have curve : c^2 * L ≤ L + 0.045 := by
    have prod := mul_le_mul_of_nonneg_right c2 L0
    change δ*L ≤ 1/15 at budget
    nlinarith only [prod,budget]
  have c2' : c^2 ≤ 1.001^2 := (sq_le_sq₀ cpos (by norm_num)).mpr cup
  have num : c^2*(L+0.613) + 2*c + 1/4 + 0.758 ≤ L+3.67 := by
    linarith [curve,c2',cup]
  have total := small_mass hA hB cpos bounds f fiber
  change (∑ i ∈ s, f i) ≤ A*(c^2*(L+0.613)+2*c+1/4) at total
  have Lcap : L ≤ Real.log (Y/B) := max_le (Real.log_le_log (div_pos ap hB)
    (div_le_div_of_nonneg_right aY hB.le)) (Real.log_nonneg ((one_le_div hB).mpr bY))
  have c40 : 3.67 ≤ Real.log 40 := by
    rw [show (40:ℝ) = 2^3*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]
  have logeq : Real.log (40*Y/B) = Real.log 40 + Real.log (Y/B) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos yp hB).ne']
  calc
    _ ≤ A*(c^2*(L+0.613)+2*c+1/4+0.758) := by nlinarith only [total,tailBound]
    _ ≤ A*(L+3.67) := mul_le_mul_of_nonneg_left num ap.le
    _ ≤ _ := by rw [logeq]; apply mul_le_mul_of_nonneg_left _ ap.le; linarith

end Erdos402.SectionFive.Special

namespace Erdos402.SectionFive.Lemma51

open Erdos402.SectionFive.Geometry

open OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic


private theorem pair_adjacent :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W D l x y : ℕ} (_short : W < n) (_lp : 0 < l)
      (_cut : W^2 < 4*n*l) (_hp : (x,y) ∈ localGeometryLayer n W D 1 l),
    x+1 = (n/l).sqrt ∧ y = (n/l).sqrt := by
  intro localGeometryLayer n W D l x y short lp cut hp
  have localGeometryLayer_geometry :
    ∀ {n W D q l x y : ℕ} (short : W < n) (lp : 0 < l)
        (hp : (x,y) ∈ localGeometryLayer n W D q l),
      let B := (n/l).sqrt
      x < y ∧ y ≤ B ∧ n*l*(B-x)^2 ≤ W^2 ∧ n-W ≤ l*D^2 := @Erdos402.SectionFive.Geometry.layer_geometry
  obtain ⟨xy,cap,diam,_⟩ := localGeometryLayer_geometry short lp hp
  have near : (n/l).sqrt-x < 2 := by
    by_contra! h
    have b := Nat.mul_le_mul_left (n*l) (Nat.mul_self_le_mul_self h)
    nlinarith only [b,diam,cut]
  omega


private theorem big_rows :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  ∀ {n W D : ℕ} (_short : W < n) (_wp : 0 < W) (t : Finset ℕ)
      (_above : ∀ l ∈ t, 0<l ∧ (W:ℝ)^2/(4*n)<l ∧ (localGeometryLayer n W D 1 l).Nonempty),
    (∑ l ∈ t, ((localGeometryLayer n W D 1 l).card:ℝ)) ≤
      ((n:ℝ)/W+1)*(4/27*(W:ℝ)^3/(n:ℝ)^2/(1-(W:ℝ)/n)+1) := by
  intro localGeometryLayer n W D short wp t above
  let enc (l : ℕ) := ((n/l).sqrt,l)
  have nr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have cut {l : ℕ} (h : l ∈ t) : W^2 < 4*n*l := by
    have z := (div_lt_iff₀ (show 0<(4:ℝ)*n by positivity)).mp (above l h).2.1
    exact_mod_cast (show (W:ℝ)^2<4*n*l by linarith only [z])
  have fiber := calc
    (∑ l ∈ t, ((localGeometryLayer n W D 1 l).card:ℝ)) ≤ ∑ _ ∈ t, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro l hl
      exact_mod_cast layer_card_le_one (q:=1) (D:=D) short (above l hl).1 (cut hl)
    _ = ((t.image enc).card:ℝ) := by
      rw [Finset.card_image_of_injective _ (show Function.Injective enc from fun _ _ h => congrArg Prod.snd h)]
      simp
  apply fiber.trans
  apply Special.large_adjacent_card (by exact_mod_cast wp) (by exact_mod_cast short)
  rintro _ hz
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨lp,hcut,⟨⟨x,y⟩,hp⟩⟩ := above l hl
  obtain ⟨adj,top⟩ := pair_adjacent short lp (cut hl) hp
  change _ ∈ ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter _ at hp
  obtain ⟨_,_,low,cap,_⟩ := Finset.mem_filter.mp hp
  change (W:ℝ)^2/(4*n)<l ∧ (l:ℝ)*((n/l).sqrt:ℝ)^2≤n ∧
    (n:ℝ)-W ≤ (l:ℝ)*((n/l).sqrt:ℝ)*(((n/l).sqrt:ℝ)-1)
  rw [← top]
  refine ⟨hcut,by exact_mod_cast cap,?_⟩
  have L : (↑(n-W):ℝ) ≤ (l:ℝ)*x*y := by exact_mod_cast low
  rw [Nat.cast_sub short.le] at L
  have e : (y:ℝ)-1 = x := by
    have e' : x+1=y := adj.trans top.symm
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast e'.symm)
  rw [e]
  nlinarith only [L]


private theorem width_log :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  ∀ {n : ℕ} (_hn : 2220000600000<n),
    (2*localWidth n)*Real.log n/(n:ℝ) ≤ 1/15 := by
  intro localWidth n hn
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have logn := log_gt_28_of_large (n:=n) (by omega)
  have pos : 0 < Real.log n := by linarith
  unfold localWidth
  split_ifs with h1 h2
  · field_simp
    nlinarith only [mul_pos nr (show 0<Real.log n-6 by linarith)]
  · field_simp
    ring_nf
    norm_num
  · field_simp
    nlinarith only [mul_pos nr (show 0<Real.log n-1200 by linarith)]

/-- The sharp modulus-one corollary of Lemma 5.1. W is the actual integer
deficit of a prime, so both interval endpoints are included exactly. -/

theorem unweighted_prime_window :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localLemma51Linear (n D q : ℕ) (W : ℝ) : ℕ :=
    ∑ m ∈ (Finset.Icc (n-⌊W⌋₊) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  ∀ {n D W : ℕ} (_hn : 2220000600000<n)
      (_large : (n:ℝ)<localWidth n*D) (_low : localWidth n≤W) (_high : (W:ℝ)≤2*localWidth n),
    (localLemma51Linear n D 1 W:ℝ) ≤ (W:ℝ)*localWidth n/(2*n) *
      Real.log (40*(localWidth n^2/(n:ℝ))/localLemma51Ratio n D) := by
  intro localWidth localGeometryDivisorPairs localLemma51Linear localLemma51Ratio n D W hn large low high
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  have localGeometryLayer_geometry :
    ∀ {n W D q l x y : ℕ} (short : W < n) (lp : 0 < l)
        (hp : (x,y) ∈ localGeometryLayer n W D q l),
      let B := (n/l).sqrt
      x < y ∧ y ≤ B ∧ n*l*(B-x)^2 ≤ W^2 ∧ n-W ≤ l*D^2 := @Erdos402.SectionFive.Geometry.layer_geometry
  have localLemma51Large_width :
    ∀ {n D : ℕ} {W : ℝ} (hn : 2220000600000 < n)
        (large : (n:ℝ)<localWidth n*D) (low : localWidth n≤W) (high : W≤2*localWidth n),
      0<n ∧ 0<D ∧ 0<W ∧ W≤(1/100:ℝ)*n ∧ 100≤W/Real.sqrt n ∧ localLemma51Ratio n D≤(W/Real.sqrt n)^2 := @Erdos402.SectionFive.Lemma51.large_width
  let A := (W:ℝ)^2/(4*n)
  let B := localLemma51Ratio n D
  let Y := (localWidth n)^2/(n:ℝ)
  let δ := (W:ℝ)/n
  obtain ⟨np,dp,wp,_,big,_⟩ := localLemma51Large_width hn large low high
  have nh : 2220000000000<n := by omega
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  obtain ⟨gp,gthin,_⟩ := paperWidth_bounds nh
  change 0<localWidth n at gp
  change 1000*localWidth n≤n at gthin
  have slim : 500*(W:ℝ)≤n := by linarith
  have wn : W<n := by exact_mod_cast (show (W:ℝ)<n by linarith)
  have wnr : (W:ℝ)≤n := by exact_mod_cast wn.le
  have aeq : A = ((W:ℝ)/Real.sqrt n)^2/4 := by
    dsimp [A]
    rw [div_pow,Real.sq_sqrt nr.le]
    ring
  have a16 : 16≤A := by
    rw [aeq]
    nlinarith only [sq_nonneg ((W:ℝ)/Real.sqrt n-100), big]
  have aY : A≤Y := by
    dsimp [A,Y]
    rw [show (W:ℝ)^2/(4*n) = ((W:ℝ)^2/4)/n by ring]
    apply div_le_div_of_nonneg_right _ nr.le
    nlinarith only [(sq_le_sq₀ wp.le (by positivity : 0≤2*localWidth n)).mpr high]
  have bY : B ≤ Y := by
    obtain ⟨_,_,_,_,_,h⟩ := localLemma51Large_width hn large (le_refl _) (by linarith : localWidth n≤2*localWidth n)
    simpa [Y,B,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using h
  have b1 : 1≤B := le_max_left ..
  have bp : 0<B := by linarith
  have frac : 0≤δ := div_nonneg wp.le nr.le
  have budget : δ*max (Real.log (A/B)) 0 ≤ 1/15 := by
    have an : A ≤ n := by
      apply (div_le_iff₀ (show 0<(4:ℝ)*n by positivity)).mpr
      nlinarith only [mul_self_le_mul_self wp.le wnr,sq_nonneg (n:ℝ)]
    have lg := Real.log_le_log (div_pos (by linarith : 0<A) bp)
      ((div_le_self (by linarith : 0≤A) b1).trans an)
    have ln := log_gt_28_of_large nh
    calc
      _ ≤ δ*Real.log n := mul_le_mul_of_nonneg_left (max_le lg (by linarith)) frac
      _ ≤ (2*localWidth n)*Real.log n/n := by
        dsimp [δ]
        rw [div_mul_eq_mul_div]
        gcongr
      _ ≤ _ := width_log hn
  have cubic : 25*(n:ℝ)^2 ≤ (W:ℝ)^3 := by
    have h := paperWidth_five_sqrt nh
    change 5*(n:ℝ)≤localWidth n*Real.sqrt (localWidth n) at h
    have z := mul_self_le_mul_self (by positivity) h
    have z' : 25*(n:ℝ)^2≤localWidth n^3 := by
      nlinarith only [z,mul_le_mul_of_nonneg_left (Real.sq_sqrt gp.le).le (sq_nonneg (localWidth n))]
    exact z'.trans (pow_le_pow_left₀ gp.le low 3)
  let live := (Finset.Icc 1 n).filter fun l => (localGeometryLayer n W D 1 l).Nonempty
  let s := live.filter fun (l : ℕ) => (l:ℝ)≤A
  let t := live.filter fun (l : ℕ) => ¬(l:ℝ)≤A
  let f (l : ℕ) := ((localGeometryLayer n W D 1 l).card : ℝ)
  have pop {l : ℕ} (h : l∈live) : 0<l ∧ (localGeometryLayer n W D 1 l).Nonempty :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
  have reindex : (localLemma51Linear n D 1 W:ℝ) = (∑ i ∈ s, f i) + ∑ i ∈ t, f i := by
    have e : (∑ i ∈ live, (localGeometryLayer n W D 1 i).card) = ∑ i ∈ Finset.Icc 1 n, (localGeometryLayer n W D 1 i).card := by
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro i hi no
      apply Finset.card_eq_zero.mpr
      exact Finset.not_nonempty_iff_eq_empty.mp (fun yes => no (Finset.mem_filter.mpr ⟨hi,yes⟩))
    unfold localLemma51Linear
    rw [Nat.floor_natCast,sum_eq_layers wn,← e,Nat.cast_sum]
    exact (Finset.sum_filter_add_sum_filter_not live (fun (l : ℕ) => (l:ℝ)≤A) f).symm
  have tail : (∑ l ∈ t, f l) ≤ 0.758*A := by
    exact (big_rows wn (by exact_mod_cast wp) t (fun i hi => by
      obtain ⟨h,z⟩ := Finset.mem_filter.mp hi
      exact ⟨(pop h).1,lt_of_not_ge z,(pop h).2⟩)).trans (Special.large_strip_scalar nr wp slim cubic)
  have total := Special.prime_window_aggregate (δ:=δ) a16 bp aY bY frac
    ((div_le_iff₀ nr).mpr (by linarith)) budget (s:=s) (by
      intro l hl
      obtain ⟨h,top⟩ := Finset.mem_filter.mp hl
      obtain ⟨lp,⟨⟨x,y⟩,hp⟩⟩ := pop h
      have cut := (localGeometryLayer_geometry wn lp hp).2.2.2
      have zr : ((n-W:ℕ):ℝ)≤(l:ℝ)*D^2 := by exact_mod_cast cut
      rw [Nat.cast_sub wn.le] at zr
      refine ⟨?_,top⟩
      change 0.998*max 1 ((n:ℝ)/(D:ℝ)^2) ≤ l
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤0.998)]
      apply max_le (by
        have lr : (1:ℝ)≤l := by exact_mod_cast lp
        linarith)
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos (by exact_mod_cast dp : 0<(D:ℝ)))).mpr
      linarith) f (by
      intro l hl
      have lp := (pop (Finset.mem_filter.mp hl).1).1
      have h := Special.normalized_fiber (S:=localGeometryLayer n W D 1 l) nr (by exact_mod_cast lp : 0<(l:ℝ)) wp.le
        (by linarith : 5*(W:ℝ)≤n) (by
          rintro ⟨x,y⟩ hz
          change _ ∈ ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter _ at hz
          obtain ⟨_,xy,cut,cap,_⟩ := Finset.mem_filter.mp hz
          refine ⟨xy,by exact_mod_cast cap,?_⟩
          rw [← Nat.cast_sub wn.le]
          exact_mod_cast cut)
      convert h using 1
      dsimp [δ,A,f]
      ring) tail
  have logpos : 0 ≤ Real.log (40*Y/B) := Real.log_nonneg ((le_div_iff₀ bp).mpr (by linarith))
  have mul : A ≤ (W:ℝ)*localWidth n/(2*n) := by
    dsimp [A]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left high (mul_nonneg wp.le nr.le)]
  rw [reindex]
  exact total.trans (mul_le_mul_of_nonneg_right mul logpos)

end Erdos402.SectionFive.Lemma51

namespace Erdos402.SectionFive.Fixed


private lemma exchange :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  ∀ (n D a : ℕ) (P : Finset ℕ),
    (∑ p ∈ P, (localFixedPairs n D (p-a)).card) =
      ∑ x ∈ Finset.Icc 2 D, ∑ y ∈ Finset.Icc 2 D,
        (P.filter fun p => x < y ∧ x*y ∣ p-a ∧ (p-a)*y ≤ n*x).card := by
  intro localFixedPairs n D a P
  simp only [localFixedPairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]


private lemma support :
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedSecond (n D L q x : ℕ) : Finset ℕ :=
    (Finset.Ioc x (min D (n*x/L))).filter q.Coprime
  ∀ {n D a L q p x y : ℕ} (_ap : 0<a) (_an : a≤n) (_qa : q∣a)
      (_pr : p.Prime) (_np : n<p) (_pa : p≤2*a) (_lp : 0<L) (_lm : L≤p-a)
      (_hx : x∈Finset.Icc 2 D) (_hy : y∈Finset.Icc 2 D)
      (_h : x<y ∧ x*y∣p-a ∧ (p-a)*y≤n*x),
    x ∈ localFixedFirst n D L q ∧ y ∈ localFixedSecond n D L q x ∧ p ≡ a [MOD x*y] := by
  intro localFixedFirst localFixedSecond n D a L q p x y ap an qa pr np pa lp lm hx hy h
  obtain ⟨xy,dvd,slope⟩ := h
  have cp : a.Coprime (p-a) := (Nat.coprime_sub_self_right (by omega)).mpr
    ((pr.coprime_iff_not_dvd.mpr fun d => (show a<p by omega).not_ge (Nat.le_of_dvd ap d)).symm)
  have cpq : q.Coprime (x*y) := (cp.of_dvd_right dvd).of_dvd_left qa
  obtain ⟨cx,cy⟩ := Nat.coprime_mul_iff_right.mp cpq
  have edge : L*y≤n*x := (Nat.mul_le_mul_right _ lm).trans slope
  have step := (Nat.mul_le_mul_left L xy).trans edge
  have Ln : L≤n := by omega
  have diff := Nat.sub_add_cancel Ln
  have cut : L ≤ (n-L)*x := by
    rw [Nat.mul_succ] at step
    have := congrArg (· * x) diff
    simp only [Nat.add_mul] at this
    omega
  exact ⟨Finset.mem_filter.mpr ⟨hx,cut,cx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨xy, le_min (Finset.mem_Icc.mp hy).2
      ((Nat.le_div_iff_mul_le lp).mpr (by simpa only [Nat.mul_comm y L] using edge))⟩,cy⟩,
    ((Nat.modEq_iff_dvd' (by omega : a≤p)).mpr dvd).symm⟩

/-- Interchange the original prime and divisor sums. Each surviving pair contributes
only primes in its reduced progression and below its own sloping edge. -/

theorem fixed_window_eq :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedSecond (n D L q x : ℕ) : Finset ℕ :=
    (Finset.Ioc x (min D (n*x/L))).filter q.Coprime
  ∀ {n D a q : ℕ} {G : ℝ} (_ap : 0<a) (_an : a≤n)
      (_qa : q∣a) (_lp : 0<localFixedLower n a G),
    (∑ p ∈ localFixedWindow n a G, (localFixedPairs n D (p-a)).card) =
      ∑ x ∈ localFixedFirst n D (localFixedLower n a G) q, ∑ y ∈ localFixedSecond n D (localFixedLower n a G) q x,
        ((localFixedWindow n a G).filter fun p => p ≡ a [MOD x*y] ∧ (p-a)*y ≤ n*x).card := by
  intro localFixedPairs localFixedWindow localFixedLower localFixedFirst localFixedSecond n D a q G ap an qa lp
  classical
  let L := localFixedLower n a G
  let P := localFixedWindow n a G
  let J := Finset.Icc 2 D
  let E (x y p : ℕ) := x<y ∧ x*y∣p-a ∧ (p-a)*y≤n*x
  let H (x y p : ℕ) := p ≡ a [MOD x*y] ∧ (p-a)*y≤n*x
  have supp {x y p : ℕ} (hx : x∈J) (hy : y∈J) (hp : p∈P) (h : E x y p) :
      x ∈ localFixedFirst n D L q ∧ y ∈ localFixedSecond n D L q x ∧ p ≡ a [MOD x*y] := by
    obtain ⟨iw,pr,lo,_,pa⟩ := Finset.mem_filter.mp hp
    have low := Nat.ceil_le.mpr lo
    exact support ap an qa pr (Finset.mem_Ioc.mp iw).1 pa lp
      (Nat.sub_le_sub_right low a) hx hy h
  rw [exchange]
  change (∑ x ∈ J, ∑ y ∈ J, (P.filter (E x y)).card) = _
  have zero {x y : ℕ} (h : ∀ p ∈ P, ¬E x y p) : (P.filter (E x y)).card = 0 := by
    simpa using Finset.filter_eq_empty_iff.mpr h
  have outer : localFixedFirst n D L q ⊆ J := Finset.filter_subset _ _
  apply Eq.trans (Finset.sum_subset outer (by
    intro x hx nx
    exact Finset.sum_eq_zero fun y hy => zero fun p hp e => nx (supp hx hy hp e).1)).symm
  apply Finset.sum_congr rfl
  intro x hx
  have xs := outer hx
  have inner : localFixedSecond n D L q x ⊆ J := by
    intro y hy
    obtain ⟨lo,cap⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp xs).1.trans lo.le,(le_min_iff.mp cap).1⟩
  apply Eq.trans (Finset.sum_subset inner (by
    intro y hy ny
    exact zero fun p hp e => ny (supp xs hy hp e).2.1)).symm
  apply Finset.sum_congr rfl
  intro y hy
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp,e⟩
    exact ⟨hp,(supp xs (inner hy) hp e).2.2,e.2.2⟩
  · rintro ⟨hp,cong,slope⟩
    have np := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact ⟨hp,(Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1).1,
      (Nat.modEq_iff_dvd' (by omega : a≤p)).mp cong.symm,slope⟩

/-- Rounding G up costs no extra endpoint. The even integer 2(n-⌈G⌉)
cannot be a prime in this window when n≥2. -/

theorem window_mem_Ioc :
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  ∀ {n a p : ℕ} {G : ℝ} (_hn : 2≤n) (_short : ⌈G⌉₊ ≤ n)
      (_hp : p ∈ localFixedWindow n a G),
    p ∈ Finset.Ioc (2*(n-⌈G⌉₊)) (2*(n-⌈G⌉₊)+⌈G⌉₊) := by
  intro localFixedWindow n a p G hn short hp
  obtain ⟨iw,pr,lo,hi,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,pn⟩ := Finset.mem_Ioc.mp iw
  have left : 2*(n-⌈G⌉₊) ≤ p := by
    have h : (2:ℝ)*((n:ℝ)-⌈G⌉₊) ≤ p := by linarith [Nat.le_ceil G]
    rw [← Nat.cast_sub short] at h
    exact_mod_cast h
  have neq : p ≠ 2*(n-⌈G⌉₊) := by
    intro eq
    have even : Even p := ⟨n-⌈G⌉₊,by omega⟩
    have := pr.even_iff.mp even
    omega
  have cap : ⌈G⌉₊ ≤ 2*n-p := Nat.ceil_le.mpr (by
    rw [Nat.cast_sub pn]
    push_cast
    linarith)
  exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne left (Ne.symm neq),by omega⟩

/-- The small-D first sieve on p. 25, with separate Euler factors for x and y.
Any divisor q of a, including gcd(a,6), may be used for the outer sums. -/

theorem fixed_window_brun :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedSecond (n D L q x : ℕ) : Finset ℕ :=
    (Finset.Ioc x (min D (n*x/L))).filter q.Coprime
  let localFixedBrunTitchmarshAP : Prop :=
    ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
      (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
        2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
  ∀ {n D a q : ℕ} {G : ℝ} (_bt : localFixedBrunTitchmarshAP)
      (_hn : 2≤n) (_short : ⌈G⌉₊<n) (_ap : 0<a) (_an : a≤n)
      (_qa : q∣a) (_lp : 0<localFixedLower n a G) (_small : D^2<⌈G⌉₊),
    ((∑ p ∈ localFixedWindow n a G, (localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤
      ∑ x ∈ localFixedFirst n D (localFixedLower n a G) q, ∑ y ∈ localFixedSecond n D (localFixedLower n a G) q x,
        2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*y.totient*Real.log ((⌈G⌉₊:ℝ)/(x*y))) := by
  intro localFixedPairs localFixedWindow localFixedLower localFixedFirst localFixedSecond localFixedBrunTitchmarshAP n D a q G bt hn short ap an qa lp small
  classical
  rw [fixed_window_eq ap an qa lp]
  push_cast
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  let k := x*y
  let P := (localFixedWindow n a G).filter fun p => p ≡ a [MOD x*y] ∧ (p-a)*y ≤ n*x
  change (P.card:ℝ) ≤ _
  obtain ⟨xlo,xd⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  obtain ⟨xy,yt⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
  have yd := (le_min_iff.mp yt).1
  have kp : 0<k := Nat.mul_pos (by omega) (by omega)
  have kW : k < ⌈G⌉₊ := (Nat.mul_le_mul xd yd).trans_lt (by simpa only [sq] using small)
  have ln : 0<Real.log ((⌈G⌉₊:ℝ)/(x*y)) := Real.log_pos ((one_lt_div
    (by exact_mod_cast kp : (0:ℝ)<(x:ℝ)*y)).mpr (by exact_mod_cast kW))
  have den : (0:ℝ)<(x.totient:ℝ)*y.totient*Real.log ((⌈G⌉₊:ℝ)/(x*y)) := by
    apply mul_pos _ ln
    exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr (by omega)) (Nat.totient_pos.mpr (by omega))
  by_cases hit : P.Nonempty
  · obtain ⟨p,hp⟩ := hit
    obtain ⟨hw,cong,_⟩ := Finset.mem_filter.mp hp
    have np := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hw).1).1
    have pr := (Finset.mem_filter.mp hw).2.1
    have cp : a.Coprime (p-a) := (Nat.coprime_sub_self_right (by omega)).mpr
      ((pr.coprime_iff_not_dvd.mpr fun d => (show a<p by omega).not_ge (Nat.le_of_dvd ap d)).symm)
    have ck : a.Coprime k := cp.of_dvd_right ((Nat.modEq_iff_dvd' (by omega : a≤p)).mp cong.symm)
    let B := 2*(n-⌈G⌉₊)
    let U := (Finset.Ioc B (B+⌈G⌉₊)).filter fun p => p.Prime ∧ p ≡ a [MOD k]
    have sub : P ⊆ U := by
      intro r hr
      obtain ⟨w,c,_⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨window_mem_Ioc hn short.le w,(Finset.mem_filter.mp w).2.1,c⟩
    have est := bt B ⌈G⌉₊ k a (by dsimp [B]; omega) kp kW ck
    calc
      (P.card:ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card sub
      _ ≤ _ := est
      _ ≤ _ := by
        dsimp [k]
        push_cast
        apply div_le_div_of_nonneg_left (by positivity) den
        apply mul_le_mul_of_nonneg_right _ ln.le
        exact_mod_cast Nat.totient_super_multiplicative x y
  · rw [Finset.not_nonempty_iff_eq_empty.mp hit]
    simp only [Finset.card_empty,Nat.cast_zero]
    exact div_nonneg (by positivity) den.le

/-- Reindex the actual mixed term into the exact fixed-coordinate slices.
For n ≥ 2 every prime in the window is odd, so p ≤ 2a means p/2 < a. -/

theorem mixed_term_eq :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedPrimes (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  ∀ {n D : ℕ} {G : ℝ} (_hn : 2≤n),
    (∑ p ∈ localFixedPrimes n G, ∑ a ∈ Finset.Ioc (p/2) n,
      (localFixedPairs n D a).card*(localFixedPairs n D (p-a)).card) =
    ∑ a ∈ Finset.Icc ⌈(n:ℝ)-G⌉₊ n,
      (localFixedPairs n D a).card * ∑ p ∈ localFixedWindow n a G, (localFixedPairs n D (p-a)).card := by
  intro localFixedPairs localFixedWindow localFixedPrimes n D G hn
  classical
  let J := Finset.Icc ⌈(n:ℝ)-G⌉₊ n
  let f (p a : ℕ) := (localFixedPairs n D a).card*(localFixedPairs n D (p-a)).card
  have eq {p a : ℕ} (hp : p∈localFixedPrimes n G) (an : a≤n) :
      a∈Finset.Ioc (p/2) n ↔ p≤2*a := by
    obtain ⟨iw,pr,_,_⟩ := Finset.mem_filter.mp hp
    have np := (Finset.mem_Ioc.mp iw).1
    have ne : p≠2*a := fun e => (show p≠2 by omega)
      (pr.even_iff.mp ⟨a,by omega⟩)
    simp only [Finset.mem_Ioc]
    omega
  have row (p : ℕ) (hp : p∈localFixedPrimes n G) :
      (∑ a ∈ Finset.Ioc (p/2) n, f p a) =
        ∑ a ∈ J, if p≤2*a then f p a else 0 := by
    have sets : J.filter (fun a => p≤2*a) = Finset.Ioc (p/2) n := by
      ext a
      constructor
      · rintro h
        obtain ⟨hj,pa⟩ := Finset.mem_filter.mp h
        exact (eq hp (Finset.mem_Icc.mp hj).2).mpr pa
      · intro h
        obtain ⟨pa,an⟩ := Finset.mem_Ioc.mp h
        have ple := (eq hp an).mp h
        have plo := (Finset.mem_filter.mp hp).2.2.1
        have realpa : (p:ℝ) ≤ 2*a := by exact_mod_cast ple
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith),an⟩,ple⟩
    rw [← Finset.sum_filter,sets]
  change (∑ p ∈ localFixedPrimes n G, ∑ a ∈ Finset.Ioc (p/2) n, f p a) = _
  rw [Finset.sum_congr rfl row,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have sets : (localFixedPrimes n G).filter (fun p => p≤2*a) = localFixedWindow n a G := by
    ext p
    simp only [localFixedPrimes,localFixedWindow,Finset.mem_filter]
    tauto
  rw [← Finset.sum_filter,sets,Finset.mul_sum]

/-- In the small-D branch on p. 25 the logarithm is constant across each
y-row. Only its reciprocal-totient sum remains. The integer version of
Brun–Titchmarsh uses ⌈G⌉ rather than G in the numerator. -/

theorem small_height_brun_rows :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedSecond (n D L q x : ℕ) : Finset ℕ :=
    (Finset.Ioc x (min D (n*x/L))).filter q.Coprime
  let localFixedBrunTitchmarshAP : Prop :=
    ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
      (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
        2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
  ∀ {n D a q : ℕ} {G : ℝ} (_bt : localFixedBrunTitchmarshAP)
      (_hn : 2≤n) (_gp : 0<G) (_thin : 1000*G≤n) (_ap : 0<a) (_an : a≤n)
      (_qa : q∣a) (_small : 100*(D:ℝ)^2≤G),
    ((∑ p ∈ localFixedWindow n a G, (localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤
      ∑ x ∈ localFixedFirst n D (localFixedLower n a G) q,
        (2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) *
          ∑ y ∈ localFixedSecond n D (localFixedLower n a G) q x, (y.totient:ℝ)⁻¹ := by
  intro localFixedPairs localFixedWindow localFixedLower localFixedFirst localFixedSecond localFixedBrunTitchmarshAP n D a q G bt hn gp thin ap an qa small
  let L := localFixedLower n a G
  have nr : (2:ℝ)≤n := by exact_mod_cast hn
  have ar : (a:ℝ)≤n := by exact_mod_cast an
  have margin : (0.99:ℝ)*n ≤ L := by
    have raw := Nat.le_ceil (2*(n:ℝ)-2*G)
    have ac : a≤⌈2*(n:ℝ)-2*G⌉₊ := by exact_mod_cast (show (a:ℝ)≤⌈2*(n:ℝ)-2*G⌉₊ by linarith)
    dsimp [L,localFixedLower]
    rw [Nat.cast_sub ac]
    linarith
  have lp : 0<L := by exact_mod_cast (show (0:ℝ)<L by linarith)
  have short : ⌈G⌉₊<n := by
    have h : ⌈G⌉₊≤n-1 := Nat.ceil_le.mpr (by rw [Nat.cast_sub (by omega : 1≤n)]; push_cast; linarith)
    omega
  have dsmall : D^2<⌈G⌉₊ := by
    exact_mod_cast (show (D:ℝ)^2<⌈G⌉₊ by linarith [Nat.le_ceil G])
  apply (fixed_window_brun bt hn short ap an qa lp dsmall).trans
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨xmin,xd⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have cap : 100*(x:ℝ)^2≤G := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ xp.le (by exact_mod_cast xd : (x:ℝ)≤D) 2) (by norm_num)).trans small
  have lp' : 0 < Real.log (0.99*G/(x:ℝ)^2) := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  obtain ⟨xy,yt⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
  have yp : (0:ℝ)<y := xp.trans (by exact_mod_cast xy)
  have yedge := (Nat.le_div_iff_mul_le lp).mp (le_min_iff.mp yt).2
  have yr : (y:ℝ)*L≤n*x := by exact_mod_cast yedge
  have scale : 0.99*(y:ℝ) ≤ x := by
    apply le_of_mul_le_mul_right (a := (n:ℝ)) _ (by linarith)
    nlinarith only [yr,mul_le_mul_of_nonneg_left margin yp.le]
  have arg : 0.99*G/(x:ℝ)^2 ≤ (⌈G⌉₊:ℝ)/(x*y) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have t := mul_le_mul_of_nonneg_left scale (show 0≤G*(x:ℝ) by positivity)
    nlinarith only [t,mul_le_mul_of_nonneg_right (Nat.le_ceil G) (sq_nonneg (x:ℝ))]
  have logs := Real.log_le_log (by positivity) arg
  have phx : (0:ℝ)<x.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<x by omega)
  have phy : (0:ℝ)<y.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<y by omega)
  calc
    _ ≤ 2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*y.totient*Real.log (0.99*G/(x:ℝ)^2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left logs (by positivity)
    _ = _ := by ring


private lemma primeWeight_nonneg :
  let localFixedPrimeWeight (p : ℕ) : ℝ := ((p:ℝ)*(p-1:ℕ))⁻¹
  ∀ (n : ℕ),
    0≤localFixedPrimeWeight n := by
  intro localFixedPrimeWeight n
  unfold localFixedPrimeWeight
  positivity


private lemma partialEuler_bound :
  let localFixedPrimeWeight (p : ℕ) : ℝ := ((p:ℝ)*(p-1:ℕ))⁻¹
  let localFixedPartialEuler (n : ℕ) : ℝ :=
    ∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1+localFixedPrimeWeight p)
  ∀ (n : ℕ) (_hn : 8≤n),
    localFixedPartialEuler n ≤ 2.15*(1-1/(n:ℝ)) := by
  intro localFixedPrimeWeight localFixedPartialEuler n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h : (Finset.Icc 2 8).filter Nat.Prime = ({2,3,5,7}:Finset ℕ) := by decide
    norm_num [localFixedPartialEuler,h,localFixedPrimeWeight,Finset.prod_insert]
  | succ n hn ih =>
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hi : localFixedPartialEuler (n+1) ≤ localFixedPartialEuler n*(1+localFixedPrimeWeight (n+1)) := by
      unfold localFixedPartialEuler
      have ins : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
        ext i
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      rw [ins,Finset.filter_insert]
      have fresh : n+1∉(Finset.Icc 2 n).filter Nat.Prime := by simp
      split_ifs
      · rw [Finset.prod_insert fresh,mul_comm]
      · apply le_mul_of_one_le_right
        · exact Finset.prod_nonneg fun i _ => by linarith [primeWeight_nonneg i]
        · linarith [primeWeight_nonneg (n+1)]
    apply hi.trans ((mul_le_mul_of_nonneg_right ih (by linarith only [primeWeight_nonneg (n+1)])).trans ?_)
    simp only [localFixedPrimeWeight,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith only [np]


private lemma squarefree_weight :
  let localFixedPrimeWeight (p : ℕ) : ℝ := ((p:ℝ)*(p-1:ℕ))⁻¹
  ∀ {d : ℕ} (_sf : Squarefree d),
    ((d:ℝ)*d.totient)⁻¹ = ∏ p ∈ d.primeFactors, localFixedPrimeWeight p := by
  intro localFixedPrimeWeight d sf
  have repr := Nat.prod_primeFactors_of_squarefree sf
  have phi : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,repr,Nat.div_self sf.ne_zero.bot_lt,one_mul]
  simp only [phi, localFixedPrimeWeight, Finset.prod_inv_distrib, Finset.prod_mul_distrib]
  congr 1
  push_cast
  have v : (∏ p ∈ d.primeFactors,(p:ℝ)) = d := by
    have h := congrArg (fun k : ℕ => (k:ℝ)) repr
    push_cast at h
    exact h
  rw [v]


private theorem finite_euler_from_products :
  let localFixedPrimeWeight (p : ℕ) : ℝ := ((p:ℝ)*(p-1:ℕ))⁻¹
  let localFixedPartialEuler (n : ℕ) : ℝ :=
    ∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1+localFixedPrimeWeight p)
  ∀ (B : ℝ) (_b0 : 0≤B) (k : ℕ)
      (_bound : ∀ n : ℕ, k≤n → localFixedPartialEuler n ≤ B*(1-1/(n:ℝ))) (s : Finset ℕ),
    (∑ d ∈ s.filter Squarefree, ((d:ℝ)*d.totient)⁻¹) ≤ B := by
  intro localFixedPrimeWeight localFixedPartialEuler B b0 k bound s
  classical
  let S := s.filter Squarefree
  let N := max k (s.sup id)
  let P := (Finset.Icc 2 N).filter Nat.Prime
  let F (t : Finset ℕ) := ∏ p ∈ t, localFixedPrimeWeight p
  have sub : S.image Nat.primeFactors ⊆ P.powerset := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_powerset.mpr
    intro p hp
    obtain ⟨pr,dvd,ne⟩ := Nat.mem_primeFactors.mp hp
    have cap := (Finset.le_sup (f := id) (Finset.mem_filter.mp hd).1 : d ≤ s.sup id)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pr.two_le,
      (Nat.le_of_dvd ne.bot_lt dvd).trans (cap.trans (le_max_right _ _))⟩,pr⟩
  have inj : (S : Set ℕ).InjOn Nat.primeFactors := by
    intro u hu v hv eq
    have a := Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hu).2
    have b := Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hv).2
    exact a.symm.trans ((congrArg (fun t : Finset ℕ => ∏ p ∈ t, p) eq).trans b)
  have nn (t : Finset ℕ) : 0≤F t := Finset.prod_nonneg fun i _ => primeWeight_nonneg i
  calc
    _ = ∑ d ∈ S, F d.primeFactors := Finset.sum_congr rfl fun _ hd => squarefree_weight (Finset.mem_filter.mp hd).2
    _ = ∑ t ∈ S.image Nat.primeFactors, F t := (Finset.sum_image inj).symm
    _ ≤ ∑ t ∈ P.powerset, F t := Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => nn t)
    _ = localFixedPartialEuler N := (Finset.prod_one_add P).symm
    _ ≤ B*(1-1/(N:ℝ)) := bound N (le_max_left _ _)
    _ ≤ _ := by have : (0:ℝ)≤1/N := by positivity
                nlinarith only [mul_nonneg b0 this]

/-- Uniform bound on all finite Euler sums defining the constant C on p. 9.
The prime factors up to 8 are evaluated exactly. The remainder telescopes. -/

theorem finite_euler_bound (s : Finset ℕ) : (∑ d ∈ s.filter Squarefree, ((d:ℝ)*d.totient)⁻¹) ≤ 2.15 := by
  exact finite_euler_from_products 2.15 (by norm_num) 8 partialEuler_bound s


private lemma phi_of_prime_set (t : Finset ℕ) (h : ∀ p∈t, p.Prime) : (∏ p ∈ t,p).totient = ∏ p ∈ t,(p-1) := by
  have ne : 0 < ∏ p ∈ t,p := Finset.prod_pos fun p hp => (h p hp).pos
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.primeFactors_prod h,Nat.div_self ne,one_mul]

/-- Expand n/φ(n) over its squarefree divisors as on p. 9. -/

theorem totient_divisor_expansion {n : ℕ} (hn : 0<n) : (n:ℝ)/n.totient = ∑ d ∈ n.divisors.filter Squarefree, (d.totient:ℝ)⁻¹ := by
  let P := n.primeFactors
  have phi : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have pd : (0:ℝ)<∏ p ∈ P, ((p-1:ℕ):ℝ) := by
    exact Finset.prod_pos fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      exact_mod_cast (show 0<p-1 by omega)
  have pr : (n.totient:ℝ)*(∏ p ∈ P, (p:ℝ)) =
      (n:ℝ)*(∏ p ∈ P,((p-1:ℕ):ℝ)) := by
    have h := congrArg (fun k : ℕ => (k:ℝ)) (Nat.totient_mul_prod_primeFactors n)
    push_cast at h
    exact h
  calc
    _ = (∏ p ∈ P, (p:ℝ))/(∏ p ∈ P,((p-1:ℕ):ℝ)) := by
      apply (div_eq_div_iff phi.ne' pd.ne').mpr
      linarith only [pr]
    _ = ∏ p ∈ P, (1+((p-1:ℕ):ℝ)⁻¹) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have pp := (Nat.prime_of_mem_primeFactors hp).two_le
      have nz : ((p-1:ℕ):ℝ)≠0 := by exact_mod_cast (show p-1≠0 by omega)
      field_simp
      rw [Nat.cast_sub (by omega)]
      ring
    _ = ∑ t ∈ P.powerset, ∏ p ∈ t, ((p-1:ℕ):ℝ)⁻¹ := Finset.prod_one_add P
    _ = _ := by
      rw [Nat.sum_divisors_filter_squarefree hn.ne',Nat.factors_eq]
      change _ = ∑ t ∈ P.powerset, (t.val.prod.totient:ℝ)⁻¹
      apply Finset.sum_congr rfl
      intro t ht
      rw [t.prod_val, Function.id_def,phi_of_prime_set t (fun p hp => Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp ht) hp))]
      simp [Finset.prod_inv_distrib]

/-- Upper bound for the exact Euler constant used in the three numerical ranges. -/

theorem eulerC_upper_196 :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  localFixedEulerC ≤ 1.96 := by
  intro localFixedEulerTerm localFixedEulerC
  apply Real.tsum_le_of_sum_le
  · intro d; unfold localFixedEulerTerm; positivity
  · intro s
    apply le_trans _ (finite_euler_from_products 1.96 (by norm_num) 200
      (fun _ hn => eulerProduct_upper hn) s)
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro d _
    unfold localFixedEulerTerm
    split_ifs with sd
    · have h : (ArithmeticFunction.moebius d:ℝ)^2=1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sd
      simp [h,one_div]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree sd]


private lemma eulerTerm_nonneg :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  ∀ (d : ℕ),
    0≤localFixedEulerTerm d := by
  intro localFixedEulerTerm d
  unfold localFixedEulerTerm; positivity


private lemma euler_sum_eq :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  ∀ (s : Finset ℕ),
    ∑ d ∈ s, localFixedEulerTerm d =
        ∑ d ∈ s.filter Squarefree, ((d:ℝ)*d.totient)⁻¹ := by
  intro localFixedEulerTerm s
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  unfold localFixedEulerTerm
  split_ifs with sd
  · have h : (ArithmeticFunction.moebius d:ℝ)^2=1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sd
    simp [h,one_div]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree sd]


theorem partial_le_eulerC :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  ∀ (s : Finset ℕ),
    (∑ d ∈ s.filter Squarefree, ((d:ℝ)*d.totient)⁻¹) ≤ localFixedEulerC := by
  intro localFixedEulerTerm localFixedEulerC s
  rw [← euler_sum_eq]
  have hs : Summable localFixedEulerTerm := summable_of_sum_le eulerTerm_nonneg
    (fun t => (euler_sum_eq t).le.trans (finite_euler_bound t))
  exact hs.sum_le_tsum _ fun d _ => eulerTerm_nonneg d


theorem factor_sum (M : Finset ℕ) (U : ℕ) (sub : M ⊆ Finset.Icc 1 U) : (∑ n ∈ M, (n.totient:ℝ)⁻¹) =
  ∑ d ∈ (Finset.Icc 1 U).filter Squarefree, (d.totient:ℝ)⁻¹ *
    ∑ n ∈ M.filter (d ∣ ·), (n:ℝ)⁻¹ := by
  classical
  let T := (Finset.Icc 1 U).filter Squarefree
  have row (n : ℕ) (hn : n∈M) :
      (n.totient:ℝ)⁻¹ = ∑ d ∈ T, if d∣n then (d.totient:ℝ)⁻¹*(n:ℝ)⁻¹ else 0 := by
    obtain ⟨np,nu⟩ := Finset.mem_Icc.mp (sub hn)
    have eq : T.filter (·∣n) = n.divisors.filter Squarefree := by
      ext d
      simp only [T,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_,sd⟩,dn⟩
        exact ⟨⟨dn,by omega⟩,sd⟩
      · rintro ⟨⟨dn,_⟩,sd⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos dn np,(Nat.le_of_dvd np dn).trans nu⟩,sd⟩,dn⟩
    have npos : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    rw [← Finset.sum_filter,eq,← Finset.sum_mul,← totient_divisor_expansion np]
    field_simp
  rw [Finset.sum_congr rfl row,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum,Finset.sum_filter]


theorem localEuler_pos :
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  ∀ {q : ℕ} (_qp : 0<q),
    0<localFixedLocalEuler q := by
  intro localFixedLocalEuler q qp
  unfold localFixedLocalEuler
  apply Finset.sum_pos' (fun i _ => by positivity)
  exact ⟨1,Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr qp.ne',squarefree_one⟩,by norm_num⟩


theorem coprime_euler_bound :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  ∀ (s : Finset ℕ) {q : ℕ} (_qp : 0<q),
    (∑ d ∈ (s.filter Squarefree).filter q.Coprime, ((d:ℝ)*d.totient)⁻¹) ≤
      localFixedEulerC / localFixedLocalEuler q := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler s q qp
  classical
  let S := (s.filter Squarefree).filter q.Coprime
  let T := q.divisors.filter Squarefree
  let w (d : ℕ) := ((d:ℝ)*d.totient)⁻¹
  let prod (z : ℕ×ℕ) := z.1*z.2
  let M := (S ×ˢ T).image prod
  have datum {z : ℕ×ℕ} (hz : z∈S ×ˢ T) :
      Squarefree z.1 ∧ q.Coprime z.1 ∧ z.2∣q ∧ Squarefree z.2 := by
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hz
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2,(Finset.mem_filter.mp hs).2,
      (Nat.mem_divisors.mp (Finset.mem_filter.mp ht).1).1,(Finset.mem_filter.mp ht).2⟩
  have gcd {z : ℕ×ℕ} (hz : z∈S ×ˢ T) : (prod z).gcd q = z.2 :=
    Nat.gcd_mul_of_coprime_of_dvd (datum hz).2.1.symm (datum hz).2.2.1
  have inj : (↑(S ×ˢ T) : Set (ℕ×ℕ)).InjOn prod := by
    rintro ⟨d,t⟩ h ⟨e,u⟩ h' eq
    have tEq := (gcd h).symm.trans ((congrArg (fun m : ℕ => m.gcd q) eq).trans (gcd h'))
    change t=u at tEq
    subst u
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (datum h).2.2.2.ne_zero.bot_lt eq) rfl
  have sf {z : ℕ×ℕ} (hz : z∈S ×ˢ T) : Squarefree (prod z) := by
    obtain ⟨sd,cd,tq,st⟩ := datum hz
    exact Nat.squarefree_mul_iff.mpr ⟨cd.symm.of_dvd_right tq,sd,st⟩
  have mulw {z : ℕ×ℕ} (hz : z∈S ×ˢ T) : w (prod z) = w z.1*w z.2 := by
    obtain ⟨_,cd,tq,_⟩ := datum hz
    simp only [w,prod,Nat.totient_mul (cd.symm.of_dvd_right tq),Nat.cast_mul]
    ring
  have all : M.filter Squarefree = M := Finset.filter_true_of_mem (by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    exact sf hz)
  apply (le_div_iff₀ (localEuler_pos qp)).mpr
  change (∑ d ∈ S, w d)*(∑ t ∈ T, w t) ≤ _
  calc
    _ = ∑ z ∈ S ×ˢ T, w (prod z) := by
      rw [Finset.sum_mul_sum,Finset.sum_product]
      exact Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl fun t ht =>
        (mulw (z := (d,t)) (Finset.mem_product.mpr ⟨hd,ht⟩)).symm)
    _ = ∑ m ∈ M,w m := (Finset.sum_image inj).symm
    _ ≤ localFixedEulerC := by simpa only [all,w] using partial_le_eulerC M


theorem meanCoefficient_six :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ (q : ℕ) (_h : q∣6),
    localFixedMeanCoefficient q = localFixedEulerC*(if q=1 then 1 else if q=2 then 1/3 else if q=3 then 4/7 else 4/21) := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient q h
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  have hvals : q ∈ ({1,2,3,6}:Finset ℕ) := by
    have hd : q∈Nat.divisors 6 := Nat.mem_divisors.mpr ⟨h,by decide⟩
    have s : Nat.divisors 6 = {1,2,3,6} := by decide
    rwa [s] at hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hvals
  have sf6 : Squarefree (6:ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨Nat.prime_two.squarefree,Nat.prime_three.squarefree⟩
  have loc {k : ℕ} (k6 : k∣6) (t : Finset ℕ) (h : k.divisors=t) :
      k.divisors.filter Squarefree=t := (Nat.divisors_filter_squarefree_of_squarefree
        (sf6.squarefree_of_dvd k6)).trans h
  have d1 := loc (by decide : 1∣6) {1} (by decide)
  have d2 := loc (by decide : 2∣6) {1,2} (by decide)
  have d3 := loc (by decide : 3∣6) {1,3} (by decide)
  have d6 := loc (by decide : 6∣6) {1,2,3,6} (by decide)
  have t3 : Nat.totient 3=2 := by decide
  have t6 : Nat.totient 6=2 := by decide
  rcases hvals with rfl|rfl|rfl|rfl
  all_goals
    unfold localFixedMeanCoefficient localFixedLocalEuler
    first | rw [d1] | rw [d2] | rw [d3] | rw [d6]
    norm_num [t3,t6]
    <;> ring

/-- A complete block of q indices has φ(q) possible residues. The first
block is treated separately to retain its small denominators. -/

theorem harmonic_coprime {q : ℕ} (qp : 0<q) (U : ℕ) : (∑ n ∈ (Finset.Icc 1 U).filter q.Coprime, (n:ℝ)⁻¹) ≤
  (q.totient:ℝ)/q*((q:ℝ)+1+Real.log (U/q : ℕ)) := by
  classical
  let S := (Finset.Icc 1 U).filter q.Coprime
  let R := (Finset.range q).filter q.Coprime
  let J := insert 0 (Finset.Icc 1 (U/q))
  let idx (n : ℕ) := (n/q,n%q)
  let w (k : ℕ) : ℝ := if k=0 then 1 else (q:ℝ)⁻¹*(k:ℝ)⁻¹
  have sub : S.image idx ⊆ J ×ˢ R := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨iw,cn⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_insert.mpr ?_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ qp),?_⟩⟩
    · by_cases e : n/q=0
      · exact Or.inl e
      · exact Or.inr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero e,Nat.div_le_div_right (Finset.mem_Icc.mp iw).2⟩)
    · change Nat.gcd q (n%q)=1
      rw [Nat.gcd_comm,← Nat.gcd_rec q n]
      exact cn
  have inj : (S : Set ℕ).InjOn idx := by
    intro n hn m hm e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    change n/q=m/q at e1
    change n%q=m%q at e2
    simpa only [e1,e2] using (Nat.mod_add_div n q).symm.trans (by rw [e1,e2];exact Nat.mod_add_div m q)
  have nn (k : ℕ) : 0≤w k := by unfold w; split_ifs <;> positivity
  have hr : (∑ k ∈ Finset.Icc 1 (U/q),(k:ℝ)⁻¹) ≤ 1+Real.log (U/q : ℕ) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log (U/q)
  have base : (∑ k ∈ J,w k) ≤ 1+(q:ℝ)⁻¹*(1+Real.log (U/q : ℕ)) := by
    rw [Finset.sum_insert (by simp : 0∉Finset.Icc 1 (U/q))]
    change (if (0:ℕ)=0 then (1:ℝ) else _) + _ ≤ _
    rw [if_pos rfl]
    apply add_le_add_right
    calc
      _ = (q:ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (U/q),(k:ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => if_neg (by have := (Finset.mem_Icc.mp hk).1; omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  calc
    _ ≤ ∑ n ∈ S, w (idx n).1 := by
      apply Finset.sum_le_sum
      intro n hn
      have np := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      dsimp [idx,w]
      split_ifs with h
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast np)
      · rw [← mul_inv_rev]
        apply inv_anti₀
        · exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero h) qp
        · exact_mod_cast Nat.div_mul_le_self n q
    _ = ∑ z ∈ S.image idx, w z.1 := (Finset.sum_image (f := fun z : ℕ×ℕ => w z.1) inj).symm
    _ ≤ ∑ z ∈ J ×ˢ R, w z.1 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => nn z.1)
    _ = (∑ k ∈ J,w k)*q.totient := by
      rw [Finset.sum_product,Finset.sum_mul]
      simp [R,Nat.totient_eq_card_coprime,mul_comm]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right base (Nat.cast_nonneg q.totient)).trans
      have qr : (q:ℝ)≠0 := by exact_mod_cast qp.ne'
      field_simp
      ring_nf
      exact le_rfl


private lemma coprime_factor_sum (M : Finset ℕ) {U q : ℕ}
    (sub : M ⊆ (Finset.Icc 1 U).filter q.Coprime) : (∑ n ∈ M, (n.totient:ℝ)⁻¹) =
  ∑ d ∈ ((Finset.Icc 1 U).filter Squarefree).filter q.Coprime, (d.totient:ℝ)⁻¹ *
    ∑ n ∈ M.filter (d ∣ ·), (n:ℝ)⁻¹ := by
  rw [factor_sum _ U (sub.trans (Finset.filter_subset _ _))]
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro d hd bad
  have e : M.filter (d∣·) = ∅ := Finset.filter_eq_empty_iff.mpr (by
    intro n hn dn
    exact bad (Finset.mem_filter.mpr ⟨hd,(Finset.mem_filter.mp (sub hn)).2.of_dvd_right dn⟩))
  simp [e]


private lemma coprime_multiples_harmonic {U d q : ℕ} (dp : 0<d) (qp : 0<q) : (∑ n ∈ ((Finset.Icc 1 U).filter q.Coprime).filter (d∣·),(n:ℝ)⁻¹) ≤
  (d:ℝ)⁻¹*((q.totient:ℝ)/q*((q:ℝ)+1+Real.log (U/q : ℕ))) := by
  let J := (Finset.Icc 1 U).filter q.Coprime
  let I := J.filter (d∣·)
  have rep {n : ℕ} (hn : n∈I) : n/d*d=n := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  have inj : (I : Set ℕ).InjOn (·/d) := fun u hu v hv e =>
    (rep hu).symm.trans ((congrArg (· * d) e).trans (rep hv))
  have sub : I.image (·/d) ⊆ J := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨iw,cp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    obtain ⟨np,nu⟩ := Finset.mem_Icc.mp iw
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd np (Finset.mem_filter.mp hn).2) dp,(Nat.div_le_self ..).trans nu⟩,
      cp.of_dvd_right ⟨d,(rep hn).symm⟩⟩
  calc
    _ = ∑ n ∈ I, (d:ℝ)⁻¹*((n/d:ℕ):ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro n hn
      have e : ((n/d:ℕ):ℝ)*d=n := by exact_mod_cast rep hn
      rw [← e,mul_inv_rev]
    _ = (d:ℝ)⁻¹ * ∑ k ∈ I.image (·/d), (k:ℝ)⁻¹ := by rw [Finset.sum_image inj,Finset.mul_sum]
    _ ≤ (d:ℝ)⁻¹ * ∑ k ∈ J, (k:ℝ)⁻¹ := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_coprime qp U) (by positivity)

/-- A corrected form of the global estimate in Lemma 2.8. Its leading coefficient is
C h(q) for q dividing six. Keeping the first residue block costs q. -/

theorem reciprocal_totient_coprime_prefix :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {q : ℕ} (_qp : 0<q) (U : ℕ),
    (∑ n ∈ (Finset.Icc 1 U).filter q.Coprime, (n.totient:ℝ)⁻¹) ≤
        localFixedMeanCoefficient q*((q:ℝ)+1+Real.log (U/q : ℕ)) := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient q qp U
  rw [coprime_factor_sum _ (Finset.Subset.refl _)]
  let T := ((Finset.Icc 1 U).filter Squarefree).filter q.Coprime
  let R := (q.totient:ℝ)/q*((q:ℝ)+1+Real.log (U/q : ℕ))
  have rr : 0≤R := mul_nonneg (by positivity) (by linarith [Real.log_natCast_nonneg (U/q),Nat.cast_nonneg (α := ℝ) q])
  calc
    _ ≤ ∑ d ∈ T, ((d:ℝ)*d.totient)⁻¹*R := by
      apply Finset.sum_le_sum
      intro d hd
      have dp := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      calc
        _ ≤ (d.totient:ℝ)⁻¹*((d:ℝ)⁻¹*R) :=
          mul_le_mul_of_nonneg_left (coprime_multiples_harmonic dp qp) (by positivity)
        _ = _ := by ring
    _ = (∑ d ∈ T, ((d:ℝ)*d.totient)⁻¹)*R := (Finset.sum_mul ..).symm
    _ ≤ (localFixedEulerC/localFixedLocalEuler q)*R := mul_le_mul_of_nonneg_right (coprime_euler_bound _ qp) rr
    _ = _ := by unfold R localFixedMeanCoefficient; ring


private lemma period_card (lo hi q : ℕ) (qp : 0<q) : ((Finset.Ioc lo hi).filter q.Coprime).card ≤ ((hi-lo+q-1)/q)*q.totient := by
  let C := hi-lo
  let V := (Finset.Icc 1 C).filter fun h => q.Coprime (0+1*(hi+1-h))
  have emb : ((Finset.Ioc lo hi).filter q.Coprime).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun z => hi+1-z)
    · intro z hz
      obtain ⟨iz,cp⟩ := Finset.mem_filter.mp hz
      obtain ⟨lz,zh⟩ := Finset.mem_Ioc.mp iz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by dsimp [C]; omega),
        by simpa only [one_mul,zero_add,Nat.sub_sub_self (by omega : z≤hi+1)] using cp⟩
    · intro z hz r hr e
      have zh := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1).2
      have rh := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2
      change hi+1-z=hi+1-r at e
      omega
  exact emb.trans
    (OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic.progression_sieve_bound
      (a := 0) (m := 1) (y := hi+1) (H := C) qp (Nat.coprime_one_right _) (by dsimp [C]; omega))


private lemma coprime_multiples_interval {A U d q : ℕ} (ap : 0<A) (au : A≤U)
    (dp : 0<d) (qp : 0<q) : (∑ n ∈ ((Finset.Ioc A U).filter q.Coprime).filter (d∣·), (n:ℝ)⁻¹) ≤
  (1/(A:ℝ))*(q.totient:ℝ)*(((U:ℝ)-A)/(d*q)+1) := by
  let I := ((Finset.Ioc A U).filter q.Coprime).filter (d∣·)
  let C := U/d-A/d
  let K := (C+q-1)/q
  have rep {n : ℕ} (hn : n∈I) : n/d*d=n := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  have card : I.card ≤ K*q.totient := by
    apply le_trans _ (period_card (A/d) (U/d) q qp)
    apply Finset.card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨iw,cp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      obtain ⟨an,nu⟩ := Finset.mem_Ioc.mp iw
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul dp).mpr (by rw [rep hn]; exact an),Nat.div_le_div_right nu⟩,
        cp.of_dvd_right ⟨d,(rep hn).symm⟩⟩
    · intro n hn m hm e
      exact (rep hn).symm.trans ((congrArg (· * d) e).trans (rep hm))
  have num : (K:ℝ) ≤ ((U:ℝ)-A)/(d*q)+1 := by
    by_cases none : C=0
    · have z : K=0 := by dsimp [K]; rw [none,zero_add]; exact Nat.div_eq_of_lt (by omega)
      have : (0:ℝ)≤((U:ℝ)-A)/(d*q) := div_nonneg (sub_nonneg.mpr (by exact_mod_cast au)) (by positivity)
      rw [z,Nat.cast_zero]
      linarith
    have cadd : C-1+(A/d+1) = U/d := by dsimp [C] at *; omega
    have cm : (C-1)*d+(A/d+1)*d=U/d*d := by rw [← Nat.add_mul,cadd]
    have top := Nat.div_mul_le_self U d
    have bot := Nat.lt_mul_div_succ A dp
    rw [Nat.mul_comm d (A/d+1)] at bot
    have cd : (C-1)*d ≤ U-A := by omega
    have block := Nat.div_mul_le_self (C+q-1) q
    have ek : K*q≤C-1+q := by change ((C+q-1)/q)*q≤_; omega
    have ed := Nat.mul_le_mul_right d ek
    rw [Nat.add_mul] at ed
    have h : K*(d*q)≤(U-A)+d*q := by
      calc
        _ = K*q*d := by ring
        _ ≤ (C-1)*d+q*d := ed
        _ ≤ (U-A)+d*q := by rw [Nat.mul_comm d q]; omega
    have rh : (K:ℝ)*(d*q)≤((U:ℝ)-A)+d*q := by rw [← Nat.cast_sub au]; exact_mod_cast h
    have pos : (0:ℝ)<(d:ℝ)*q := by exact_mod_cast Nat.mul_pos dp qp
    rw [← sub_le_iff_le_add,(le_div_iff₀ pos)]
    linarith only [rh]
  have ct : (I.card:ℝ)≤K*(q.totient:ℝ) := by exact_mod_cast card
  calc
    _ ≤ ∑ _n ∈ I, (A:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      apply inv_anti₀ (by exact_mod_cast ap)
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1.le
    _ = (1/(A:ℝ))*I.card := by simp [mul_comm,one_div]
    _ ≤ (1/(A:ℝ))*(K*(q.totient:ℝ)) := mul_le_mul_of_nonneg_left ct (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm (1/(A:ℝ)) (q.totient:ℝ) _,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left num (by positivity)) (by positivity)

/-- Corrected short-interval estimate. For q dividing six its main coefficient
is exactly C h(q). The first residue block adds q to the logarithmic error. -/

theorem reciprocal_totient_coprime_short :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {A U q : ℕ} (_ap : 0<A) (_au : A≤U) (_qp : 0<q),
    (∑ n ∈ (Finset.Ioc A U).filter q.Coprime, (n.totient:ℝ)⁻¹) ≤
      localFixedMeanCoefficient q*((U:ℝ)-A+q.totient*((q:ℝ)+1+Real.log (U/q : ℕ)))/A := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient A U q ap au qp
  let T := ((Finset.Icc 1 U).filter Squarefree).filter q.Coprime
  let J := (Finset.Icc 1 U).filter q.Coprime
  have sub : (Finset.Ioc A U).filter q.Coprime ⊆ J := by
    intro n hn
    obtain ⟨iw,cp⟩ := Finset.mem_filter.mp hn
    obtain ⟨an,nu⟩ := Finset.mem_Ioc.mp iw
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ap.trans an,nu⟩,cp⟩
  rw [coprime_factor_sum _ sub]
  let slope := ((U:ℝ)-A)/A*((q.totient:ℝ)/q)
  let err := (q.totient:ℝ)/A
  have pos : 0 ≤ slope := mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast au)) (by positivity)) (by positivity)
  have error : (∑ d ∈ T, (d.totient:ℝ)⁻¹) ≤ localFixedMeanCoefficient q*((q:ℝ)+1+Real.log (U/q : ℕ)) := by
    apply le_trans _ (reciprocal_totient_coprime_prefix qp U)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro d hd
    obtain ⟨hs,cp⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,cp⟩
  calc
    _ ≤ ∑ d ∈ T, (((d:ℝ)*d.totient)⁻¹*slope+(d.totient:ℝ)⁻¹*err) := by
      apply Finset.sum_le_sum
      intro d hd
      have dp := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      apply (mul_le_mul_of_nonneg_left (coprime_multiples_interval ap au dp qp)
        (by positivity : 0≤(d.totient:ℝ)⁻¹)).trans_eq
      unfold slope err
      ring
    _ = (∑ d ∈ T, ((d:ℝ)*d.totient)⁻¹)*slope + (∑ d ∈ T, (d.totient:ℝ)⁻¹)*err := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
    _ ≤ (localFixedEulerC/localFixedLocalEuler q)*slope + (localFixedMeanCoefficient q*((q:ℝ)+1+Real.log (U/q : ℕ)))*err :=
      add_le_add (mul_le_mul_of_nonneg_right (coprime_euler_bound _ qp) pos)
        (mul_le_mul_of_nonneg_right error (by dsimp [err]; positivity))
    _ = _ := by unfold localFixedMeanCoefficient slope err; ring

/-- Apply the corrected estimate to the inner y-sum on p. 25. The exact
cutoff U retains both D and the α-dependent slope. For q=gcd(a,6),
`meanCoefficient_six` supplies the four values of C h(q). -/

theorem small_height_brun_corrected :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedBrunTitchmarshAP : Prop :=
    ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
      (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
        2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {n D a q : ℕ} {G : ℝ} (_bt : localFixedBrunTitchmarshAP)
      (_hn : 2≤n) (_gp : 0<G) (_thin : 1000*G≤n) (_ap : 0<a) (_an : a≤n)
      (_qa : q∣a) (_small : 100*(D:ℝ)^2≤G),
    ((∑ p ∈ localFixedWindow n a G, (localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤
      ∑ x ∈ localFixedFirst n D (localFixedLower n a G) q,
        let U := min D (n*x/localFixedLower n a G)
        (2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) *
          (localFixedMeanCoefficient q*((U:ℝ)-x+q.totient*((q:ℝ)+1+Real.log (U/q : ℕ)))/x) := by
  intro localFixedPairs localFixedWindow localFixedLower localFixedFirst localFixedBrunTitchmarshAP localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient n D a q G bt hn gp thin ap an qa small
  apply (small_height_brun_rows bt hn gp thin ap an qa small).trans
  apply Finset.sum_le_sum
  intro x hx
  let L := localFixedLower n a G
  let U := min D (n*x/L)
  obtain ⟨iw,cut,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨xmin,xd⟩ := Finset.mem_Icc.mp iw
  have xp : 0<x := by omega
  have lp : 0<L := by
    have nr : (2:ℝ)≤n := by exact_mod_cast hn
    have ar : (a:ℝ)≤n := by exact_mod_cast an
    have raw := Nat.le_ceil (2*(n:ℝ)-2*G)
    have lo : a<⌈2*(n:ℝ)-2*G⌉₊ := by exact_mod_cast (show (a:ℝ)<⌈2*(n:ℝ)-2*G⌉₊ by linarith)
    exact Nat.sub_pos_of_lt lo
  have ln : L≤n := by
    by_contra! h
    change L≤(n-L)*x at cut
    rw [Nat.sub_eq_zero_of_le h.le,zero_mul] at cut
    omega
  have xu : x≤U := le_min xd ((Nat.le_div_iff_mul_le lp).mpr (by
    simpa only [Nat.mul_comm x] using Nat.mul_le_mul_left x ln))
  have xr : (0:ℝ)<x := by exact_mod_cast xp
  have cap : 100*(x:ℝ)^2≤G := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ xr.le (by exact_mod_cast xd : (x:ℝ)≤D) 2) (by norm_num)).trans small
  have logp : 0<Real.log (0.99*G/(x:ℝ)^2) := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  exact mul_le_mul_of_nonneg_left (reciprocal_totient_coprime_short xp xu (Nat.pos_of_dvd_of_pos qa ap))
    (by positivity)

end Erdos402.SectionFive.Fixed

namespace Erdos402.SectionFive.Fixed

open Erdos402.SectionFive.Geometry

/-- Reindex the fixed-coordinate prime sum restricted to y > K by its cofactor.
The exact prime test survives, and only cofactors through n/(K+1)² occur. -/

theorem fixed_tail_layers :
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  ∀ {n D a q K : ℕ} {G : ℝ}
      (_ap : 0<a) (_an : a≤n) (_qa : q∣a),
    (∑ p ∈ localFixedWindow n a G, ((localFixedPairs n D (p-a)).filter (fun z => K<z.2)).card) ≤
      ∑ l ∈ (Finset.Icc 1 (n/(K+1)^2)).filter q.Coprime,
        ((localGeometryLayer n ⌊2*G⌋₊ D q l).filter
          (fun z => K<z.2 ∧ (a+l*z.1*z.2).Prime)).card := by
  intro localGeometryLayer localFixedPairs localFixedWindow n D a q K G ap an qa
  let P := (k : ℕ) × (ℕ × ℕ)
  let enc : P → P := fun z => ⟨(z.1-a)/(z.2.1*z.2.2), z.2⟩
  let dec : P → P := fun z => ⟨a+z.1*z.2.1*z.2.2,z.2⟩
  have forward {p x y : ℕ} (w : p∈localFixedWindow n a G) (h : (x,y)∈localFixedPairs n D (p-a))
      (kx : K<y) :
      let l := (p-a)/(x*y)
      p=a+l*x*y ∧ l∈(Finset.Icc 1 (n/(K+1)^2)).filter q.Coprime ∧
        (x,y)∈(localGeometryLayer n ⌊2*G⌋₊ D q l).filter (fun z => K<z.2 ∧ (a+l*z.1*z.2).Prime) := by
    obtain ⟨wp,pr,lo,_,pa⟩ := Finset.mem_filter.mp w
    have np := (Finset.mem_Ioc.mp wp).1
    have am : a≤p := by omega
    have mp : 0<p-a := by omega
    have mn : p-a≤n := by omega
    have wid : n-(p-a)≤⌊2*G⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub mn,Nat.cast_sub am]
      have ar : (a:ℝ)≤n := by exact_mod_cast an
      linarith
    obtain ⟨box,xy,_,_⟩ := Finset.mem_filter.mp h
    obtain ⟨bx,_⟩ := Finset.mem_product.mp box
    have xp : 0<x := by have := (Finset.mem_Icc.mp bx).1; omega
    have yp : 0<y := by change x<y at xy; omega
    obtain ⟨l,lp,eq,cap,_,_⟩ :=
      OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic.divisor_pair_parameters mp mn wid h
    have val : (p-a)/(x*y)=l := by
      rw [eq,mul_assoc,Nat.mul_div_cancel _ (show 0<x*y by positivity)]
    dsimp only
    rw [val]
    have cp : q.Coprime (p-a) :=
      ((Nat.coprime_sub_self_right am).mpr
        ((pr.coprime_iff_not_dvd.mpr fun d => (show a<p by omega).not_ge (Nat.le_of_dvd ap d)).symm)).of_dvd_left qa
    rw [eq] at cp
    have cl : q.Coprime l := ((Nat.coprime_mul_iff_right.mp cp).1).of_dvd_right (dvd_mul_right l x)
    have ky : K+1≤y := kx
    have cutoff : l≤n/(K+1)^2 := (Nat.le_div_iff_mul_le (by positivity)).mpr
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ky 2)).trans cap)
    have reconstruct : p=a+l*x*y := by omega
    refine ⟨reconstruct, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lp,cutoff⟩,cl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨box,xy,?_,cap,cp⟩,kx,reconstruct ▸ pr⟩⟩
    change n-⌊2*G⌋₊≤l*x*y
    omega
  rw [← Finset.card_sigma,← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn enc
  · rintro ⟨p,x,y⟩ hz
    obtain ⟨w,h⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hxy,kx⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sigma.mpr (forward w hxy kx).2
  · have back (z : P) (hz : z∈(localFixedWindow n a G).sigma (fun p =>
          (localFixedPairs n D (p-a)).filter (fun b => K<b.2))) : dec (enc z)=z := by
      obtain ⟨p,x,y⟩ := z
      obtain ⟨w,h⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hxy,kx⟩ := Finset.mem_filter.mp h
      change (⟨a+(p-a)/(x*y)*x*y,(x,y)⟩ : P) = ⟨p,(x,y)⟩
      rw [← (forward w hxy kx).1]
    intro z hz b hb eq
    exact (back z hz).symm.trans ((congrArg dec eq).trans (back b hb))

/-- With K = floor(√G/10), every cofactor of the large-factor slice is at
most 100n/G, the explicit cutoff on page 30. -/

theorem tail_cofactor_cutoff {n : ℕ} {G : ℝ} (gp : 0<G) : (↑(n/(⌊Real.sqrt G/10⌋₊+1)^2:ℕ):ℝ) ≤ 100*n/G := by
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let K := ⌊Real.sqrt G/10⌋₊
  have localFixedLower : Real.sqrt G<10*((K:ℝ)+1) := by
    have h := Nat.lt_floor_add_one (Real.sqrt G/10)
    dsimp [K]
    linarith
  have sq : G≤100*((K:ℝ)+1)^2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg _) localFixedLower.le
    nlinarith only [h,Real.sq_sqrt gp.le]
  have rn : (↑(n/(K+1)^2:ℕ):ℝ)*((K:ℝ)+1)^2 ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n ((K+1)^2)
  apply (le_div_iff₀ gp).mpr
  calc
    _ ≤ (↑(n/(K+1)^2:ℕ):ℝ)*(100*((K:ℝ)+1)^2) := mul_le_mul_of_nonneg_left sq (by positivity)
    _ ≤ _ := by linarith only [rn]

/-- A bound on the large-factor prime sum after summing all cofactor layers.
The main term retains three factors φ(q)/q. -/

theorem fixed_tail_explicit :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  ∀ {n D a q : ℕ} {G : ℝ}
      (_ap : 0<a) (_an : a≤n) (_qa : q∣a) (_gp : 0<G) (_thin : 1000*G≤n),
    let U := 2*G/Real.sqrt n
    let b := 100*n/G
    let r := (q.totient:ℝ)/q
    (↑(∑ p ∈ localFixedWindow n a G, ((localFixedPairs n D (p-a)).filter
      (fun z => ⌊Real.sqrt G/10⌋₊<z.2)).card : ℕ):ℝ) ≤
        1.01/4*r^3*(U^2*(Real.log (3*b)+q)+3*q*U*(2*Real.sqrt b+q)+2*(q:ℝ)^2*(b+q)) := by
  intro localFixedPairs localFixedWindow n D a q G ap an qa gp thin
  let localGeometryLayer (n W D q l : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ n-W ≤ l*z.1*z.2 ∧ l*z.2^2 ≤ n ∧ q.Coprime (l*z.1*z.2))
  let localGeometryRows (n W D q l : ℕ) : Finset ℕ :=
    (Finset.Icc 2 (min D (n/l).sqrt)).filter
      (fun x => q.Coprime x ∧ n-W ≤ l*x*(n/l).sqrt)
  have localFixedFixed_tail_layers :
    ∀ {n D a q K : ℕ} {G : ℝ}
        (ap : 0<a) (an : a≤n) (qa : q∣a),
      (∑ p ∈ localFixedWindow n a G, ((localFixedPairs n D (p-a)).filter (fun z => K<z.2)).card) ≤
        ∑ l ∈ (Finset.Icc 1 (n/(K+1)^2)).filter q.Coprime,
          ((localGeometryLayer n ⌊2*G⌋₊ D q l).filter
            (fun z => K<z.2 ∧ (a+l*z.1*z.2).Prime)).card := @Erdos402.SectionFive.Fixed.fixed_tail_layers
  intro U b r
  let K := ⌊Real.sqrt G/10⌋₊
  let s := (Finset.Icc 1 (n/(K+1)^2)).filter q.Coprime
  let count (l : ℕ) := ((localGeometryLayer n ⌊2*G⌋₊ D q l).filter
    (fun z => K<z.2 ∧ (a+l*z.1*z.2).Prime)).card
  have np := ap.trans_le an
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have qp := Nat.pos_of_dvd_of_pos qa ap
  have bp : 0<b := by dsimp [b]; positivity
  have one : 1≤4*b := by
    dsimp [b]
    rw [← mul_div_assoc,le_div_iff₀ gp]
    linarith
  have mem {l : ℕ} (hl : l∈s) : 0<l ∧ l.Coprime q ∧ (99/100:ℝ)*1≤l ∧ (l:ℝ)≤b := by
    obtain ⟨il,cp⟩ := Finset.mem_filter.mp hl
    obtain ⟨lp,le⟩ := Finset.mem_Icc.mp il
    have lr : (1:ℝ)≤l := by exact_mod_cast lp
    exact ⟨lp,cp.symm,by linarith, (by exact_mod_cast le : (l:ℝ)≤(↑(n/(K+1)^2:ℕ):ℝ)).trans
      (tail_cofactor_cutoff gp)⟩
  have localGeometryRows (l : ℕ) (hl : l∈s) :
      (count l:ℝ) ≤ 1.01/4*r^2*(U/Real.sqrt l+q)*(U/Real.sqrt l+2*q) := by
    have sub : count l ≤ (localGeometryLayer n ⌊2*G⌋₊ D q l).card := Finset.card_filter_le ..
    exact (by exact_mod_cast sub : (count l:ℝ) ≤ _).trans
      (Lemma51.layer_bound np (mem hl).1 qp (Nat.floor_le (show 0≤2*G by positivity)) (by linarith))
  have sum := WeightedSum.sum_triangles_to qp (show 0<U by dsimp [U]; positivity)
    (by norm_num : (0:ℝ)<1) bp one s count (fun l hl => mem hl) localGeometryRows
  have tail := localFixedFixed_tail_layers (D:=D) (K:=K) (G:=G) ap an qa
  have rn : (↑(∑ p ∈ localFixedWindow n a G, ((localFixedPairs n D (p-a)).filter (fun z => K<z.2)).card : ℕ):ℝ)
      ≤ ∑ l ∈ s, (count l:ℝ) := by exact_mod_cast tail
  exact rn.trans (by simpa only [div_one] using sum)

/-- The large-factor part of the expanded page-31 bound, before division by
the Euler constant. This form only involves q, G and n. -/

theorem fixed_tail_page31 :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  ∀ {n D a q : ℕ} {G : ℝ} (_ap : 0<a) (_an : a≤n)
      (_qa : q∣a) (_q6 : q∣6) (_gp : 0<G) (_thin : 1000*G≤n),
    let r := (q.totient:ℝ)/q
    (↑(∑ p ∈ localFixedWindow n a G, ((localFixedPairs n D (p-a)).filter
      (fun z => ⌊Real.sqrt G/10⌋₊<z.2)).card : ℕ):ℝ) ≤
      2*r^3*((G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
        42*q*Real.sqrt G + 76*(q:ℝ)^2*(n/G)) := by
  intro localFixedPairs localFixedWindow n D a q G ap an qa q6 gp thin
  have localFixedFixed_tail_explicit :
    ∀ {n D a q : ℕ} {G : ℝ}
        (ap : 0<a) (an : a≤n) (qa : q∣a) (gp : 0<G) (thin : 1000*G≤n),
      let U := 2*G/Real.sqrt n
      let b := 100*n/G
      let r := (q.totient:ℝ)/q
      (↑(∑ p ∈ localFixedWindow n a G, ((localFixedPairs n D (p-a)).filter
        (fun z => ⌊Real.sqrt G/10⌋₊<z.2)).card : ℕ):ℝ) ≤
          1.01/4*r^3*(U^2*(Real.log (3*b)+q)+3*q*U*(2*Real.sqrt b+q)+2*(q:ℝ)^2*(b+q)) := @Erdos402.SectionFive.Fixed.fixed_tail_explicit
  intro r
  let u := G/Real.sqrt n
  let v := (n:ℝ)/G
  have nr : 0<(n:ℝ) := by exact_mod_cast ap.trans_le an
  have qp := Nat.pos_of_dvd_of_pos qa ap
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have qs : (q:ℝ)≤6 := by exact_mod_cast Nat.le_of_dvd (by decide : 0<6) q6
  have up : 0<u := by dsimp [u]; positivity
  have v1 : 1≤v := (one_le_div gp).mpr (by linarith)
  have vp : 0<v := by linarith
  have gs := Real.sqrt_pos.mpr gp
  have ns := Real.sqrt_pos.mpr nr
  have uBound : u≤Real.sqrt G := by
    apply (div_le_iff₀ ns).mpr
    calc
      G = Real.sqrt G*Real.sqrt G := (Real.mul_self_sqrt gp.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) gs.le
  have uv : u*Real.sqrt (100*v) = 10*Real.sqrt G := by
    dsimp [u,v]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤100),Real.sqrt_div nr.le]
    norm_num
    field_simp
    nlinarith only [Real.sq_sqrt gp.le]
  have usq : u^2 = G^2/n := by dsimp [u]; rw [div_pow,Real.sq_sqrt nr.le]
  have logpos : 0≤Real.log (100*v/q) := Real.log_nonneg ((one_le_div qr).mpr (by linarith))
  have lg : Real.log (3*(100*v)) = Real.log (100*v/q)+Real.log 3+Real.log q := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_div (by positivity) qr.ne']
    ring
  have hlog : 1.01*(Real.log (3*(100*v))+q) ≤ 2*(Real.log (100*v/q)+q+1) := by
    rw [lg]
    linarith [Real.log_le_sub_one_of_pos qr,Real.log_three_lt_d9]
  have qbound : (q:ℝ)^2*u ≤ 6*q*Real.sqrt G := by
    calc
      _ ≤ (q:ℝ)^2*Real.sqrt G := mul_le_mul_of_nonneg_left uBound (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right qs (mul_nonneg qr.le gs.le)]
  have q3 : (q:ℝ)^3 ≤ 6*(q:ℝ)^2*v := by
    have a := mul_le_mul_of_nonneg_right qs (sq_nonneg (q:ℝ))
    have b := mul_le_mul_of_nonneg_left v1 (show 0≤6*(q:ℝ)^2 by positivity)
    nlinarith only [a,b]
  have base : 1.01/4*((2*u)^2*(Real.log (3*(100*v))+q)+
      3*q*(2*u)*(2*Real.sqrt (100*v)+q)+2*(q:ℝ)^2*(100*v+q)) ≤
      2*(u^2*(Real.log (100*v/q)+q+1)+42*q*Real.sqrt G+76*(q:ℝ)^2*v) := by
    have one := mul_le_mul_of_nonneg_left hlog (sq_nonneg u)
    have cross := congrArg (fun t : ℝ => (q:ℝ)*t) uv
    nlinarith only [one,cross,qbound,q3,mul_nonneg qr.le gs.le,mul_nonneg (sq_nonneg (q:ℝ)) vp.le]
  apply (localFixedFixed_tail_explicit (D:=D) ap an qa gp thin).trans
  rw [show 100*(n:ℝ)/G=100*v by dsimp [v]; ring]
  rw [← usq]
  have z : 2*G/Real.sqrt n = 2*u := by dsimp [u]; ring
  rw [z]
  change 1.01/4*r^3*_ ≤ 2*r^3*(u^2*(Real.log (100*v/q)+q+1)+42*q*Real.sqrt G+76*(q:ℝ)^2*v)
  have r0 : 0≤r^3 := by dsimp [r]; positivity
  exact (by nlinarith only [mul_le_mul_of_nonneg_left base r0])

end Erdos402.SectionFive.Fixed

namespace Erdos402.SectionFive.Fixed

/-- A partial sum with rational terms rounded down certifies the numerical
Euler-constant lower bound needed on page 32. -/

theorem eulerC_lower :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  (1.938:ℝ) ≤ localFixedEulerC := by
  intro localFixedEulerTerm localFixedEulerC
  let S := (Finset.Icc 1 200).filter Squarefree
  have finite : 19380000 ≤ ∑ d ∈ S, 10000000/(d*d.totient) := by decide +kernel
  have row (d : ℕ) (_ : d∈S) : (↑(10000000/(d*d.totient):ℕ):ℝ) ≤
      10000000*((d:ℝ)*d.totient)⁻¹ := by
    simpa only [Nat.cast_ofNat,Nat.cast_mul,div_eq_mul_inv] using
      (Nat.cast_div_le (m:=10000000) (n:=d*d.totient) (α:=ℝ))
  have cross := Finset.sum_le_sum row
  rw [← Nat.cast_sum,← Finset.mul_sum] at cross
  have cert : (19380000:ℝ) ≤ (↑(∑ d ∈ S, 10000000/(d*d.totient):ℕ):ℝ) := by exact_mod_cast finite
  have lowerSum := partial_le_eulerC (Finset.Icc 1 200)
  change ∑ d ∈ S, ((d:ℝ)*d.totient)⁻¹ ≤ localFixedEulerC at lowerSum
  linarith only [lowerSum,cert,cross]

/-- The largest ratio (φ(q)/q)³/h(q)² is 9/8, at q=2. The partial Euler
sum is already large enough for the factor 0.3 in Lemma 5.2. -/

theorem density_cube_le :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {q : ℕ} (_q6 : q∣6),
    ((q.totient:ℝ)/q)^3 ≤ 0.3*(localFixedMeanCoefficient q)^2 := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient q q6
  have localFixedMeanCoefficient_six :
    ∀ (q : ℕ) (h : q∣6),
      localFixedMeanCoefficient q = localFixedEulerC*(if q=1 then 1 else if q=2 then 1/3 else if q=3 then 4/7 else 4/21) := @Erdos402.SectionFive.Fixed.meanCoefficient_six
  rw [localFixedMeanCoefficient_six q q6]
  have es : (1.938:ℝ)^2 ≤ localFixedEulerC^2 := (sq_le_sq₀ (by norm_num) (by linarith [eulerC_lower])).mpr eulerC_lower
  have qs : q ∈ ({1,2,3,6}:Finset ℕ) := by
    have h : q ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨q6,by decide⟩
    rwa [show Nat.divisors 6 = {1,2,3,6} by decide] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at qs
  rcases qs with rfl|rfl|rfl|rfl <;> norm_num [show Nat.totient 1=1 by decide,
    show Nat.totient 2=1 by decide,show Nat.totient 3=2 by decide,show Nat.totient 6=2 by decide] <;>
    nlinarith only [es]


theorem fixed_tail_page32 :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedTailBound (n : ℕ) (q : ℕ) (G : ℝ) : ℝ :=
    2*(localFixedMeanCoefficient q)^2*((3/10)*(G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
      13*q*Real.sqrt G + 23*(q:ℝ)^2*(n/G))
  ∀ {n D a q : ℕ} {G : ℝ} (_ap : 0<a) (_an : a≤n)
      (_qa : q∣a) (_q6 : q∣6) (_gp : 0<G) (_thin : 1000*G≤n),
    (↑(∑ p ∈ localFixedWindow n a G, ((localFixedPairs n D (p-a)).filter
      (fun z => ⌊Real.sqrt G/10⌋₊<z.2)).card : ℕ):ℝ) ≤ localFixedTailBound n q G := by
  intro localFixedPairs localFixedWindow localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedTailBound n D a q G ap an qa q6 gp thin
  have localFixedFixed_tail_page31 :
    ∀ {n D a q : ℕ} {G : ℝ} (_ap : 0<a) (_an : a≤n)
        (_qa : q∣a) (_q6 : q∣6) (_gp : 0<G) (_thin : 1000*G≤n),
      let r := (q.totient:ℝ)/q
      (↑(∑ p ∈ localFixedWindow n a G, ((localFixedPairs n D (p-a)).filter
        (fun z => ⌊Real.sqrt G/10⌋₊<z.2)).card : ℕ):ℝ) ≤
        2*r^3*((G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
          42*q*Real.sqrt G + 76*(q:ℝ)^2*(n/G)) := @Erdos402.SectionFive.Fixed.fixed_tail_page31
  have localFixedDensity_cube_le :
    ∀ {q : ℕ} (q6 : q∣6),
      ((q.totient:ℝ)/q)^3 ≤ 0.3*(localFixedMeanCoefficient q)^2 := @Erdos402.SectionFive.Fixed.density_cube_le
  let v := (n:ℝ)/G
  have qr : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_dvd_of_pos qa ap
  have qs : (q:ℝ)≤6 := by exact_mod_cast Nat.le_of_dvd (by decide : 0<6) q6
  have geo : 1≤(100*(n:ℝ)/G)/q := (one_le_div qr).mpr ((le_div_iff₀ gp).mpr
    (by nlinarith only [thin,mul_le_mul_of_nonneg_right qs gp.le,gp]))
  let l := Real.log ((100*(n:ℝ)/G)/q)+(q:ℝ)+1
  have l0 : 0≤l := by dsimp [l]; linarith [Real.log_nonneg geo]
  let main := (G^2/n)*l
  let cross := (q:ℝ)*Real.sqrt G
  let boundary := (q:ℝ)^2*v
  have main0 : 0 ≤ main := by dsimp [main]; positivity
  have cross0 : 0≤cross := by dsimp [cross]; positivity
  have boundary0 : 0≤boundary := by dsimp [boundary,v]; positivity
  apply (localFixedFixed_tail_page31 (D:=D) ap an qa q6 gp thin).trans
  have input := mul_le_mul_of_nonneg_right (localFixedDensity_cube_le q6)
    (show 0 ≤ main+42*cross+76*boundary by positivity)
  change _ ≤ 2*(localFixedMeanCoefficient q)^2*((3/10)*(G^2/n)*l+13*q*Real.sqrt G+23*(q:ℝ)^2*v)
  have ce := mul_nonneg (sq_nonneg (localFixedMeanCoefficient q)) cross0
  have be := mul_nonneg (sq_nonneg (localFixedMeanCoefficient q)) boundary0
  dsimp [main,cross,boundary] at input ce be
  change 2*((q.totient:ℝ)/q)^3*((G^2/n)*l+42*q*Real.sqrt G+76*(q:ℝ)^2*v) ≤ _
  nlinarith only [input,ce,be]

/-- Truncating the larger divisor at K retains precisely the original pairs
of height min(D,K), including the cutoff when it is integral. -/

theorem cut_pairs :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  ∀ (n D m K : ℕ),
    ((localFixedPairs n D m).filter (fun z => z.2≤K)) = localFixedPairs n (min D K) m := by
  intro localFixedPairs n D m K
  ext z
  obtain ⟨x,y⟩ := z
  simp only [localFixedPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,le_min_iff]
  omega

/-- Both pieces of Lemma 5.2 together for every D. The small-divisor rows use
the corrected restricted-totient estimate. The large-divisor rows have the
page-32 coefficients 0.3, 13 and 23. Brun–Titchmarsh is an explicit input. -/

theorem fixed_all_heights :
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedBrunTitchmarshAP : Prop :=
    ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
      (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
        2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedTailBound (n : ℕ) (q : ℕ) (G : ℝ) : ℝ :=
    2*(localFixedMeanCoefficient q)^2*((3/10)*(G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
      13*q*Real.sqrt G + 23*(q:ℝ)^2*(n/G))
  let localFixedSmallRows (n D a q : ℕ) (G : ℝ) : ℝ :=
    let H := min D ⌊Real.sqrt G/10⌋₊
    let L := localFixedLower n a G
    (∑ x ∈ localFixedFirst n H L q,
      let U := min H (n*x/L)
      (2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) *
        (localFixedMeanCoefficient q*((U:ℝ)-x+q.totient*((q:ℝ)+1+Real.log (U/q : ℕ)))/x))
  let localFixedRowCost (n D a q : ℕ) (G : ℝ) : ℝ :=
    localFixedSmallRows n D a q G + localFixedTailBound n q G
  ∀ {n D a q : ℕ} {G : ℝ} (_bt : localFixedBrunTitchmarshAP)
      (_hn : 2≤n) (_gp : 0<G) (_thin : 1000*G≤n) (_ap : 0<a) (_an : a≤n)
      (_qa : q∣a) (_q6 : q∣6),
    (↑(∑ p ∈ localFixedWindow n a G, (localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤ localFixedRowCost n D a q G := by
  intro localFixedPairs localFixedWindow localFixedLower localFixedFirst localFixedBrunTitchmarshAP localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedTailBound localFixedSmallRows localFixedRowCost n D a q G bt hn gp thin ap an qa q6
  have localFixedCut_pairs :
    ∀ (n D m K : ℕ),
      ((localFixedPairs n D m).filter (fun z => z.2≤K)) = localFixedPairs n (min D K) m := @Erdos402.SectionFive.Fixed.cut_pairs
  unfold localFixedRowCost localFixedSmallRows
  dsimp only
  let H := min D ⌊Real.sqrt G/10⌋₊
  let K := ⌊Real.sqrt G/10⌋₊
  have row (p : ℕ) :
      (localFixedPairs n D (p-a)).card = (localFixedPairs n H (p-a)).card +
        ((localFixedPairs n D (p-a)).filter (fun z => K<z.2)).card := by
    have h := (localFixedPairs n D (p-a)).card_filter_add_card_filter_not (fun z => z.2≤K)
    simpa only [not_le,localFixedCut_pairs,H,K] using h.symm
  have small : 100*(H:ℝ)^2≤G := by
    have bound : (H:ℝ)≤K := by exact_mod_cast min_le_right D K
    have fl := Nat.floor_le (show 0≤Real.sqrt G/10 by positivity)
    have cut : 10*(H:ℝ)≤Real.sqrt G := by dsimp [K] at bound; linarith
    have sq := mul_self_le_mul_self (show 0≤10*(H:ℝ) by positivity) cut
    nlinarith only [sq,Real.sq_sqrt gp.le]
  simp_rw [row]
  rw [Finset.sum_add_distrib,Nat.cast_add]
  exact add_le_add (small_height_brun_corrected bt hn gp thin ap an qa small)
    (fixed_tail_page32 ap an qa q6 gp thin)

end Erdos402.SectionFive.Fixed

namespace Erdos402.SectionFive

open OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic


private theorem ceil_sub_width {n : ℕ} {G : ℝ} (gp : 0≤G) (le : G≤n) : ⌈(n:ℝ)-G⌉₊ = n-⌊G⌋₊ := by
  have fl := Nat.floor_le gp
  have lt := Nat.lt_floor_add_one G
  have kn : ⌊G⌋₊≤n := by exact_mod_cast fl.trans le
  apply Nat.le_antisymm
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_sub kn]
    linarith
  · by_contra! h
    have k : ⌈(n:ℝ)-G⌉₊+⌊G⌋₊+1≤n := by omega
    have kr : (⌈(n:ℝ)-G⌉₊:ℝ)+(⌊G⌋₊:ℝ)+1≤n := by exact_mod_cast k
    linarith [Nat.le_ceil ((n:ℝ)-G)]


private theorem mod_six_weights (a : ℕ) (w : ℕ → ℝ) : w (a.gcd 6) = w 6 + (if (2:ℕ).Coprime a then w 3-w 6 else 0)
  + (if (3:ℕ).Coprime a then w 2-w 6 else 0)
  + (if (6:ℕ).Coprime a then w 1-w 2-w 3+w 6 else 0) := by
  have red (q : ℕ) (d : q∣6) : q.Coprime a ↔ q.Coprime (a.gcd 6) := by
    change q.gcd a=1 ↔ q.gcd (a.gcd 6)=1
    rw [Nat.gcd_comm a 6,← Nat.gcd_assoc,Nat.gcd_eq_left d]
  simp only [red 2 (by decide),red 3 (by decide),red 6 (by decide)]
  have d := Nat.gcd_dvd_right a 6
  generalize a.gcd 6 = g at d ⊢
  have le := Nat.le_of_dvd (by decide : 0<6) d
  interval_cases g <;> norm_num [Nat.Coprime] at *
  ring


private theorem sum_weighted {s : Finset ℕ} (c : ℕ → ℕ) (w : ℕ → ℝ) : let k (q : ℕ) : ℝ := ∑ a ∈ s.filter q.Coprime, (c a:ℝ)
(∑ a ∈ s, (c a:ℝ)*w (a.gcd 6)) =
  k 1*w 6 + k 2*(w 3-w 6) + k 3*(w 2-w 6) + k 6*(w 1-w 2-w 3+w 6) := by
  dsimp only
  simp only [Finset.sum_filter, Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mod_six_weights i w]
  simp only [if_pos (Nat.coprime_one_left i)]
  split_ifs <;> ring

set_option maxHeartbeats 1500000 in
private theorem mix_le :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedPrimes (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localFixedEstimate (n D : ℕ) (w : ℕ → ℝ) : Prop :=
    ∀ a ∈ Finset.Icc ⌈(n:ℝ)-localWidth n⌉₊ n,
      ((∑ p ∈ localFixedWindow n a (localWidth n), (localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤ w (a.gcd 6)
  let localMixedBound (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
    let V := localWidth n^2/(n:ℝ)
    let L := Real.log (3*V/localLemma51Ratio n D)
    (1.01/4*V*L+4.01*V)*max (w 6) 0 +
    (1.01/32*V*L+1.3*V)*max (w 3-w 6) 0 +
    (2.02/27*V*L+4.5*V)*max (w 2-w 6) 0 +
    (1.01/108*V*L+0.51*V)*max (w 1-w 2-w 3+w 6) 0
  ∀ {n D : ℕ} (_hn : 2220000600000<n) (_large : (n:ℝ)<localWidth n*D)
      {w : ℕ → ℝ} (_hw : localFixedEstimate n D w),
    ((∑ p ∈ localFixedPrimes n (localWidth n), ∑ a ∈ Finset.Ioc (p/2) n,
        (localFixedPairs n D a).card*(localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤ localMixedBound n D w := by
  intro localWidth localLemma51Ratio localFixedPairs localFixedWindow localFixedPrimes localFixedEstimate localMixedBound n D hn large w hw
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localLemma51Linear (n D q : ℕ) (W : ℝ) : ℕ :=
    ∑ m ∈ (Finset.Icc (n-⌊W⌋₊) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card
  have localLemma51Four_at_width :
    ∀ {n D : ℕ} (hn : 2220000600000<n) (large : (n:ℝ)<localWidth n*D),
      let G := localWidth n
      let V := G^2/(n:ℝ)
      let logFactor := Real.log (3*V/localLemma51Ratio n D)
      (localLemma51Linear n D 1 G:ℝ) ≤ 1.01/4*V*logFactor + 4.01*V ∧
      (localLemma51Linear n D 2 G:ℝ) ≤ 1.01/32*V*logFactor + 1.3*V ∧
      (localLemma51Linear n D 3 G:ℝ) ≤ 2.02/27*V*logFactor + 4.5*V ∧
      (localLemma51Linear n D 6 G:ℝ) ≤ 1.01/108*V*logFactor + 0.51*V := @Erdos402.SectionFive.Lemma51.four_at_width
  have localFixedMixed_term_eq :
    ∀ {n D : ℕ} {G : ℝ} (hn : 2≤n),
      (∑ p ∈ localFixedPrimes n G, ∑ a ∈ Finset.Ioc (p/2) n,
        (localFixedPairs n D a).card*(localFixedPairs n D (p-a)).card) =
      ∑ a ∈ Finset.Icc ⌈(n:ℝ)-G⌉₊ n,
        (localFixedPairs n D a).card * ∑ p ∈ localFixedWindow n a G, (localFixedPairs n D (p-a)).card := @Erdos402.SectionFive.Fixed.mixed_term_eq
  have ⟨gp,thin,_⟩ := paperWidth_bounds (n:=n) (by omega)
  change 0<localWidth n at gp
  change 1000*localWidth n≤n at thin
  let J := Finset.Icc ⌈(n:ℝ)-localWidth n⌉₊ n
  let c (a : ℕ) := (localFixedPairs n D a).card
  rw [localFixedMixed_term_eq (by omega : 2≤n),Nat.cast_sum]
  calc
    _ ≤ ∑ a ∈ J, (c a:ℝ)*w (a.gcd 6) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hw a ha) (Nat.cast_nonneg _)
    _ = _ := sum_weighted c w
    _ ≤ localMixedBound n D w := by
      have e (q : ℕ) : (∑ a ∈ J.filter q.Coprime, (c a:ℝ)) = localLemma51Linear n D q (localWidth n) := by
        rw [← Nat.cast_sum]
        dsimp [J]
        rw [ceil_sub_width gp.le (by linarith)]
      simp only [e]
      obtain ⟨h1,h2,h3,h6⟩ := localLemma51Four_at_width hn large
      have pospart {k v h : ℝ} (kp : 0≤k) (est : k≤v) : k*h ≤ v*max h 0 :=
        (mul_le_mul_of_nonneg_left (le_max_left ..) kp).trans (mul_le_mul_of_nonneg_right est (le_max_right ..))
      exact add_le_add (add_le_add (add_le_add (pospart (Nat.cast_nonneg _) h1) (pospart (Nat.cast_nonneg _) h2))
        (pospart (Nat.cast_nonneg _) h3)) (pospart (Nat.cast_nonneg _) h6)

/-- After 5.1 all linear contributions are bounded with the published constant.
Only the fixed-alpha bound and its numerical comparison remain in this estimate. -/

theorem total_of_fixed :
  let localPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localSumK (n D : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
      let u := (localPairs n D a).card
      let v := (localPairs n D (p-a)).card
      u + v + u*v
  let localMass (n : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, (2*n-p)
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedEstimate (n D : ℕ) (w : ℕ → ℝ) : Prop :=
    ∀ a ∈ Finset.Icc ⌈(n:ℝ)-localWidth n⌉₊ n,
      ((∑ p ∈ localFixedWindow n a (localWidth n), (localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤ w (a.gcd 6)
  let localMixedBound (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
    let V := localWidth n^2/(n:ℝ)
    let L := Real.log (3*V/localLemma51Ratio n D)
    (1.01/4*V*L+4.01*V)*max (w 6) 0 +
    (1.01/32*V*L+1.3*V)*max (w 3-w 6) 0 +
    (2.02/27*V*L+4.5*V)*max (w 2-w 6) 0 +
    (1.01/108*V*L+0.51*V)*max (w 1-w 2-w 3+w 6) 0
  ∀ {n D : ℕ} (_hn : 2220000600000<n) (_large : (n:ℝ)<localWidth n*D)
      {w : ℕ → ℝ} (_hw : localFixedEstimate n D w),
    (localSumK n D (localWidth n):ℝ) ≤
      (localMass n (localWidth n):ℝ) * (localWidth n/(2*n) *
        Real.log (40*(localWidth n^2/(n:ℝ))/localLemma51Ratio n D)) + localMixedBound n D w := by
  intro localPairs localWindow localWidth localSumK localMass localLemma51Ratio localFixedPairs localFixedWindow localFixedEstimate localMixedBound n D hn large w hw
  let localGeometryDivisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localLemma51Linear (n D q : ℕ) (W : ℝ) : ℕ :=
    ∑ m ∈ (Finset.Icc (n-⌊W⌋₊) n).filter q.Coprime, (localGeometryDivisorPairs n D m).card
  let localFixedPrimes (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  have localLemma51Unweighted_prime_window :
    ∀ {n D W : ℕ} (hn : 2220000600000<n)
        (large : (n:ℝ)<localWidth n*D) (low : localWidth n≤W) (high : (W:ℝ)≤2*localWidth n),
      (localLemma51Linear n D 1 W:ℝ) ≤ (W:ℝ)*localWidth n/(2*n) *
        Real.log (40*(localWidth n^2/(n:ℝ))/localLemma51Ratio n D) := @Erdos402.SectionFive.Lemma51.unweighted_prime_window
  let G := localWidth n
  let P := localFixedPrimes n G
  let k (a : ℕ) := (localFixedPairs n D a).card
  have pos (p : ℕ) (hp : p∈P) :
      n<p ∧ p≤2*n ∧ p.Prime ∧ G≤(2*n-p:ℕ) ∧ ((2*n-p:ℕ):ℝ)≤2*G := by
    obtain ⟨box,pr,low,high⟩ := Finset.mem_filter.mp hp
    obtain ⟨np,pn⟩ := Finset.mem_Ioc.mp box
    have sub : ((2*n-p:ℕ):ℝ) = 2*(n:ℝ)-p := by rw [Nat.cast_sub pn]; push_cast; ring
    exact ⟨np,pn,pr,by rw [sub]; linarith,by rw [sub]; linarith⟩
  have lin : (∑ p ∈ P, ((∑ a ∈ Finset.Ioc (p/2) n, (k a+k (p-a)) : ℕ):ℝ)) ≤
      (localMass n G:ℝ)*(G/(2*n)*Real.log (40*(G^2/(n:ℝ))/localLemma51Ratio n D)) := by
    calc
      _ ≤ ∑ p ∈ P, ((2*n-p:ℕ):ℝ)*(G/(2*n)*Real.log (40*(G^2/(n:ℝ))/localLemma51Ratio n D)) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨np,pn,pr,low,high⟩ := pos p hp
        rw [sum_both_sides (by omega : 10≤n) np pn pr]
        have e := localLemma51Unweighted_prime_window hn large low high
        unfold localLemma51Linear at e
        rw [Nat.floor_natCast,Finset.filter_eq_self.mpr (fun a _ => Nat.coprime_one_left a)] at e
        rw [show n-(2*n-p)=p-n by omega] at e
        change _ ≤ ((2*n-p:ℕ):ℝ)*(localWidth n/(2*n)*_)
        exact e.trans_eq (by ring)
      _ = _ := by rw [← Finset.sum_mul]; unfold localMass; rw [Nat.cast_sum]
  change ((∑ p ∈ P, ∑ a ∈ Finset.Ioc (p/2) n, (k a+k (p-a)+k a*k (p-a)) : ℕ):ℝ) ≤ _
  simp only [Finset.sum_add_distrib,Nat.cast_add,Nat.cast_sum] at lin ⊢
  have mix := mix_le hn large hw
  simp only [Nat.cast_sum] at mix
  exact add_le_add lin mix

/-- Discharge the original H3 from the remaining fixed-coordinate and numerical estimates. -/

theorem H3_of_fixed_estimates :
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localCoefficient (n : ℕ) : ℝ :=
    if Real.log n < 50 then (3.6/10)/(Real.log n)^2
    else if Real.log n < 2000 then (3.72/60)/Real.log n else (20*2.9)/(Real.log n)^2
  let localMass (n : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, (2*n-p)
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  let localFixedPrimes (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localFixedEstimate (n D : ℕ) (w : ℕ → ℝ) : Prop :=
    ∀ a ∈ Finset.Icc ⌈(n:ℝ)-localWidth n⌉₊ n,
      ((∑ p ∈ localFixedWindow n a (localWidth n), (localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤ w (a.gcd 6)
  let localMixedBound (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
    let V := localWidth n^2/(n:ℝ)
    let L := Real.log (3*V/localLemma51Ratio n D)
    (1.01/4*V*L+4.01*V)*max (w 6) 0 +
    (1.01/32*V*L+1.3*V)*max (w 3-w 6) 0 +
    (2.02/27*V*L+4.5*V)*max (w 2-w 6) 0 +
    (1.01/108*V*L+0.51*V)*max (w 1-w 2-w 3+w 6) 0
  let localLargeFixedInputs : Prop :=
    ∀ (n : ℕ) (A : Finset ℕ), 2220000600000 < n →
      A.card = n → 0 ∉ A → A.gcd id = 1 →
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n) →
      let G := localWidth n
      let P := localFixedPrimes n G
      let occurs (D : ℕ) := ∃ p ∈ P, ∃ a ∈ Finset.Ioc (p/2) n, ∃ d e : ℕ,
        d < e ∧ a*d ∈ A ∧ (p-a)*d ∈ A ∧ a*e ∈ A ∧ (p-a)*e ∈ A ∧ e/d.gcd e = D
      ∀ D : ℕ, occurs D → (∀ E : ℕ, occurs E → E ≤ D) → (n:ℝ) < G*D →
        ∃ w : ℕ → ℝ, localFixedEstimate n D w ∧
          (localMass n G:ℝ)*(G/(2*n)*Real.log (40*(G^2/(n:ℝ))/localLemma51Ratio n D)) +
            localMixedBound n D w ≤ localCoefficient n*((localMass n G:ℝ)*Real.log D)
  ∀ (_inputs : localLargeFixedInputs),
    OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.H3 := by
  intro localWindow localWidth localCoefficient localMass localLemma51Ratio localFixedPairs localFixedWindow localFixedPrimes localFixedEstimate localMixedBound localLargeFixedInputs inputs
  apply H3_of_large_height
  intro n A hn size zero primitive smooth compatible G P occurs D witness maximal large
  obtain ⟨w,hw,compare⟩ := inputs n A hn size zero primitive smooth compatible D witness maximal large
  exact (total_of_fixed hn large hw).trans compare

/-- Reassemble the two parts of 5.2 and all four bounds in 5.1 into the exact H3. -/

theorem H3_of_corrected_sieve :
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localCoefficient (n : ℕ) : ℝ :=
    if Real.log n < 50 then (3.6/10)/(Real.log n)^2
    else if Real.log n < 2000 then (3.72/60)/Real.log n else (20*2.9)/(Real.log n)^2
  let localMass (n : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, (2*n-p)
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedBrunTitchmarshAP : Prop :=
    ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
      (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
        2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
  let localFixedPrimes (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedTailBound (n : ℕ) (q : ℕ) (G : ℝ) : ℝ :=
    2*(localFixedMeanCoefficient q)^2*((3/10)*(G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
      13*q*Real.sqrt G + 23*(q:ℝ)^2*(n/G))
  let localFixedSmallRows (n D a q : ℕ) (G : ℝ) : ℝ :=
    let H := min D ⌊Real.sqrt G/10⌋₊
    let L := localFixedLower n a G
    (∑ x ∈ localFixedFirst n H L q,
      let U := min H (n*x/L)
      (2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) *
        (localFixedMeanCoefficient q*((U:ℝ)-x+q.totient*((q:ℝ)+1+Real.log (U/q : ℕ)))/x))
  let localFixedRowCost (n D a q : ℕ) (G : ℝ) : ℝ :=
    localFixedSmallRows n D a q G + localFixedTailBound n q G
  let localMixedBound (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
    let V := localWidth n^2/(n:ℝ)
    let L := Real.log (3*V/localLemma51Ratio n D)
    (1.01/4*V*L+4.01*V)*max (w 6) 0 +
    (1.01/32*V*L+1.3*V)*max (w 3-w 6) 0 +
    (2.02/27*V*L+4.5*V)*max (w 2-w 6) 0 +
    (1.01/108*V*L+0.51*V)*max (w 1-w 2-w 3+w 6) 0
  let localLargeSieveNumerics : Prop :=
    ∀ (n : ℕ) (A : Finset ℕ), 2220000600000 < n →
      A.card = n → 0 ∉ A → A.gcd id = 1 →
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n) →
      let G := localWidth n
      let P := localFixedPrimes n G
      let occurs (D : ℕ) := ∃ p ∈ P, ∃ a ∈ Finset.Ioc (p/2) n, ∃ d e : ℕ,
        d < e ∧ a*d ∈ A ∧ (p-a)*d ∈ A ∧ a*e ∈ A ∧ (p-a)*e ∈ A ∧ e/d.gcd e = D
      ∀ D : ℕ, occurs D → (∀ E : ℕ, occurs E → E ≤ D) → (n:ℝ) < G*D →
        ∃ w : ℕ → ℝ, (∀ a ∈ Finset.Icc ⌈(n:ℝ)-G⌉₊ n, localFixedRowCost n D a (a.gcd 6) G ≤ w (a.gcd 6)) ∧
          (localMass n G:ℝ)*(G/(2*n)*Real.log (40*(G^2/(n:ℝ))/localLemma51Ratio n D)) +
            localMixedBound n D w ≤ localCoefficient n*((localMass n G:ℝ)*Real.log D)
  ∀ (_bt : localFixedBrunTitchmarshAP) (_numerics : localLargeSieveNumerics),
    OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.H3 := by
  intro localWindow localWidth localCoefficient localMass localLemma51Ratio localFixedLower localFixedFirst localFixedBrunTitchmarshAP localFixedPrimes localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedTailBound localFixedSmallRows localFixedRowCost localMixedBound localLargeSieveNumerics bt numerics
  let localFixedPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let localFixedWindow (n a : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter fun p =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G ∧ p ≤ 2*a
  have localFixedFixed_all_heights :
    ∀ {n D a q : ℕ} {G : ℝ} (bt : localFixedBrunTitchmarshAP)
        (hn : 2≤n) (gp : 0<G) (thin : 1000*G≤n) (ap : 0<a) (an : a≤n)
        (qa : q∣a) (q6 : q∣6),
      (↑(∑ p ∈ localFixedWindow n a G, (localFixedPairs n D (p-a)).card : ℕ):ℝ) ≤ localFixedRowCost n D a q G := @Erdos402.SectionFive.Fixed.fixed_all_heights
  apply H3_of_fixed_estimates
  intro n A hn size zero primitive smooth compatible G P occurs D witness maximal large
  obtain ⟨w,rows,compare⟩ := numerics n A hn size zero primitive smooth compatible D witness maximal large
  refine ⟨w,?_,compare⟩
  intro a ha
  change a ∈ Finset.Icc ⌈(n:ℝ)-G⌉₊ n at ha
  obtain ⟨low,an⟩ := Finset.mem_Icc.mp ha
  obtain ⟨gp,thin,_⟩ := paperWidth_bounds (n:=n) (by omega)
  change 0<G at gp
  change 1000*G≤n at thin
  have ar : (n:ℝ)-G≤a := (Nat.le_ceil _).trans (by exact_mod_cast low)
  have ap : 0<a := by exact_mod_cast (show (0:ℝ)<a by linarith)
  exact (localFixedFixed_all_heights bt (by omega) gp thin ap an (Nat.gcd_dvd_left a 6)
    (Nat.gcd_dvd_right a 6)).trans (rows a ha)

end Erdos402.SectionFive

namespace Erdos402.SectionFive.Fixed

open OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic


theorem small_width_geometry :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  ∀ {n : ℕ} (_hn : 2220000600000<n),
    let G := localWidth n
    let R := (n:ℝ)/G
    10000≤G ∧ 1000≤R ∧ 30*Real.log n≤R ∧
    (↑⌈G⌉₊:ℝ)≤1.0001*G ∧ 25*(n:ℝ)^2≤G^3 := by
  intro localWidth n hn G R
  have hp : 2220000000000<n := by omega
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨gp,thin,_⟩ := paperWidth_bounds hp
  change 0<G at gp
  change 1000*G≤n at thin
  have five := paperWidth_five_sqrt hp
  change 5*(n:ℝ)≤G*Real.sqrt G at five
  have sq := mul_self_le_mul_self (by positivity : 0≤5*(n:ℝ)) five
  have geom : 25*(n:ℝ)^2≤G^3 := by
    nlinarith only [sq,mul_le_mul_of_nonneg_left (Real.sq_sqrt gp.le).le (sq_nonneg G)]
  have large : 10000≤G := by
    by_contra! less
    have lo := pow_le_pow_left₀ gp.le less.le 3
    have num : (2220000600000:ℝ)<n := by exact_mod_cast hn
    nlinarith only [geom,lo,num,sq_nonneg ((n:ℝ)-1)]
  have lp := log_gt_28_of_large hp
  have scale : 30*Real.log n≤R := by
    dsimp [R,G,localWidth]
    split_ifs with sm md
    · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ nr.ne']
      nlinarith [sq_nonneg (Real.log n-15)]
    · rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ nr.ne']
    · rw [div_div_eq_mul_div]
      apply (le_div_iff₀ (by positivity)).mpr
      have sq := mul_nonneg (show 0≤Real.log n by linarith) (show 0≤Real.log n-1200 by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left sq nr.le]
  exact ⟨large,(le_div_iff₀ gp).mpr thin,scale,by linarith [Nat.ceil_lt_add_one gp.le],geom⟩

/-- Keep both integer endpoints. L is the lower endpoint of p-a and U is the
upper endpoint of the y-row for x. -/

theorem small_row_geometry :
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  ∀ {n H a q x : ℕ} {G : ℝ} (_an : a≤n) (_gp : 0<G)
      (_thin : 1000*G≤n) (_hx : x∈localFixedFirst n H (localFixedLower n a G) q),
    let R := (n:ℝ)/G
    let L := localFixedLower n a G
    let U := min H (n*x/L)
    0<x ∧ x≤U ∧ q.Coprime x ∧ (0.499:ℝ)*R≤x ∧
      (U:ℝ)≤1.01*x ∧ ((U:ℝ)-x)/(x:ℝ)≤2.005*G/n := by
  intro localFixedLower localFixedFirst n H a q x G an gp thin hx R L U
  obtain ⟨iw,hcut,cp⟩ := Finset.mem_filter.mp hx
  obtain ⟨xmin,xd⟩ := Finset.mem_Icc.mp iw
  have xp : 0<x := by omega
  have xr : 0<(x:ℝ) := by exact_mod_cast xp
  have nr : 0<(n:ℝ) := by linarith
  have ar : (a:ℝ)≤n := by exact_mod_cast an
  have raw := Nat.le_ceil (2*(n:ℝ)-2*G)
  have le : a ≤ ⌈2*(n:ℝ)-2*G⌉₊ := by exact_mod_cast (show (a:ℝ)≤⌈2*(n:ℝ)-2*G⌉₊ by linarith)
  have lowerR : (n:ℝ)-2*G ≤ L := by dsimp [L,localFixedLower]; rw [Nat.cast_sub le]; linarith
  have lp : 0<L := by exact_mod_cast (show (0:ℝ)<L by linarith)
  have hln : L≤n := by
    by_contra! gt
    change L≤(n-L)*x at hcut
    rw [Nat.sub_eq_zero_of_le gt.le,zero_mul] at hcut
    omega
  have cut : (L:ℝ)≤((n:ℝ)-L)*x := by
    have h : (L:ℝ)≤((n-L:ℕ):ℝ)*x := by exact_mod_cast hcut
    rwa [Nat.cast_sub hln] at h
  have Rlo : 0.499*R≤x := by
    dsimp [R]
    rw [← mul_div_assoc, div_le_iff₀ gp]
    nlinarith only [cut,lowerR,mul_le_mul_of_nonneg_right lowerR xr.le,thin]
  have xu : x≤U := le_min xd ((Nat.le_div_iff_mul_le lp).mpr (by
    simpa only [Nat.mul_comm x] using Nat.mul_le_mul_left x hln))
  have ur : (U:ℝ)*L≤(n:ℝ)*x := by
    exact_mod_cast (Nat.le_div_iff_mul_le lp).mp (min_le_right H (n*x/L))
  have un : 0≤(U:ℝ) := by positivity
  have m : (U:ℝ)≤1.01*x := by
    apply le_of_mul_le_mul_right (a:=(n:ℝ)) _ nr
    nlinarith only [ur,mul_le_mul_of_nonneg_right lowerR un,mul_le_mul_of_nonneg_right thin un]
  have strong : (U:ℝ)≤(1000/998:ℝ)*x := by
    apply le_of_mul_le_mul_right (a:=(n:ℝ)) _ nr
    nlinarith only [ur,mul_le_mul_of_nonneg_right lowerR un,mul_le_mul_of_nonneg_right thin un]
  refine ⟨xp,xu,cp,Rlo,m,?_⟩
  apply (div_le_div_iff₀ xr nr).mpr
  nlinarith only [ur,mul_le_mul_of_nonneg_right lowerR un,mul_le_mul_of_nonneg_left strong gp.le,mul_nonneg gp.le xr.le]

/-- Reduce the two row weights to a principal sum and an endpoint sum.
The factor ceil(G) is still exact here. -/

theorem small_rows_split :
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedSmallRows (n D a q : ℕ) (G : ℝ) : ℝ :=
    let H := min D ⌊Real.sqrt G/10⌋₊
    let L := localFixedLower n a G
    (∑ x ∈ localFixedFirst n H L q,
      let U := min H (n*x/L)
      (2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) *
        (localFixedMeanCoefficient q*((U:ℝ)-x+q.totient*((q:ℝ)+1+Real.log (U/q : ℕ)))/x))
  ∀ {n D a q : ℕ} {G : ℝ} (_an : a≤n) (_gp : 0<G)
      (_thin : 1000*G≤n) (_qp : 0<q),
    let H := min D ⌊Real.sqrt G/10⌋₊
    let L := localFixedLower n a G
    let S := localFixedFirst n H L q
    let U (x : ℕ) := min H (n*x/L)
    let principal := ∑ x ∈ S, 1/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))
    let boundary := ∑ x ∈ S, ((q:ℝ)+1+Real.log (U x/q:ℕ))/
      ((x:ℝ)*x.totient*Real.log (0.99*G/(x:ℝ)^2))
    localFixedSmallRows n D a q G ≤ 2*(⌈G⌉₊:ℝ)*localFixedMeanCoefficient q*
      ((2.005*G/n)*principal+q.totient*boundary) := by
  intro localFixedLower localFixedFirst localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedSmallRows n D a q G an gp thin qp H L S U mainWeight edgeWeight
  have cap : 100*(H:ℝ)^2≤G := by
    have m : (H:ℝ)≤⌊Real.sqrt G/10⌋₊ := by exact_mod_cast min_le_right D _
    have f := Nat.floor_le (show 0≤Real.sqrt G/10 by positivity)
    have sq := mul_self_le_mul_self (show 0≤10*(H:ℝ) by positivity)
      (show 10*(H:ℝ)≤Real.sqrt G by linarith)
    nlinarith only [sq,Real.sq_sqrt gp.le]
  have M0 : 0 ≤ localFixedMeanCoefficient q := by
    have ec := eulerC_lower
    have ep := localEuler_pos qp
    unfold localFixedMeanCoefficient
    positivity
  unfold localFixedSmallRows
  change (∑ x ∈ S, _) ≤ _
  dsimp only [mainWeight,edgeWeight]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨xp,_,_,_,_,eff⟩ := small_row_geometry an gp thin hx
  have xr : 0<(x:ℝ) := by exact_mod_cast xp
  have ph : 0<(x.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr xp
  have xd := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have xcap := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xr.le (by exact_mod_cast xd : (x:ℝ)≤H) 2)
    (by norm_num : (0:ℝ)≤100)).trans cap
  have lg : 0<Real.log (0.99*G/(x:ℝ)^2) := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  let k := 2*(⌈G⌉₊:ℝ)*localFixedMeanCoefficient q/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))
  have pos : 0≤k := by dsimp [k]; positivity
  have bound := mul_le_mul_of_nonneg_left eff pos
  change _ ≤ 2*(⌈G⌉₊:ℝ)*localFixedMeanCoefficient q*(_+_)
  let rowError := (q.totient:ℝ)*((q:ℝ)+1+Real.log (U x/q : ℕ))/(x:ℝ)
  calc
    _ = k*(((U x:ℝ)-x)/x) + k*rowError := by
      dsimp only [k,rowError,U,H,L]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ k*(2.005*G/n) + k*rowError := add_le_add_left bound _
    _ = _ := by
      dsimp only [k,rowError,U,H,L]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

end Erdos402.SectionFive.Fixed

namespace Erdos402.SectionFive.Fixed


private lemma weight_log99 : (35/8:ℝ) ≤ Real.log 99 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^4*5) (by norm_num : (2:ℝ)^4*5≤99)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Real.log_two_gt_d9,Real.log_five_gt_d9]

/-- A decreasing integrand bounds its endpoint by its logarithmic primitive. -/

private lemma log_weight_step {b x y : ℝ} (xp : 0<x) (xy : x<y)
    (hy : 2 ≤ b-2*Real.log y) : (y-x) / (y*(b-2*Real.log y)) ≤
  (Real.log (b-2*Real.log x)-Real.log (b-2*Real.log y))/2 := by
  let F (t : ℝ) := -Real.log (b-2*Real.log t)/2
  let f (t : ℝ) := 1/(t*(b-2*Real.log t))
  have data (t : ℝ) (ht : t ∈ Set.Icc x y) : 0<t ∧ 0<b-2*Real.log t := by
    have tp := xp.trans_le ht.1
    have lt := Real.log_le_log tp ht.2
    exact ⟨tp,by linarith⟩
  have der (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt F (f t) t := by
    obtain ⟨tp,lp⟩ := data t ht
    have d₁ := (hasDerivAt_const t b).sub ((Real.hasDerivAt_log tp.ne').const_mul 2)
    have d₂ := d₁.log lp.ne'
    have d := d₂.neg.div_const 2
    change HasDerivAt F (-((0-2*t⁻¹)/(b-2*Real.log t))/2) t at d
    convert! d using 1
    dsimp only [f]
    field_simp
    ring
  obtain ⟨t,ht,slope⟩ := exists_hasDerivAt_eq_slope F f xy
    (fun z hz => (der z hz).continuousAt.continuousWithinAt)
    (fun z hz => der z ⟨hz.1.le,hz.2.le⟩)
  obtain ⟨tp,lp⟩ := data t ⟨ht.1.le,ht.2.le⟩
  have yp := xp.trans xy
  have sublog := Real.log_le_sub_one_of_pos (div_pos yp tp)
  rw [Real.log_div yp.ne' tp.ne'] at sublog
  have sublog' : (Real.log y-Real.log t)*t ≤ y-t := by
    have h := (le_div_iff₀ tp).mp (show Real.log y-Real.log t+1 ≤ y/t by linarith)
    linarith
  have mono : t*(b-2*Real.log t) ≤ y*(b-2*Real.log y) := by
    nlinarith only [sublog',mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hy)]
  have h := one_div_le_one_div_of_le (mul_pos tp lp) mono
  have hs := (eq_div_iff (sub_pos.mpr xy).ne').mp slope
  dsimp [f,F] at hs
  have h' := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr xy.le)
  simp only [div_eq_mul_inv] at h' hs ⊢
  linarith only [h',hs]

/-- Sum the logarithmic kernel over any set of allowed coprime cofactors. -/

private lemma log_weight_progressions {b G : ℝ} {q : ℕ} (qp : 0<q)
    (hG : 99≤G) (s : Finset ℕ)
    (data : ∀ k ∈ s, 0<k ∧ k.Coprime q ∧
      Real.log 99 ≤ b-2*Real.log k ∧ b-2*Real.log k ≤ Real.log G) : (∑ k ∈ s, 1/((k:ℝ)*(b-2*Real.log k))) ≤
  q.totient*(1/Real.log 99 + (Real.log (Real.log G)-Real.log (Real.log 99))/(2*q)) := by
  let w (k : ℕ) := 1/((k:ℝ)*(b-2*Real.log k))
  let v (k : ℕ) := 1/Real.log 99+(Real.log (Real.log G)-Real.log (b-2*Real.log k))/(2*q)
  have lp : 0<Real.log 99 := Real.log_pos (by norm_num)
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have gl : Real.log 99≤Real.log G := Real.log_le_log (by norm_num) (by linarith)
  have gl' := Real.log_le_log lp gl
  apply Weights.by_residue qp s w v _ (fun k hk => (data k hk).2.1)
    (add_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr gl') (by positivity)))
  · intro k hk
    obtain ⟨kp,_,lo,hi⟩ := data k hk
    have one : (1:ℝ)≤k := by exact_mod_cast kp
    have den : Real.log 99 ≤ (k:ℝ)*(b-2*Real.log k) :=
      lo.trans (le_mul_of_one_le_left (lp.le.trans lo) one)
    have h := one_div_le_one_div_of_le lp den
    exact h.trans (le_add_of_nonneg_right (div_nonneg
      (sub_nonneg.mpr (Real.log_le_log (lp.trans_le lo) hi)) (by positivity)))
  · intro k hk
    have h := Real.log_le_log lp (data k hk).2.2.1
    dsimp [v]
    gcongr
  · intro i hi j hj sep
    have ir : (0:ℝ)< i := by exact_mod_cast (data i hi).1
    have jr : (0:ℝ)< j := by exact_mod_cast (data j hj).1
    have sep' : (i:ℝ)+q≤j := by exact_mod_cast sep
    have lj := (data j hj).2.2.1
    have a := log_weight_step (b:=b) ir (show (i:ℝ)< j by linarith) (by linarith [weight_log99])
    have den : 0<(j:ℝ)*(b-2*Real.log j) := mul_pos jr (lp.trans_le lj)
    have qa : (q:ℝ)/((j:ℝ)*(b-2*Real.log j)) ≤ _ := (div_le_div_of_nonneg_right
      (show (q:ℝ)≤j-i by linarith) den.le).trans a
    have term : 1/((j:ℝ)*(b-2*Real.log j)) ≤
        (Real.log (b-2*Real.log i)-Real.log (b-2*Real.log j))/(2*q) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2*q)).mpr
      simp only [div_eq_mul_inv] at qa ⊢
      linarith only [qa]
    dsimp [v,w]
    simp only [div_eq_mul_inv] at term ⊢
    linarith only [term]

/-- The convolution for a logarithmic first-coordinate weight. -/

private lemma weighted_divisor_convolution (s : Finset ℕ) {H q : ℕ} (w : ℕ → ℝ)
    (sub : s ⊆ (Finset.Icc 1 H).filter q.Coprime) : (∑ x ∈ s, w x/(x.totient:ℝ)) =
  ∑ d ∈ ((Finset.Icc 1 H).filter Squarefree).filter q.Coprime, (d.totient:ℝ)⁻¹ *
    ∑ x ∈ s.filter (d∣·), w x/x := by
  classical
  let T := ((Finset.Icc 1 H).filter Squarefree).filter q.Coprime
  have row (x : ℕ) (hx : x∈s) :
      w x/(x.totient:ℝ) = ∑ d ∈ T, if d∣x then (d.totient:ℝ)⁻¹*(w x/x) else 0 := by
    obtain ⟨hx',cp⟩ := Finset.mem_filter.mp (sub hx)
    obtain ⟨xp,xu⟩ := Finset.mem_Icc.mp hx'
    have eq : T.filter (·∣x) = x.divisors.filter Squarefree := by
      ext d
      simp only [T,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨_,sd⟩,_⟩,dx⟩
        exact ⟨⟨dx,by omega⟩,sd⟩
      · rintro ⟨⟨dx,_⟩,sd⟩
        exact ⟨⟨⟨⟨Nat.pos_of_dvd_of_pos dx xp,(Nat.le_of_dvd xp dx).trans xu⟩,sd⟩,
          cp.of_dvd_right dx⟩,dx⟩
    have xr : (x:ℝ) ≠ 0 := by exact_mod_cast (show x≠0 by omega)
    rw [← Finset.sum_filter,eq,← Finset.sum_mul,← totient_divisor_expansion xp]
    field_simp
  rw [Finset.sum_congr rfl row,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum,Finset.sum_filter]

/-- The first term in each residue costs `q/log 99` after averaging over
squarefree divisors. The other terms give the logarithmic integral. -/

theorem main_weight_with_cap :
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {n H L q : ℕ} {G B : ℝ} (_qp : 0<q) (_hB : 99≤B)
      (_cut : 100*(H:ℝ)^2≤G) (_cap : ∀ x ∈ localFixedFirst n H L q, 0.99*G/(x:ℝ)^2≤B),
    (∑ x ∈ localFixedFirst n H L q, 1/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) ≤
      localFixedMeanCoefficient q * ((q:ℝ)/Real.log 99 +
        (Real.log (Real.log B)-Real.log (Real.log 99))/2) := by
  intro localFixedFirst localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient n H L q G B qp hB cut cap
  classical
  let s := localFixedFirst n H L q
  let T := ((Finset.Icc 1 H).filter Squarefree).filter q.Coprime
  let w (x : ℕ) := 1/Real.log (0.99*G/(x:ℝ)^2)
  let R := 1/Real.log 99 + (Real.log (Real.log B)-Real.log (Real.log 99))/(2*q)
  have gp : 0≤G := (mul_nonneg (by norm_num) (sq_nonneg (H:ℝ))).trans cut
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have mem {x : ℕ} (hx : x∈s) : 0<x ∧ x≤H ∧ q.Coprime x := by
    obtain ⟨box,_,cp⟩ := Finset.mem_filter.mp hx
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp box
    exact ⟨by omega,hi,cp⟩
  have sub : s ⊆ (Finset.Icc 1 H).filter q.Coprime := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(mem hx).1,(mem hx).2.1⟩,(mem hx).2.2⟩
  have row (d : ℕ) (hd : d∈T) :
      (∑ x ∈ s.filter (d∣·), w x/x) ≤ (d:ℝ)⁻¹*(q.totient*R) := by
    let I := s.filter (d∣·)
    let J := I.image (·/d)
    let b := Real.log (0.99*G)-2*Real.log d
    have dp := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    have dr : (0:ℝ)<d := by exact_mod_cast dp
    have rep {x : ℕ} (hx : x∈I) : x/d*d=x := Nat.div_mul_cancel (Finset.mem_filter.mp hx).2
    have inj : (I : Set ℕ).InjOn (·/d) := fun x hx y hy h =>
      (rep hx).symm.trans ((congrArg (·*d) h).trans (rep hy))
    have kp {x : ℕ} (hx : x∈I) : 0<x/d := Nat.div_pos
      (Nat.le_of_dvd (mem (Finset.mem_filter.mp hx).1).1 (Finset.mem_filter.mp hx).2) dp
    have ident {x : ℕ} (hx : x∈I) :
        b-2*Real.log (x/d:ℕ) = Real.log (0.99*G/(x:ℝ)^2) := by
      have kn : (0:ℝ)<(x/d:ℕ) := by exact_mod_cast kp hx
      have xr : (0:ℝ)<x := by exact_mod_cast (mem (Finset.mem_filter.mp hx).1).1
      have h : ((x/d:ℕ):ℝ)*d=x := by exact_mod_cast rep hx
      have hxp := (mem (Finset.mem_filter.mp hx).1).2.1
      have hp : (0:ℝ)<H := xr.trans_le (by exact_mod_cast hxp)
      have Gpos : 0<G := (mul_pos (by norm_num) (sq_pos_of_pos hp)).trans_le cut
      rw [Real.log_div (by positivity) (by positivity),Real.log_pow,← h,
        Real.log_mul kn.ne' dr.ne']
      dsimp [b]
      ring
    have bounds (k : ℕ) (hk : k∈J) : 0<k ∧ k.Coprime q ∧
        Real.log 99≤b-2*Real.log k ∧ b-2*Real.log k≤Real.log B := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨xp,xh,cp⟩ := mem (Finset.mem_filter.mp hx).1
      have xr : (1:ℝ)≤x := by exact_mod_cast xp
      have hh : (x:ℝ)^2≤(H:ℝ)^2 := by gcongr
      have xx : 0<(x:ℝ)^2 := by positivity
      rw [ident hx]
      refine ⟨kp hx,(cp.of_dvd_right ⟨d,(rep hx).symm⟩).symm,?_,?_⟩
      · apply Real.log_le_log (by norm_num) ((le_div_iff₀ xx).mpr ?_)
        linarith only [hh,cut]
      · have xpos : 0<G := by nlinarith only [hh,cut,xr,sq_nonneg ((x:ℝ)-1)]
        exact Real.log_le_log (by positivity) (cap x (Finset.mem_filter.mp hx).1)
    calc
      _ = (d:ℝ)⁻¹* ∑ k ∈ J, 1/((k:ℝ)*(b-2*Real.log k)) := by
        rw [Finset.mul_sum,Finset.sum_image inj]
        apply Finset.sum_congr rfl
        intro x hx
        have r : ((x/d:ℕ):ℝ)*d=x := by exact_mod_cast rep hx
        rw [ident hx]
        dsimp [w]
        have ri := congrArg (fun z : ℝ => z⁻¹) r
        simp only [mul_inv_rev] at ri
        simp only [div_eq_mul_inv,one_mul,mul_inv_rev]
        rw [← ri]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_weight_progressions qp hB J bounds) (by positivity)
  have rnon : 0≤R := by
    have h := Real.log_le_log (Real.log_pos (by norm_num : (1:ℝ)<99))
      (Real.log_le_log (by norm_num : (0:ℝ)<99) hB)
    exact add_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr h) (by positivity))
  calc
    _ = ∑ x ∈ s, w x/(x.totient:ℝ) := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp [w]
      ring
    _ = _ := weighted_divisor_convolution s w sub
    _ ≤ ∑ d ∈ T, ((d:ℝ)*d.totient)⁻¹*(q.totient*R) := by
      apply Finset.sum_le_sum
      intro d hd
      exact (mul_le_mul_of_nonneg_left (row d hd) (by positivity : 0≤(d.totient:ℝ)⁻¹)).trans_eq
        (by ring)
    _ ≤ (localFixedEulerC/localFixedLocalEuler q)*(q.totient*R) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (coprime_euler_bound (Finset.Icc 1 H) qp) (by positivity)
    _ = _ := by
      unfold R localFixedMeanCoefficient
      field_simp

/-- Taking the upper endpoint `B = G` gives the unrestricted logarithmic cost. -/

theorem main_weight_with_error :
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {n H L q : ℕ} {G : ℝ} (_qp : 0<q) (_hG : 100≤G)
      (_cut : 100*(H:ℝ)^2≤G),
    (∑ x ∈ localFixedFirst n H L q, 1/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) ≤
      localFixedMeanCoefficient q * ((q:ℝ)/Real.log 99 +
        (Real.log (Real.log G)-Real.log (Real.log 99))/2) := by
  intro localFixedFirst localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient n H L q G qp hG cut
  apply main_weight_with_cap qp (by linarith) cut
  intro x hx
  have ht := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have xr : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
  have pos : 0<(x:ℝ)^2 := by positivity
  apply (div_le_iff₀ pos).mpr
  have h := le_mul_of_one_le_right (by linarith : 0≤G) ((one_le_sq_iff₀ (by positivity)).mpr xr)
  linarith

/-- The logarithmic weight from pp. 26–27 with the exact coprime Euler factor. -/

theorem main_weight_bound :
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {n H L q : ℕ} {G : ℝ} (_q6 : q∣6) (_hG : 100≤G)
      (_cut : 100*(H:ℝ)^2≤G),
    (∑ x ∈ localFixedFirst n H L q, 1/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) ≤
      localFixedMeanCoefficient q / 2 * Real.log (4*Real.log G) := by
  intro localFixedFirst localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient n H L q G q6 hG cut
  have qp := Nat.pos_of_dvd_of_pos q6 (by decide)
  have qr : (q:ℝ)≤6 := by exact_mod_cast Nat.le_of_dvd (by decide : 0<6) q6
  have gp : 0<Real.log G := Real.log_pos (by linarith)
  have lp : 0<Real.log 99 := Real.log_pos (by norm_num)
  have lg : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have lo := Real.log_le_log (by norm_num : (0:ℝ)<4)
    (by linarith [weight_log99] : 4≤Real.log 99)
  have cost : (q:ℝ)/Real.log 99 ≤ 2*Real.log 2 := by
    apply (div_le_iff₀ lp).mpr
    have prod := mul_le_mul_of_nonneg_right weight_log99 (show 0≤2*Real.log 2 by positivity)
    nlinarith only [qr,prod,Real.log_two_gt_d9]
  have nn : 0 ≤ localFixedMeanCoefficient q := by
    unfold localFixedMeanCoefficient
    exact mul_nonneg (div_nonneg (by linarith [eulerC_lower]) (localEuler_pos qp).le) (by positivity)
  apply (main_weight_with_error (n:=n) (L:=L) qp hG cut).trans
  rw [Real.log_mul (by norm_num) gp.ne']
  rw [lg] at lo ⊢
  apply (mul_le_mul_of_nonneg_left (show (q:ℝ)/Real.log 99+
    (Real.log (Real.log G)-Real.log (Real.log 99))/2 ≤
    (2*Real.log 2+Real.log (Real.log G))/2 by linarith only [cost,lo]) nn).trans_eq
  ring


private lemma boundary_period_card (lo hi q : ℕ) (qp : 0<q) : ((Finset.Ioc lo hi).filter q.Coprime).card ≤ ((hi-lo+q-1)/q)*q.totient := by
  let C := hi-lo
  let V := (Finset.Icc 1 C).filter fun h => q.Coprime (0+1*(hi+1-h))
  have emb : ((Finset.Ioc lo hi).filter q.Coprime).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun z => hi+1-z)
    · intro z hz
      obtain ⟨iz,cp⟩ := Finset.mem_filter.mp hz
      obtain ⟨lz,zh⟩ := Finset.mem_Ioc.mp iz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by dsimp [C]; omega),
        by simpa only [one_mul,zero_add,Nat.sub_sub_self (by omega : z≤hi+1)] using cp⟩
    · intro z hz r hr e
      have zh := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1).2
      have rh := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2
      change hi+1-z=hi+1-r at e
      omega
  exact emb.trans
    (OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic.progression_sieve_bound
      (a := 0) (m := 1) (y := hi+1) (H := C) qp (Nat.coprime_one_right _) (by dsimp [C]; omega))


private lemma boundary_multiple_count {A U d q : ℕ} (au : A≤U)
    (dp : 0<d) (qp : 0<q) : ((((Finset.Ioc A U).filter q.Coprime).filter (d∣·)).card : ℝ) ≤
  (((U:ℝ)-A)/(d*q)+1)*(q.totient:ℝ) := by
  let I := ((Finset.Ioc A U).filter q.Coprime).filter (d∣·)
  let C := U/d-A/d
  let K := (C+q-1)/q
  have rep {n : ℕ} (hn : n∈I) : n/d*d=n := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  have card : I.card ≤ K*q.totient := by
    apply le_trans _ (boundary_period_card (A/d) (U/d) q qp)
    apply Finset.card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨iw,cp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      obtain ⟨an,nu⟩ := Finset.mem_Ioc.mp iw
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul dp).mpr (by rw [rep hn]; exact an),Nat.div_le_div_right nu⟩,
        cp.of_dvd_right ⟨d,(rep hn).symm⟩⟩
    · intro n hn m hm e
      exact (rep hn).symm.trans ((congrArg (· * d) e).trans (rep hm))
  have num : (K:ℝ) ≤ ((U:ℝ)-A)/(d*q)+1 := by
    by_cases none : C=0
    · have z : K=0 := by dsimp [K]; rw [none,zero_add]; exact Nat.div_eq_of_lt (by omega)
      have : (0:ℝ)≤((U:ℝ)-A)/(d*q) := div_nonneg (sub_nonneg.mpr (by exact_mod_cast au)) (by positivity)
      rw [z,Nat.cast_zero]
      linarith
    have cadd : C-1+(A/d+1) = U/d := by dsimp [C] at *; omega
    have cm : (C-1)*d+(A/d+1)*d=U/d*d := by rw [← Nat.add_mul,cadd]
    have top := Nat.div_mul_le_self U d
    have bot := Nat.lt_mul_div_succ A dp
    rw [Nat.mul_comm d (A/d+1)] at bot
    have cd : (C-1)*d ≤ U-A := by omega
    have block := Nat.div_mul_le_self (C+q-1) q
    have ek : K*q≤C-1+q := by change ((C+q-1)/q)*q≤_; omega
    have ed := Nat.mul_le_mul_right d ek
    rw [Nat.add_mul] at ed
    have h : K*(d*q)≤(U-A)+d*q := by
      calc
        _ = K*q*d := by ring
        _ ≤ (C-1)*d+q*d := ed
        _ ≤ (U-A)+d*q := by rw [Nat.mul_comm d q]; omega
    have rh : (K:ℝ)*(d*q)≤((U:ℝ)-A)+d*q := by rw [← Nat.cast_sub au]; exact_mod_cast h
    have pos : (0:ℝ)<(d:ℝ)*q := by exact_mod_cast Nat.mul_pos dp qp
    rw [← sub_le_iff_le_add,(le_div_iff₀ pos)]
    linarith only [rh]
  have ct : (I.card:ℝ)≤K*(q.totient:ℝ) := by exact_mod_cast card
  exact ct.trans (mul_le_mul_of_nonneg_right num (by positivity))

/-- A translated interval bound for n/φ(n) with the exact local Euler factor. -/

theorem weighted_totient_coprime_interval :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {A U q : ℕ} (_au : A ≤ U) (_qp : 0 < q),
    (∑ n ∈ (Finset.Ioc A U).filter q.Coprime, (n:ℝ)/n.totient) ≤
      localFixedMeanCoefficient q*((U:ℝ)-A+q.totient*((q:ℝ)+1+Real.log (U/q : ℕ))) := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient A U q au qp
  classical
  let M := (Finset.Ioc A U).filter q.Coprime
  let T := ((Finset.Icc 1 U).filter Squarefree).filter q.Coprime
  have row (n : ℕ) (hn : n∈M) :
      (n:ℝ)/n.totient = ∑ d ∈ T, if d∣n then (d.totient:ℝ)⁻¹ else 0 := by
    obtain ⟨iw,cp⟩ := Finset.mem_filter.mp hn
    obtain ⟨an,nu⟩ := Finset.mem_Ioc.mp iw
    have np : 0<n := by omega
    have e : T.filter (·∣n) = n.divisors.filter Squarefree := by
      ext d
      simp only [T,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨_,sd⟩,_⟩,dn⟩
        exact ⟨⟨dn,np.ne'⟩,sd⟩
      · rintro ⟨⟨dn,_⟩,sd⟩
        exact ⟨⟨⟨⟨Nat.pos_of_dvd_of_pos dn np,(Nat.le_of_dvd np dn).trans nu⟩,sd⟩,cp.of_dvd_right dn⟩,dn⟩
    rw [← Finset.sum_filter,e,totient_divisor_expansion np]
  have swap : (∑ n ∈ M, (n:ℝ)/n.totient) =
      ∑ d ∈ T, (d.totient:ℝ)⁻¹*((M.filter (d∣·)).card:ℝ) := by
    rw [Finset.sum_congr rfl row,Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => by
      rw [← Finset.sum_filter]
      simp [mul_comm]
  have pos : 0≤((U:ℝ)-A)*((q.totient:ℝ)/q) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast au)) (by positivity)
  have err : (∑ d ∈ T, (d.totient:ℝ)⁻¹) ≤
      localFixedMeanCoefficient q*((q:ℝ)+1+Real.log (U/q : ℕ)) := by
    apply le_trans _ (reciprocal_totient_coprime_prefix qp U)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro d hd
    obtain ⟨hs,cp⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,cp⟩
  change (∑ n ∈ M, (n:ℝ)/n.totient) ≤ _
  rw [swap]
  calc
    _ ≤ ∑ d ∈ T, (((d:ℝ)*d.totient)⁻¹*(((U:ℝ)-A)*(q.totient/q))+
        (d.totient:ℝ)⁻¹*q.totient) := by
      apply Finset.sum_le_sum
      intro d hd
      have dp := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      apply (mul_le_mul_of_nonneg_left (boundary_multiple_count au dp qp)
        (by positivity : 0 ≤ (d.totient:ℝ)⁻¹)).trans_eq
      ring
    _ = (∑ d ∈ T, ((d:ℝ)*d.totient)⁻¹)*(((U:ℝ)-A)*(q.totient/q)) +
        (∑ d ∈ T, (d.totient:ℝ)⁻¹)*q.totient := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
    _ ≤ _ := by
      apply (add_le_add (mul_le_mul_of_nonneg_right (coprime_euler_bound _ qp) pos)
        (mul_le_mul_of_nonneg_right err (by positivity : (0:ℝ)≤q.totient))).trans_eq
      unfold localFixedMeanCoefficient
      ring

/-- Discrete Abel majorization on (A,H]. A uniform additive discrepancy costs
the value of the decreasing weight at the left endpoint. -/

theorem boundary_abel {A H : ℕ} {w f : ℕ → ℝ} {C E : ℝ}
    (ah : A≤H) (fn : 0≤f H)
    (anti : ∀ t, A≤t → t<H → f (t+1)≤f t)
    (cap : ∀ t, A≤t → t≤H → (∑ x ∈ Finset.Ioc A t, (w x-C))≤E) : (∑ x ∈ Finset.Ioc A H, w x*f x) ≤
  C*(∑ x ∈ Finset.Ioc A H, f x) + E*f A := by
  let S (t : ℕ) := ∑ x ∈ Finset.Ioc A t, (w x-C)
  have aux (t : ℕ) (at' : A≤t) (th : t≤H) :
      (∑ x ∈ Finset.Ioc A t, (w x-C)*f x) ≤ E*f A+(S t-E)*f t := by
    induction t, at' using Nat.le_induction with
    | base => simp [S]
    | succ t at' ih =>
      have th' : t<H := by omega
      have h := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (cap t at' th'.le))
        (sub_nonpos.mpr (anti t at' th'))
      have step : S (t+1) = S t+(w (t+1)-C) := Finset.sum_Ioc_succ_top at' _
      rw [Finset.sum_Ioc_succ_top at',step]
      change 0 ≤ (S t-E)*(f (t+1)-f t) at h
      nlinarith only [h,ih th'.le]
  have fin := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cap H ah le_rfl)) fn
  have bound := aux H ah le_rfl
  change (S H-E)*f H ≤ 0 at fin
  simp_rw [sub_mul] at bound
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at bound
  linarith


private lemma boundaryKernel_deriv :
  let localFixedBoundaryKernel (A c x : ℝ) : ℝ :=
    (c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2)/x^2
  ∀ {A c x : ℝ} (_xp : 0<x),
    HasDerivAt (localFixedBoundaryKernel A c)
      (((1+(Real.log x-Real.log A)/2)+(c+Real.log x-Real.log A)/2 -
        2*((c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2)))/x^3) x := by
  intro localFixedBoundaryKernel A c x xp
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  unfold localFixedBoundaryKernel
  have h := (((((hasDerivAt_const x c).add (Real.hasDerivAt_log xp.ne')).sub_const (Real.log A)).mul
    (((Real.hasDerivAt_log xp.ne').sub_const (Real.log A)).div_const 2 |>.const_add 1)).div
    ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 xp.ne'))
  convert h using 1 <;> first | rfl | (dsimp; field_simp [xp.ne']; ring)


private lemma boundaryPrimitive_deriv :
  let localFixedBoundaryKernel (A c x : ℝ) : ℝ :=
    (c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2)/x^2
  let localFixedBoundaryPrimitive (A c x : ℝ) : ℝ :=
    -((c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2) +
      (2+c/2+(Real.log x-Real.log A)))/x
  ∀ {A c x : ℝ} (_xp : 0<x),
    HasDerivAt (localFixedBoundaryPrimitive A c) (localFixedBoundaryKernel A c x) x := by
  intro localFixedBoundaryKernel localFixedBoundaryPrimitive A c x xp
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  unfold localFixedBoundaryPrimitive localFixedBoundaryKernel
  have l := (Real.hasDerivAt_log xp.ne').sub_const (Real.log A)
  have h := (((((((hasDerivAt_const x c).add (Real.hasDerivAt_log xp.ne')).sub_const (Real.log A)).mul
    ((l.div_const 2).const_add 1)).add (l.const_add (2+c/2))).neg).div (hasDerivAt_id x) xp.ne')
  convert h using 1 <;> first | rfl | (dsimp; field_simp [xp.ne']; ring)


private lemma boundaryKernel_anti :
  let localFixedBoundaryKernel (A c x : ℝ) : ℝ :=
    (c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2)/x^2
  ∀ {A c : ℝ} (_ap : 0<A) (_hc : 1≤c),
    AntitoneOn (localFixedBoundaryKernel A c) (Set.Ici A) := by
  intro localFixedBoundaryKernel A c ap hc
  apply antitoneOn_of_deriv_nonpos (convex_Ici A)
  · exact fun x hx => (boundaryKernel_deriv (ap.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (boundaryKernel_deriv (ap.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have ax : A ≤ x := interior_subset hx
    have xp := ap.trans_le ax
    rw [(boundaryKernel_deriv xp).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have z := sub_nonneg.mpr (Real.log_le_log ap ax)
    have ch : 0≤c-1 := by linarith
    nlinarith only [z,hc,mul_nonneg ch z,sq_nonneg (Real.log x-Real.log A)]

/-- Integral of the decreasing log-quadratic error majorant. The
antiderivative at the upper endpoint is nonpositive. -/

theorem boundary_log_moment {A H : ℕ} {c : ℝ} (ap : 0<A) (ah : A≤H) (hc : 1≤c) : (∑ x ∈ Finset.Ioc A H,
  (c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2)/(x:ℝ)^2) ≤
    (3*c/2+2)/A := by
  let localFixedBoundaryKernel (A c x : ℝ) : ℝ :=
    (c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2)/x^2
  let localFixedBoundaryPrimitive (A c x : ℝ) : ℝ :=
    -((c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2) +
      (2+c/2+(Real.log x-Real.log A)))/x
  have arp : (0:ℝ)<A := by exact_mod_cast ap
  have ahr : (A:ℝ)≤H := by exact_mod_cast ah
  have hp := arp.trans_le ahr
  let f := localFixedBoundaryKernel A c
  have anti := boundaryKernel_anti arp hc
  have anti' : AntitoneOn f (Set.Icc (A:ℝ) H) :=
    anti.mono (fun _ hx => hx.1)
  have sm := anti'.sum_le_integral_Ico ah
  have sh : (∑ x ∈ Finset.Ioc A H, f x) = ∑ i ∈ Finset.Ico A H, f ↑(i+1) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc,← Finset.sum_Ico_add']
  rw [← sh] at sm
  have intl : (∫ x in (A:ℝ)..H, f x) =
      localFixedBoundaryPrimitive A c H - localFixedBoundaryPrimitive A c A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le ahr] at hx
      exact boundaryPrimitive_deriv (arp.trans_le hx.1)
    · apply AntitoneOn.intervalIntegrable
      rwa [Set.uIcc_of_le ahr]
  have rend : localFixedBoundaryPrimitive A c H ≤ 0 := by
    dsimp [localFixedBoundaryPrimitive]
    have z := sub_nonneg.mpr (Real.log_le_log arp ahr)
    have c0 := show 0 ≤ c by linarith
    apply div_nonpos_of_nonpos_of_nonneg _ hp.le
    apply neg_nonpos.mpr
    rw [add_sub_assoc c]
    positivity
  have lend : localFixedBoundaryPrimitive A c A = -((3*c/2+2)/A) := by
    dsimp [localFixedBoundaryPrimitive]
    ring
  rw [intl,lend] at sm
  change (∑ x ∈ Finset.Ioc A H, f x) ≤ _
  linarith

/-- The complete corrected boundary sum in the small divisor rows. The
constant c bounds the row numerator at A. The logarithmic growth away from A
is included in the integral. -/

theorem boundary_small_rows_le :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {A H q : ℕ} {B c : ℝ} {S : Finset ℕ} {U : ℕ → ℕ}
      (_ap : 0<A) (_ah : A≤H) (_qp : 0<q) (_bp : 0<B) (_hc : 1≤c)
      (_lg : 4≤Real.log (B/(H:ℝ)^2)) (_sub : S ⊆ (Finset.Ioc A H).filter q.Coprime)
      (_num : ∀ x∈S, (q:ℝ)+1+Real.log (U x/q : ℕ) ≤ c+Real.log x-Real.log A),
    (∑ x ∈ S, ((q:ℝ)+1+Real.log (U x/q : ℕ))/
      ((x:ℝ)*x.totient*Real.log (B/(x:ℝ)^2))) ≤
        localFixedMeanCoefficient q / Real.log (B/(A:ℝ)^2) *
          ((3*c/2+2)/A + (q.totient:ℝ)*((q:ℝ)+1+Real.log (H/q : ℕ))*c/(A:ℝ)^2) := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient A H q B c S U ap ah qp bp hc lg sub num
  let localFixedBoundaryKernel (A c x : ℝ) : ℝ :=
    (c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2)/x^2
  classical
  let M := localFixedMeanCoefficient q
  let E := (q.totient:ℝ)*((q:ℝ)+1+Real.log (H/q : ℕ))
  let d := Real.log (B/(A:ℝ)^2)
  let f := localFixedBoundaryKernel A c
  let w (x : ℕ) : ℝ := if q.Coprime x then (x:ℝ)/x.totient else 0
  have arp : (0:ℝ)<A := by exact_mod_cast ap
  have ahr : (A:ℝ)≤H := by exact_mod_cast ah
  have hp := arp.trans_le ahr
  have mn : 0≤M := by
    dsimp [M,localFixedMeanCoefficient]
    exact mul_nonneg (div_nonneg (by linarith [eulerC_lower]) (localEuler_pos qp).le) (by positivity)
  have logq (t : ℝ) (tp : 0<t) :
      Real.log (B/t^2) = Real.log B-2*Real.log t := by
    rw [Real.log_div bp.ne' (pow_ne_zero 2 tp.ne'),Real.log_pow]
    norm_num
  have lgh := lg
  rw [logq _ hp] at lgh
  have dp : 0<d := by
    dsimp [d]
    rw [logq _ arp]
    linarith [Real.log_le_log arp ahr]
  have fx {x : ℕ} (ax : A≤x) : 0≤f x := by
    dsimp [f,localFixedBoundaryKernel]
    have z := sub_nonneg.mpr (Real.log_le_log arp (by exact_mod_cast ax : (A:ℝ)≤x))
    rw [add_sub_assoc]
    have c0 : 0 ≤ c := by linarith
    positivity
  have wn (x : ℕ) : 0≤w x := by dsimp [w]; split_ifs <;> positivity
  have cap (t : ℕ) (at' : A≤t) (th : t≤H) :
      (∑ x ∈ Finset.Ioc A t, (w x-M)) ≤ M*E := by
    have boundT := weighted_totient_coprime_interval at' qp
    have ltlog : Real.log (t/q : ℕ) ≤ Real.log (H/q : ℕ) := by
      by_cases z : t/q=0
      · rw [z,Nat.cast_zero,Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero z)
          (by exact_mod_cast Nat.div_le_div_right th)
    have p0 := mul_le_mul_of_nonneg_left ltlog (Nat.cast_nonneg (α:=ℝ) q.totient)
    have improved : (∑ x ∈ (Finset.Ioc A t).filter q.Coprime, (x:ℝ)/x.totient) ≤
        M*((t:ℝ)-A+E) := by
      apply boundT.trans
      apply mul_le_mul_of_nonneg_left _ mn
      dsimp [E]
      linarith
    rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub at']
    rw [Finset.sum_filter] at improved
    change (∑ x ∈ Finset.Ioc A t, w x)≤_ at improved
    linarith
  have anti := boundaryKernel_anti arp hc
  have ab := boundary_abel (w:=w) (f:=fun i => f i) ah (fx ah)
    (fun i ai _ => anti (by exact_mod_cast ai : (A:ℝ)≤ i)
      (by exact_mod_cast (show A≤ i+1 by omega) : (A:ℝ)≤(i+1:ℕ))
      (by exact_mod_cast Nat.le_succ i)) cap
  have fa : f A = c/(A:ℝ)^2 := by dsimp [f,localFixedBoundaryKernel]; ring
  rw [fa] at ab
  have mom : (∑ x ∈ Finset.Ioc A H, f x) ≤ (3*c/2+2)/A := boundary_log_moment ap ah hc
  calc
    _ ≤ ∑ x ∈ S, w x*f x/d := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨ix,cp⟩ := Finset.mem_filter.mp (sub hx)
      obtain ⟨ax,xh⟩ := Finset.mem_Ioc.mp ix
      have xr : (A:ℝ)≤x := by exact_mod_cast ax.le
      have xp := arp.trans_le xr
      have z := sub_nonneg.mpr (Real.log_le_log arp xr)
      have h4 : 4≤Real.log (B/(x:ℝ)^2) := by
        rw [logq _ xp]
        linarith [Real.log_le_log xp (by exact_mod_cast xh : (x:ℝ)≤H)]
      have lp : 0<Real.log (B/(x:ℝ)^2) := by linarith
      have de : d=Real.log (B/(x:ℝ)^2)+2*(Real.log x-Real.log A) := by
        dsimp [d]
        rw [logq _ xp,logq _ arp]
        ring
      have loss : d ≤ (1+(Real.log x-Real.log A)/2)*Real.log (B/(x:ℝ)^2) := by
        nlinarith only [de,mul_nonneg (sub_nonneg.mpr h4) z]
      have cn : 0≤c+Real.log x-Real.log A := by linarith
      have numle : ((q:ℝ)+1+Real.log (U x/q : ℕ))/Real.log (B/(x:ℝ)^2) ≤
          ((c+Real.log x-Real.log A)*(1+(Real.log x-Real.log A)/2))/d := by
        apply (div_le_div_iff₀ lp dp).mpr
        apply (mul_le_mul_of_nonneg_right (num x hx) dp.le).trans
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left loss cn
      have pp : (0:ℝ)<x.totient := by
        exact_mod_cast Nat.totient_pos.mpr (show 0<x by omega)
      calc
        _ = ((x:ℝ)/x.totient/(x:ℝ)^2) *
              (((q:ℝ)+1+Real.log (U x/q : ℕ))/Real.log (B/(x:ℝ)^2)) := by
                field_simp
        _ ≤ _ := (mul_le_mul_of_nonneg_left numle (by positivity : 0 ≤ (x:ℝ)/x.totient/(x:ℝ)^2)).trans_eq (by
          dsimp [w,f,localFixedBoundaryKernel]
          rw [if_pos cp]
          ring)
    _ ≤ ∑ x ∈ Finset.Ioc A H, w x*f x/d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (sub.trans (Finset.filter_subset _ _))
      intro x hx _
      exact div_nonneg (mul_nonneg (wn x) (fx (Finset.mem_Ioc.mp hx).1.le)) dp.le
    _ = (∑ x ∈ Finset.Ioc A H, w x*f x)/d := (Finset.sum_div ..).symm
    _ ≤ _ := by
      apply (div_le_div_of_nonneg_right (ab.trans (add_le_add_left (mul_le_mul_of_nonneg_left mom mn)
        (M*E*(c/(A:ℝ)^2)))) dp.le).trans_eq
      dsimp [M,E,d]
      ring

/-- The endpoint weight after partial summation. The real bound is valid for
all heights D, including those below the integer cutoff. -/

theorem boundary_at_cutoff :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {n D a q : ℕ} (_hn : 2220000600000<n) (_an : a≤n) (_q6 : q∣6),
    let G := localWidth n
    let R := (n:ℝ)/G
    let H := min D ⌊Real.sqrt G/10⌋₊
    let L := localFixedLower n a G
    let S := localFixedFirst n H L q
    let U (x : ℕ) := min H (n*x/L)
    let A := ⌊0.49*R⌋₊
    let J := Real.log (Real.exp 1*n/(2*q*G))
    let c := (q:ℝ)+J
    (∑ x ∈ S, ((q:ℝ)+1+Real.log (U x/q : ℕ))/((x:ℝ)*x.totient*Real.log (0.99*G/(x:ℝ)^2))) ≤
      localFixedMeanCoefficient q / Real.log (0.99*G/(A:ℝ)^2) *
        ((3*c/2+2)/A + (q.totient:ℝ)*((q:ℝ)+1+Real.log (H/q : ℕ))*c/(A:ℝ)^2) := by
  intro localWidth localFixedLower localFixedFirst localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient n D a q hn an q6 G R H L S U A J c
  obtain ⟨gmin,rmin,_,_,geom⟩ := small_width_geometry hn
  change 10000≤G at gmin
  change 1000≤R at rmin
  change 25*(n:ℝ)^2≤G^3 at geom
  have gp : 0<G := by linarith
  have rp : 0<R := by linarith
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have qp : 0<q := Nat.pos_of_dvd_of_pos q6 (by decide)
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have qcap : (q:ℝ)≤6 := by exact_mod_cast Nat.le_of_dvd (by decide : 0<6) q6
  have thin : 1000*G≤n := (le_div_iff₀ gp).mp rmin
  have aup : (A:ℝ)≤0.49*R := Nat.floor_le (by positivity)
  have alo := Nat.lt_floor_add_one (0.49*R)
  change 0.49*R<(A:ℝ)+1 at alo
  have ap : 0<A := by exact_mod_cast (show (0:ℝ)<A by linarith)
  have arp : 0<(A:ℝ) := by exact_mod_cast ap
  have ratio : 0<R/(2*q) := by positivity
  have jval : J = 1+Real.log (R/(2*q)) := by
    change Real.log (Real.exp 1*n/(2*q*G))=_
    have eq : Real.exp 1*n/(2*q*G) = Real.exp 1*(R/(2*q)) := by dsimp [R]; ring
    rw [eq,Real.log_mul (Real.exp_pos 1).ne' ratio.ne',Real.log_exp]
  have jmin : 1≤J := by
    rw [jval]
    have h := Real.log_nonneg ((one_le_div (by positivity : 0<(2:ℝ)*q)).mpr
      (show 2*(q:ℝ)≤R by linarith))
    linarith
  have hc : 1≤c := by dsimp [c]; linarith
  have sub : S ⊆ (Finset.Ioc A H).filter q.Coprime := by
    intro x hx
    obtain ⟨_,_,cp,bottom,_,_⟩ := small_row_geometry an gp thin hx
    change 0.499*R≤(x:ℝ) at bottom
    have ax : A<x := by exact_mod_cast (show (A:ℝ)<x by linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ax,(Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2⟩,cp⟩
  by_cases ah : A≤H
  · have hr : (A:ℝ)≤H := by exact_mod_cast ah
    have hp := arp.trans_le hr
    have hcap : 100*(H:ℝ)^2≤G := by
      have hnat : (H:ℝ)≤⌊Real.sqrt G/10⌋₊ := by exact_mod_cast min_le_right D _
      have fl := Nat.floor_le (show 0≤Real.sqrt G/10 by positivity)
      have sq := mul_self_le_mul_self (show 0≤10*(H:ℝ) by positivity)
        (show 10*(H:ℝ)≤Real.sqrt G by linarith)
      nlinarith only [sq,Real.sq_sqrt gp.le]
    have lg : 4≤Real.log (0.99*G/(H:ℝ)^2) := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      calc
        Real.exp 4 = (Real.exp 1)^4 := by simp [← Real.exp_nat_mul]
        _ ≤ (3:ℝ)^4 := by gcongr; linarith [Real.exp_one_lt_d9]
        _ ≤ _ := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hcap,sq_nonneg (H:ℝ)])
    apply boundary_small_rows_le ap ah qp (by positivity) hc lg sub
    intro x hx
    obtain ⟨xp,xu,_,rx,umax,_⟩ := small_row_geometry an gp thin hx
    change x≤U x at xu
    change 0.499*R≤(x:ℝ) at rx
    change (U x:ℝ)≤1.01*x at umax
    have xr : (0:ℝ)<x := by exact_mod_cast xp
    have uq : q≤U x := (show q≤x by exact_mod_cast (show (q:ℝ)≤x by linarith)).trans xu
    have quotp : (0:ℝ)<(U x/q : ℕ) := by exact_mod_cast Nat.div_pos uq qp
    have high : ((U x/q : ℕ):ℝ) ≤ (R/(2*q))*((x:ℝ)/A) := by
      apply (Nat.cast_div_le (α:=ℝ)).trans
      apply (div_le_div_of_nonneg_right umax qr.le).trans
      have scale : (1.01:ℝ)*2*A ≤ R := by linarith
      apply (div_le_iff₀ qr).mpr
      field_simp
      exact scale
    have logs := Real.log_le_log quotp high
    rw [Real.log_mul ratio.ne' (div_pos xr arp).ne',Real.log_div xr.ne' arp.ne'] at logs
    dsimp only [c]
    rw [jval]
    linarith
  · have empty : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨ax,xh⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp (sub hx)).1
      omega)
    rw [empty,Finset.sum_empty]
    have gg : 25*R^2≤G := by
      dsimp [R]
      rw [div_pow,← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [geom]
    have ld : 0<Real.log (0.99*G/(A:ℝ)^2) := by
      apply Real.log_pos ((one_lt_div (by positivity)).mpr ?_)
      have sq := mul_self_le_mul_self arp.le aup
      nlinarith only [sq,gg,gp,sq_pos_of_pos rp]
    have m0 : 0 ≤ localFixedMeanCoefficient q := by
      unfold localFixedMeanCoefficient
      exact mul_nonneg (div_nonneg (by linarith [eulerC_lower]) (localEuler_pos qp).le) (by positivity)
    have cc : 0≤c := by linarith
    have nn : 0≤(q:ℝ)+1+Real.log (H/q : ℕ) := by linarith [Real.log_natCast_nonneg (H/q)]
    positivity


theorem endpoint_absorb :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  ∀ {n D q : ℕ} (_hn : 2220000600000<n) (_q6 : q∣6),
    let G := localWidth n
    let R := (n:ℝ)/G
    let H := min D ⌊Real.sqrt G/10⌋₊
    let A := ⌊0.49*R⌋₊
    let J := Real.log (Real.exp 1*n/(2*q*G))
    let c := (q:ℝ)+J
    let M := localFixedMeanCoefficient q
    M / Real.log (0.99*G/(A:ℝ)^2) *
      ((3*c/2+2)/A + (q.totient:ℝ)*((q:ℝ)+1+Real.log (H/q:ℕ))*c/(A:ℝ)^2) ≤
      M * (1.031*(G/n)) * (J/Real.log (3.9*G^3/(n:ℝ)^2)) * Real.log (7*n/G) := by
  intro localWidth localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient n D q hn q6 G R H A J c M
  obtain ⟨big,Rlo,scale,_,geom⟩ := small_width_geometry hn
  change 10000≤G at big
  change 1000≤R at Rlo
  change 30*Real.log n≤R at scale
  change 25*(n:ℝ)^2≤G^3 at geom
  have gp : 0<G := by linarith
  have rp : 0<R := by linarith
  have nr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have gR : G*R=n := by dsimp [R]; field_simp
  have qs := Nat.le_of_dvd (by decide : 0<6) q6
  have qr : (q:ℝ)≤6 := by exact_mod_cast qs
  have qp := Nat.pos_of_dvd_of_pos q6 (by decide)
  have qrp : (0:ℝ)<q := by exact_mod_cast qp
  have ph : (q.totient:ℝ)≤2 := by
    have d : q∈Nat.divisors 6 := Nat.mem_divisors.mpr ⟨q6,by decide⟩
    rw [show Nat.divisors 6=({1,2,3,6}:Finset ℕ) by decide] at d
    simp only [Finset.mem_insert,Finset.mem_singleton] at d
    rcases d with rfl|rfl|rfl|rfl <;> exact_mod_cast (by decide)
  have floorHi : (A:ℝ)≤0.49*R := Nat.floor_le (by positivity)
  have floorLo : 0.489*R≤(A:ℝ) := by
    have h : 0.49*R<(A:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have ar : 0<(A:ℝ) := by linarith
  have exp1 := Real.exp_one_lt_d9
  have logJ : 5≤J := by
    have e4 : Real.exp 4 < 81 := by
      have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1<3)
        (Real.exp_pos 1).le (by decide : 4≠0)
      rw [show Real.exp (4:ℝ)=(Real.exp 1)^4 by simp]
      norm_num at h ⊢
      exact h
    have h : Real.exp 4 ≤ R/(2*q) := (le_div_iff₀ (by positivity)).mpr
      (by nlinarith only [e4,mul_le_mul_of_nonneg_left qr (Real.exp_pos 4).le,Rlo])
    have lg := (Real.le_log_iff_exp_le (show 0<R/(2*q) by positivity)).mpr h
    have id : Real.exp 1*(n:ℝ)/(2*q*G)=Real.exp 1*(R/(2*q)) := by dsimp [R]; ring
    dsimp [J]; rw [id,Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
    linarith
  have logR : 8≤Real.log (7*n/G) := by
    rw [show 7*(n:ℝ)/G=7*R by dsimp [R]; ring]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1<3)
      (Real.exp_pos 1).le (by decide : 8≠0)
    norm_num at h
    linarith
  have ht : (H:ℝ)≤Real.sqrt G/10 :=
    (show (H:ℝ)≤⌊Real.sqrt G/10⌋₊ by exact_mod_cast min_le_right D _).trans (Nat.floor_le (by positivity))
  have gn : G≤n := by nlinarith only [gR,mul_le_mul_of_nonneg_left Rlo gp.le,big]
  have hlog : Real.log (H/q:ℕ) ≤ R/60 := by
    by_cases zero : H/q=0
    · rw [zero,Nat.cast_zero,Real.log_zero]; positivity
    have z : 0<(↑(H/q:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    have h : (↑(H/q:ℕ):ℝ)≤Real.sqrt n :=
      (by exact_mod_cast Nat.div_le_self H q : (↑(H/q:ℕ):ℝ)≤H).trans
        (ht.trans ((by linarith [Real.sqrt_nonneg G] : Real.sqrt G/10≤Real.sqrt G).trans (Real.sqrt_le_sqrt gn)))
    have l := Real.log_le_log z h
    rw [Real.log_sqrt nr.le] at l
    linarith
  let E := (q.totient:ℝ)*((q:ℝ)+1+Real.log (H/q:ℕ))
  have errorCap : E ≤ 0.1*A := by
    have ha := mul_le_mul_of_nonneg_left (show (q:ℝ)+1+Real.log (H/q:ℕ) ≤ 7+R/60 by linarith)
      (Nat.cast_nonneg q.totient)
    have hb := mul_le_mul_of_nonneg_right ph (show 0≤7+R/60 by positivity)
    dsimp [E]
    linarith
  have cp : 0≤c := by dsimp [c]; linarith
  have scaled : E*c/(A:ℝ)^2 ≤ (0.1*c)/A := by
    apply (div_le_div_iff₀ (sq_pos_of_pos ar) ar).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right errorCap cp) ar.le]
  have ci : 3*c/2+2+0.1*c ≤ (1.031*0.489)*(J*Real.log (7*n/G)) := by
    have ll := mul_le_mul_of_nonneg_left logR (by linarith : 0≤J)
    dsimp [c]
    linarith only [ll,logJ,qr]
  have Jlp : 0≤J*Real.log (7*n/G) := by apply mul_nonneg <;> linarith
  have coeff : (3*c/2+2)/(A:ℝ)+E*c/(A:ℝ)^2 ≤ (1.031/R)*(J*Real.log (7*n/G)) := by
    apply (add_le_add_right scaled _).trans
    rw [← add_div,div_mul_eq_mul_div]
    apply (div_le_div_iff₀ ar rp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right ci rp.le,
      mul_le_mul_of_nonneg_right floorLo Jlp]
  have dp : 0<Real.log (3.9*G^3/(n:ℝ)^2) :=
    Real.log_pos ((one_lt_div (sq_pos_of_pos nr)).mpr
      (by nlinarith only [geom,sq_pos_of_pos nr]))
  have sqA := (sq_le_sq₀ ar.le (by positivity : 0≤0.49*R)).mpr floorHi
  have arg : 3.9*G^3/(n:ℝ)^2 ≤ 0.99*G/(A:ℝ)^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos nr) (sq_pos_of_pos ar)).mpr
    have eq : G^2*R^2=(n:ℝ)^2 := by rw [← mul_pow,gR]
    nlinarith only [mul_le_mul_of_nonneg_left sqA (show 0≤3.9*G^3 by positivity),
      congrArg (fun t : ℝ => G*t) eq,mul_nonneg gp.le (sq_nonneg (n:ℝ))]
  have logs := Real.log_le_log (by positivity) arg
  have M0 : 0≤M := by dsimp [M,localFixedMeanCoefficient]; have := localEuler_pos qp; have := eulerC_lower; positivity
  change M / _ * ((3*c/2+2)/(A:ℝ)+E*c/(A:ℝ)^2) ≤ _
  calc
    _ ≤ (M/Real.log (0.99*G/(A:ℝ)^2))*((1.031/R)*(J*Real.log (7*n/G))) :=
      mul_le_mul_of_nonneg_left coeff (div_nonneg M0 (dp.le.trans logs))
    _ ≤ (M/Real.log (3.9*G^3/(n:ℝ)^2))*((1.031/R)*(J*Real.log (7*n/G))) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left M0 dp logs) (by positivity)
    _ = _ := by
      rw [show 1.031/R=1.031*(G/n) by dsimp [R]; rw [div_div_eq_mul_div]; ring]
      ring


theorem smallRows_le_paperSmall :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedSmallRows (n D a q : ℕ) (G : ℝ) : ℝ :=
    let H := min D ⌊Real.sqrt G/10⌋₊
    let L := localFixedLower n a G
    (∑ x ∈ localFixedFirst n H L q,
      let U := min H (n*x/L)
      (2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) *
        (localFixedMeanCoefficient q*((U:ℝ)-x+q.totient*((q:ℝ)+1+Real.log (U/q : ℕ)))/x))
  let localFixedPaperSmall (n q : ℕ) (G : ℝ) : ℝ :=
    let V := G^2/n
    2.01*(localFixedMeanCoefficient q)^2*(V*Real.log (4*Real.log G) +
      1.03*q.totient*V*(Real.log (Real.exp 1*n/(2*q*G))/Real.log (3.9*G^3/(n:ℝ)^2))*
        Real.log (7*n/G) +
      (10*q.totient*Real.sqrt G/Real.log 99)*(Real.log (Real.sqrt G/10))^2)
  ∀ {n D a q : ℕ} (_hn : 2220000600000<n)
      (_an : a≤n) (_q6 : q∣6),
    localFixedSmallRows n D a q (localWidth n) ≤ localFixedPaperSmall n q (localWidth n) := by
  intro localWidth localFixedLower localFixedFirst localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedSmallRows localFixedPaperSmall n D a q hn an q6
  let G := localWidth n
  let R := (n:ℝ)/G
  let H := min D ⌊Real.sqrt G/10⌋₊
  let L := localFixedLower n a G
  let S := localFixedFirst n H L q
  let M := localFixedMeanCoefficient q
  let t := Real.log (4*Real.log G)
  let u := Real.log (Real.exp 1*n/(2*q*G))/Real.log (3.9*G^3/(n:ℝ)^2)
  let v := Real.log (7*n/G)
  have qp := Nat.pos_of_dvd_of_pos q6 (by decide)
  have qs := Nat.le_of_dvd (by decide : 0<6) q6
  have qr : (q:ℝ)≤6 := by exact_mod_cast qs
  have qrp : (0:ℝ)<q := by exact_mod_cast qp
  obtain ⟨big,Rlo,_,ceilG,geom⟩ := small_width_geometry hn
  change 10000≤G at big
  change 1000≤R at Rlo
  change (↑⌈G⌉₊:ℝ)≤1.0001*G at ceilG
  change 25*(n:ℝ)^2≤G^3 at geom
  have gp : 0<G := by linarith
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have thin := (le_div_iff₀ gp).mp Rlo
  have cut : 100*(H:ℝ)^2≤G := by
    have h : (H:ℝ)≤⌊Real.sqrt G/10⌋₊ := by exact_mod_cast min_le_right D _
    have fl := Nat.floor_le (show 0≤Real.sqrt G/10 by positivity)
    have xx := mul_self_le_mul_self (show 0≤10*(H:ℝ) by positivity)
      (show 10*(H:ℝ)≤Real.sqrt G by linarith)
    nlinarith only [xx,Real.sq_sqrt gp.le]
  have mainbound := main_weight_bound (n:=n) (L:=L) q6 (by linarith : 100≤G) cut
  have endbound := (boundary_at_cutoff (D:=D) hn an q6).trans (endpoint_absorb hn q6)
  have h := small_rows_split (D:=D) an gp thin qp
  have mp : 0≤M := by
    dsimp [M,localFixedMeanCoefficient]; have := localEuler_pos qp; have := eulerC_lower; positivity
  have tp : 0≤t := by
    have lg := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤G)
    exact Real.log_nonneg (by linarith [Real.log_two_gt_d9])
  have up : 0≤u := by
    apply div_nonneg
    · apply Real.log_nonneg
      apply (one_le_div (by positivity)).mpr
      have bounds := mul_le_mul_of_nonneg_right qr gp.le
      nlinarith only [bounds,thin,mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ)≤1)) nr.le]
    · apply Real.log_nonneg ((one_le_div (sq_pos_of_pos nr)).mpr ?_)
      nlinarith only [geom,sq_pos_of_pos nr]
  have vp : 0≤v := Real.log_nonneg ((one_le_div gp).mpr (by linarith))
  have joint : localFixedSmallRows n D a q G ≤ 2*(⌈G⌉₊:ℝ)*M*
      ((2.005*G/n)*(M/2*t) + q.totient*(M*(1.031*(G/n))*u*v)) :=
    h.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left mainbound (by positivity))
      (mul_le_mul_of_nonneg_left endbound (Nat.cast_nonneg _))) (by positivity))
  let X := G^2/n*t
  let Y := (q.totient:ℝ)*(G^2/n)*u*v
  let Z := (10*q.totient*Real.sqrt G/Real.log 99)*(Real.log (Real.sqrt G/10))^2
  have xp : 0≤X := by dsimp [X]; positivity
  have yp : 0≤Y := by dsimp [Y]; positivity
  have zp : 0≤Z := by dsimp [Z]; have := Real.log_pos (by norm_num : (1:ℝ)<99); positivity
  apply joint.trans
  calc
    _ ≤ 2*(1.0001*G)*M*((2.005*G/n)*(M/2*t)+q.totient*(M*(1.031*(G/n))*u*v)) := by gcongr
    _ = M^2*((1.0001*2.005)*X+(2*1.0001*1.031)*Y) := by dsimp [X,Y]; ring
    _ ≤ 2.01*M^2*(X+1.03*Y+Z) := by
      nlinarith only [mul_nonneg (sq_nonneg M) xp,mul_nonneg (sq_nonneg M) yp,mul_nonneg (sq_nonneg M) zp]
    _ = localFixedPaperSmall n q G := by dsimp only [localFixedPaperSmall,X,Y,Z,M,u,v,t]; ring

end Erdos402.SectionFive.Fixed

namespace Erdos402.SectionFive.PaperNumeric

open Fixed

open OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic


private theorem normalize :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedTailBound (n : ℕ) (q : ℕ) (G : ℝ) : ℝ :=
    2*(localFixedMeanCoefficient q)^2*((3/10)*(G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
      13*q*Real.sqrt G + 23*(q:ℝ)^2*(n/G))
  let localFixedPaperSmall (n q : ℕ) (G : ℝ) : ℝ :=
    let V := G^2/n
    2.01*(localFixedMeanCoefficient q)^2*(V*Real.log (4*Real.log G) +
      1.03*q.totient*V*(Real.log (Real.exp 1*n/(2*q*G))/Real.log (3.9*G^3/(n:ℝ)^2))*
        Real.log (7*n/G) +
      (10*q.totient*Real.sqrt G/Real.log 99)*(Real.log (Real.sqrt G/10))^2)
  let localPaperNumericNormalized (q : ℕ) (X z t : ℝ) : ℝ :=
    let g := X-z
    Real.log (4*g) +
      1.03*q.totient*((1+z-Real.log (2*q))/(Real.log 3.9+X-3*z))*(Real.log 7+z) +
      10*q.totient/Real.log 99*(t*(g/2-Real.log 10)^2) +
      0.3*(Real.log 100+z-Real.log q+q+1) + 13*q*t+23*(q:ℝ)^2*t^2
  ∀ {n q : ℕ} {G : ℝ} (_np : 0 < (n:ℝ)) (_qp : 0 < q) (_gp : 0 < G),
    localFixedPaperSmall n q G+(201/200)*localFixedTailBound n q G =
      (G^2/n)*(2.01*(localFixedMeanCoefficient q)^2)*
        localPaperNumericNormalized q (Real.log n) (Real.log ((n:ℝ)/G)) (((n:ℝ)/G)/Real.sqrt G) := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedTailBound localFixedPaperSmall localPaperNumericNormalized n q G np qp gp
  have qr : (0:ℝ) < q := by exact_mod_cast qp
  have sq := Real.sq_sqrt gp.le
  have sp := Real.sqrt_pos.2 gp
  have glog : Real.log (Real.sqrt G)=Real.log G/2 := by
    have h := Real.log_pow (Real.sqrt G) 2
    rw [sq] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  let z := Real.log ((n:ℝ)/G)
  have zeq : z=Real.log n-Real.log G := Real.log_div np.ne' gp.ne'
  have g : Real.log n-z=Real.log G := by rw [zeq]; ring
  have a : Real.log (Real.exp 1*n/(2*q*G)) = 1+z-Real.log (2*q) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (Real.exp_pos _).ne' np.ne',
      Real.log_mul (x:=2*(q:ℝ)) (by positivity) gp.ne',Real.log_exp,zeq]
    ring
  have b : Real.log (3.9*G^3/(n:ℝ)^2)=Real.log 3.9+Real.log n-3*z := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow,zeq]
    push_cast
    ring
  have c : Real.log (7*n/G)=Real.log 7+z := by
    rw [Real.log_div (by positivity) gp.ne',Real.log_mul (by norm_num) np.ne',zeq]
    ring
  have d : Real.log (Real.sqrt G/10)=Real.log G/2-Real.log 10 := by
    rw [Real.log_div sp.ne' (by norm_num),glog]
  have e : Real.log ((100*(n:ℝ)/G)/q)=Real.log 100+z-Real.log q := by
    rw [Real.log_div (by positivity) qr.ne',Real.log_div (by positivity) gp.ne',
      Real.log_mul (by norm_num) np.ne',zeq]
    ring
  let t := ((n:ℝ)/G)/Real.sqrt G
  let V := G^2/n
  have vt : V*t=Real.sqrt G := by
    dsimp [V,t]
    field_simp
    nlinarith only [sq]
  have vt2 : V*t^2=n/G := by
    rw [pow_two,← mul_assoc,vt]
    dsimp [t]
    field_simp
  change _ = V*(2.01*(localFixedMeanCoefficient q)^2)*localPaperNumericNormalized q (Real.log n) z t
  unfold localFixedPaperSmall localFixedTailBound localPaperNumericNormalized
  dsimp only
  rw [a,b,c,d,e,g]
  change 2.01*_*(V*_+1.03*_ *V*_ *_+(10*_*Real.sqrt G/_)*_)+
    (201/200)*(2*_ *((3/10)*V* _+13*_*Real.sqrt G+23*_*((n:ℝ)/G)))=_
  rw [← vt2,← vt]
  ring


private lemma lg99 : (4:ℝ)  ≤  Real.log 99 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^6) (by norm_num : (2:ℝ)^6 ≤ 99)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Real.log_two_gt_d9]


private lemma log7 : Real.log 7  ≤  2 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  rw [show Real.exp 2 = Real.exp 1^2 by simp]
  nlinarith only [Real.exp_one_gt_d9,sq_nonneg (Real.exp 1-2.718)]


private lemma log100 : Real.log 100  ≤  5 := by
  rw [show (100:ℝ)=(2*5)^2 by norm_num,Real.log_pow,Real.log_mul (by norm_num) (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]


private theorem norm_bound :
  let localPaperNumericNormalized (q : ℕ) (X z t : ℝ) : ℝ :=
    let g := X-z
    Real.log (4*g) +
      1.03*q.totient*((1+z-Real.log (2*q))/(Real.log 3.9+X-3*z))*(Real.log 7+z) +
      10*q.totient/Real.log 99*(t*(g/2-Real.log 10)^2) +
      0.3*(Real.log 100+z-Real.log q+q+1) + 13*q*t+23*(q:ℝ)^2*t^2
  let localPaperNumericBudget (q : ℕ) (F Z D T B : ℝ) : ℝ :=
    F + 1.03*q.totient*((1+Z)/D)*(2+Z)+10*q.totient/4*B+
      0.3*(5+Z+q+1)+13*q*T+23*(q:ℝ)^2*T^2
  ∀ {q : ℕ} {X z t s F Z D T B : ℝ} (_qp : 0 < q)
      (_ss : 1 ≤ s) (_z0 : 0 ≤ z) (_zu : z ≤ Z*s) (_tl : 0 ≤ t) (_tu : t ≤ T)
      (_dp : 0 < D) (_de : D*s ≤ Real.log 3.9+X-3*z)
      (_f : Real.log (4*(X-z)) ≤ F*s)
      (_b : t*((X-z)/2-Real.log 10)^2 ≤ B*s),
    localPaperNumericNormalized q X z t  ≤  localPaperNumericBudget q F Z D T B*s := by
  intro localPaperNumericNormalized localPaperNumericBudget q X z t s F Z D T B qp ss z0 zu tl tu dp de f b
  have sp : 0 < s := by linarith
  have zp : 0 ≤ Z := nonneg_of_mul_nonneg_left (z0.trans zu) sp
  have qr : (1:ℝ) ≤ q := by exact_mod_cast qp
  have lq := Real.log_nonneg qr
  have l2 := Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)
  have denom := (mul_pos dp sp).trans_le de
  have rat : (1+z-Real.log (2*q))/(Real.log 3.9+X-3*z)  ≤  (1+Z)/D := by
    apply (div_le_div_iff₀ denom dp).mpr
    calc
      _  ≤  ((1+Z)*s)*D := mul_le_mul_of_nonneg_right (by linarith) dp.le
      _  ≤  _ := by
        simpa only [mul_assoc,mul_comm s D] using
          mul_le_mul_of_nonneg_left de (by linarith : 0 ≤ 1+Z)
  have lgp : 0 ≤ Real.log 7+z := add_nonneg (Real.log_nonneg (by norm_num)) z0
  have lg : Real.log 7+z  ≤  (2+Z)*s := by linarith only [log7,zu,ss]
  have A := mul_le_mul rat lg lgp (div_nonneg (by linarith) dp.le)
  have p : 0 ≤ 1.03*(q.totient:ℝ) := by positivity
  have A' := mul_le_mul_of_nonneg_left A p
  have r := div_le_div_of_nonneg_left (by positivity : 0 ≤ 10*(q.totient:ℝ)) (by norm_num : (0:ℝ) < 4) lg99
  have B' := mul_le_mul r b (mul_nonneg tl (sq_nonneg _)) (by positivity)
  have hC : Real.log 100+z-Real.log q+q+1  ≤  (5+Z+q+1)*s := by
    have h := mul_le_mul_of_nonneg_left ss (show 0 ≤ 5+(q:ℝ)+1 by positivity)
    linarith only [h,log100,zu,lq]
  have ts := (le_mul_of_one_le_right (tl.trans tu) ss)
  have hs := le_mul_of_one_le_right (sq_nonneg T) ss
  have line := mul_le_mul_of_nonneg_left (tu.trans ts) (show 0 ≤ 13*(q:ℝ) by positivity)
  have sqr := mul_le_mul_of_nonneg_left (((sq_le_sq₀ tl (tl.trans tu)).mpr tu).trans hs)
    (show 0 ≤ 23*(q:ℝ)^2 by positivity)
  unfold localPaperNumericNormalized localPaperNumericBudget
  dsimp only
  linarith only [f,A',B',hC,line,sqr]


private lemma budget_four :
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localPaperNumericBudget (q : ℕ) (F Z D T B : ℝ) : ℝ :=
    F + 1.03*q.totient*((1+Z)/D)*(2+Z)+10*q.totient/4*B+
      0.3*(5+Z+q+1)+13*q*T+23*(q:ℝ)^2*T^2
  let localPaperNumericLow (q : ℕ) : ℝ := if q=1 then 800 else if q=2 then 100 else if q=3 then 520 else 70
  let localPaperNumericMiddle (q : ℕ) : ℝ := if q=1 then 190 else if q=2 then 24 else if q=3 then 74 else 10
  let localPaperNumericHigh (q : ℕ) : ℝ := if q=1 then 180 else if q=2 then 24 else if q=3 then 75 else 10
  ∀ {q : ℕ} (_q6 : q∣6) (_ec : localFixedEulerC ≤ 1.96),
    2.01*(localFixedMeanCoefficient q)^2*localPaperNumericBudget q 6 10 4 0.2 20  ≤  localPaperNumericLow q ∧
    2.01*(localFixedMeanCoefficient q)^2*localPaperNumericBudget q 9 11.1 27 0.001 0.25  ≤  localPaperNumericMiddle q ∧
    2.01*(localFixedMeanCoefficient q)^2*localPaperNumericBudget q 10 14 1800 0.001 0.25  ≤  localPaperNumericHigh q := by
  intro localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localPaperNumericBudget localPaperNumericLow localPaperNumericMiddle localPaperNumericHigh q q6 ec
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  have localFixedMeanCoefficient_six :
    ∀ (q : ℕ) (h : q∣6),
      localFixedMeanCoefficient q = localFixedEulerC*(if q=1 then 1 else if q=2 then 1/3 else if q=3 then 4/7 else 4/21) := @Erdos402.SectionFive.Fixed.meanCoefficient_six
  have qs : q∈({1,2,3,6}:Finset ℕ) := by
    have h : q∈(6:ℕ).divisors := Nat.mem_divisors.mpr ⟨q6,by decide⟩
    rwa [show (6:ℕ).divisors={1,2,3,6} by decide] at h
  have sq := (sq_le_sq₀ (by linarith [eulerC_lower] : 0 ≤ localFixedEulerC) (by norm_num)).mpr ec
  rw [localFixedMeanCoefficient_six q q6]
  simp only [Finset.mem_insert,Finset.mem_singleton] at qs
  rcases qs with rfl|rfl|rfl|rfl  <;>
    norm_num [localPaperNumericLow,localPaperNumericMiddle,localPaperNumericHigh,localPaperNumericBudget,show Nat.totient 2 = 1 by decide,
      show Nat.totient 3 = 2 by decide,show Nat.totient 6 = 2 by decide]  <;>
    constructor  <;> first | nlinarith only [sq] | constructor  <;> nlinarith only [sq]


private lemma log10bounds : 2 ≤ Real.log 10 ∧ Real.log 10 ≤ 2.31 := by
  rw [show (10:ℝ)=2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9,Real.log_five_lt_d9,Real.log_five_gt_d9]


private lemma log8000 : Real.log 8000 ≤ 9 := by
  rw [show (8000:ℝ)=(2*10)^3 by norm_num,Real.log_pow,Real.log_mul (by norm_num) (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  rw [show (10:ℝ)=2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]


private lemma log60000 : Real.log 60000 ≤ 11.1 := by
  rw [show (60000:ℝ)=2^5*3*5^4 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]


private lemma log1500 : Real.log 1500 ≤ 7.4 := by
  rw [show (1500:ℝ)=2^2*3*5^3 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]


private lemma mid_late_decay {X R t : ℝ} (l : 50 ≤ X) (rl : 0 ≤ R) (rh : R ≤ X^2)
    (tl : 0 ≤ t) (te : t^2*Real.exp X=R^3) : t*X^2 ≤ 1 ∧ t ≤ 0.001 := by
  have e12 : (122880:ℝ) ≤ Real.exp 12 := by
    rw [show Real.exp 12=Real.exp 1^(12:ℕ) by simp]
    calc
      _ ≤ (2.7:ℝ)^12 := by norm_num
      _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
  have ge := e12.trans (Real.exp_le_exp.mpr (show 12 ≤ X/4 by linarith))
  have series := Real.pow_div_factorial_le_exp (X/4) (show 0 ≤ X/4 by linarith) 5
  norm_num [Nat.factorial] at series
  have bound : X^5 ≤ Real.exp (X/2) := by
    rw [show X/2=X/4+X/4 by ring,Real.exp_add]
    nlinarith only [series,mul_le_mul_of_nonneg_left ge (Real.exp_pos (X/4)).le]
  have bound2 := pow_le_pow_left₀ (show 0 ≤ X^5 by positivity) bound 2
  rw [← Real.exp_nat_mul] at bound2
  norm_num only [Nat.cast_ofNat] at bound2
  rw [show 2*(X/2)=X by ring] at bound2
  have mul : t^2*X^10 ≤ X^6 := by
    have h := (mul_le_mul_of_nonneg_left bound2 (sq_nonneg t)).trans
      (te.le.trans (pow_le_pow_left₀ rl rh 3))
    nlinarith only [h]
  have Xpos : 0 < X := by linarith
  have small : t^2*X^4 ≤ 1 := by
    apply le_of_mul_le_mul_right (a:=X^6) _ (by positivity)
    nlinarith only [mul]
  have v : t*X^2 ≤ 1 := by nlinarith only [small,sq_nonneg (t*X^2-1)]
  have min := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 50) Xpos.le).mpr l) tl
  exact ⟨v,by linarith only [min,v]⟩


private lemma large_log_moment {X z t : ℝ} (tp : 0 ≤ t)
    (diff : 2*Real.log 10 ≤ X-z) (z0 : 0 ≤ z) (hd : t*X^2 ≤ 1) : t*((X-z)/2-Real.log 10)^2 ≤ 0.25 := by
  have ge : 0 ≤ (X-z)/2-Real.log 10 := by linarith
  have X0 : 0 ≤ X := by linarith [log10bounds.1]
  have le : (X-z)/2-Real.log 10 ≤ X/2 := by linarith [log10bounds.1]
  have sq := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ge (by positivity)).mpr le) tp
  linarith only [sq,hd]


private lemma low_data {X R t : ℝ} (big : 28 ≤ X) (top : X < 50)
    (re : R=5*X^2) (tp : 0 ≤ t) (tu : t ≤ 0.2) (te : t^2*Real.exp X=R^3) : 8 ≤ Real.log R ∧ Real.log R ≤ 10 ∧ Real.log (4*(X-Real.log R)) ≤ 6 ∧
t*((X-Real.log R)/2-Real.log 10)^2 ≤ 20 := by
  let localFixedUpper (n a : ℕ) (G : ℝ) : ℕ := min a (⌊2*(n:ℝ)-G⌋₊-a)
  let localPaperNumericLow (q : ℕ) : ℝ := if q=1 then 800 else if q=2 then 100 else if q=3 then 520 else 70
  have X0 : 0 < X := by linarith
  have rp : 0 < R := by rw [re]; positivity
  have localPaperNumericLow : 8 ≤ Real.log R := by
    have more : (5:ℝ)^5 ≤ R := by rw [re]; nlinarith only [big,sq_nonneg (X-28)]
    have log' := Real.log_le_log (by norm_num : (0:ℝ)<5^5) more
    rw [Real.log_pow] at log'
    norm_num only [Nat.cast_ofNat] at log'
    linarith only [log',Real.log_five_gt_d9]
  have localFixedUpper : Real.log R ≤ 10 := by
    have r := (sq_le_sq₀ X0.le (by norm_num : (0:ℝ)≤50)).mpr top.le
    have ss := Real.log_le_log rp (show R ≤ 2^14 by rw [re]; linarith only [r])
    rw [Real.log_pow] at ss
    norm_num only [Nat.cast_ofNat] at ss
    linarith only [ss,Real.log_two_lt_d9]
  have f := Real.log_le_log (show 0<4*(X-Real.log R) by linarith)
    (show 4*(X-Real.log R)≤2^8 by linarith)
  rw [Real.log_pow] at f
  norm_num only [Nat.cast_ofNat] at f
  refine ⟨localPaperNumericLow,localFixedUpper,by linarith [Real.log_two_lt_d9],?_⟩
  let h := (X-Real.log R)/2-Real.log 10
  have h0 : 0 ≤ h := by dsimp [h];linarith [log10bounds.2]
  have result {T H : ℝ} (ht : t ≤ T) (hh : h ≤ H) (cap : T*H^2 ≤ 20) :
      t*h^2 ≤ 20 := (mul_le_mul ht ((sq_le_sq₀ h0 (h0.trans hh)).mpr hh) (sq_nonneg h) (tp.trans ht)).trans cap
  by_cases x1 : X ≤ 32
  · exact result tu (H:=10) (by dsimp [h]; linarith [log10bounds.1]) (by norm_num)
  have et (k : ℕ) (hx : (k:ℝ)≤X) :
      (2.7:ℝ)^k ≤ Real.exp X := by
    calc
      _ ≤ Real.exp 1^k := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp (k:ℝ) := by simp
      _ ≤ _ := Real.exp_le_exp.mpr hx
  by_cases x2 : X ≤ 40
  · have rr : R ≤ 8000 := by rw [re]; nlinarith only [(sq_le_sq₀ X0.le (by norm_num : (0:ℝ)≤40)).mpr x2]
    have e := mul_le_mul_of_nonneg_left (et 32 (by push_cast;linarith)) (sq_nonneg t)
    have r := pow_le_pow_left₀ rp.le rr 3
    have sq : t^2 ≤ 0.1^2 := by norm_num at e; nlinarith only [e,te,r]
    exact result ((sq_le_sq₀ tp (by norm_num)).mp sq) (H:=14)
      (by dsimp [h];linarith [log10bounds.1]) (by norm_num)
  · have rr : R ≤ 12500 := by rw [re]; nlinarith only [(sq_le_sq₀ X0.le (by norm_num : (0:ℝ)≤50)).mpr top.le]
    have e := mul_le_mul_of_nonneg_left (et 40 (by push_cast;linarith)) (sq_nonneg t)
    have r := pow_le_pow_left₀ rp.le rr 3
    have sq : t^2 ≤ 0.01^2 := by norm_num at e; nlinarith only [e,te,r]
    exact result ((sq_le_sq₀ tp (by norm_num)).mp sq) (H:=20)
      (by dsimp [h];linarith [log10bounds.1]) (by norm_num)


private lemma middle_data {X R : ℝ} (big : 50 ≤ X) (top : X < 2000) (re : R=30*X) : Real.log R ≤ 11.1 ∧ 27 ≤ Real.log 3.9+X-3*Real.log R ∧
2*Real.log 10 ≤ X-Real.log R ∧ Real.log (4*(X-Real.log R)) ≤ 9 := by
  have xp : 0<X := by linarith
  have rp : 1 ≤ R := by rw [re];linarith
  have zu := (Real.log_le_log (by linarith : 0<R) (show R ≤ 60000 by rw [re];linarith)).trans log60000
  have expand : Real.log R=Real.log 1500+Real.log (X/50) := by
    rw [← Real.log_mul (by norm_num) (by positivity),re]
    congr 1
    ring
  have zestimate : Real.log R ≤ 7.4+X/50-1 := by
    rw [expand]
    linarith only [log1500,Real.log_le_sub_one_of_pos (show 0<X/50 by positivity)]
  have den := Real.log_nonneg (by norm_num : (1:ℝ)≤3.9)
  have small := Real.log_nonneg rp
  refine ⟨zu,by linarith,by linarith [log10bounds.2],?_⟩
  exact (Real.log_le_log (by linarith : 0<4*(X-Real.log R)) (by linarith : 4*(X-Real.log R)≤8000)).trans log8000


private lemma high_data {X R : ℝ} (big : 2000 ≤ X) (re : R=X^2/40) : Real.log R ≤ 14*(X/2000) ∧ 1800*(X/2000) ≤ Real.log 3.9+X-3*Real.log R ∧
2*Real.log 10 ≤ X-Real.log R ∧ Real.log (4*(X-Real.log R)) ≤ 10*(X/2000) := by
  let s := X/2000
  have ss : 1 ≤ s := by dsimp [s];linarith
  have sp : 0 < s := by linarith
  have re' : R=10^5*s^2 := by rw [re]; dsimp [s];ring
  have expand : Real.log R = 5*Real.log 10+2*Real.log s := by
    rw [re',Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
  have z : Real.log R ≤ 12*s := by
    rw [expand]
    linarith only [Real.log_le_sub_one_of_pos sp,log10bounds.2,ss]
  have zr : 0 ≤ Real.log R := by
    rw [expand];linarith only [log10bounds.1,Real.log_nonneg ss]
  have den := Real.log_nonneg (by norm_num : (1:ℝ)≤3.9)
  have du : 2*Real.log 10 ≤ X-Real.log R := by dsimp [s] at z; linarith [log10bounds.2]
  refine ⟨by change _ ≤ 14*s;linarith,by dsimp [s] at z;linarith,du,?_⟩
  calc
    _ ≤ Real.log (8000*s) := by
      apply Real.log_le_log (by linarith [log10bounds.1])
      dsimp [s]
      linarith
    _ = Real.log 8000+Real.log s := Real.log_mul (by norm_num) sp.ne'
    _ ≤ 10*s := by linarith only [log8000,Real.log_le_sub_one_of_pos sp,ss]

/-- The explicit fixed-coordinate numerical budget, including both divisor heights. -/

theorem paper_numeric_all :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedTailBound (n : ℕ) (q : ℕ) (G : ℝ) : ℝ :=
    2*(localFixedMeanCoefficient q)^2*((3/10)*(G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
      13*q*Real.sqrt G + 23*(q:ℝ)^2*(n/G))
  let localFixedPaperSmall (n q : ℕ) (G : ℝ) : ℝ :=
    let V := G^2/n
    2.01*(localFixedMeanCoefficient q)^2*(V*Real.log (4*Real.log G) +
      1.03*q.totient*V*(Real.log (Real.exp 1*n/(2*q*G))/Real.log (3.9*G^3/(n:ℝ)^2))*
        Real.log (7*n/G) +
      (10*q.totient*Real.sqrt G/Real.log 99)*(Real.log (Real.sqrt G/10))^2)
  let localPaperNumericLow (q : ℕ) : ℝ := if q=1 then 800 else if q=2 then 100 else if q=3 then 520 else 70
  let localPaperNumericMiddle (q : ℕ) : ℝ := if q=1 then 190 else if q=2 then 24 else if q=3 then 74 else 10
  let localPaperNumericHigh (q : ℕ) : ℝ := if q=1 then 180 else if q=2 then 24 else if q=3 then 75 else 10
  ∀ {n q : ℕ} (_hn : 2220000000000<n) (_q6 : q∣6) (_ec : localFixedEulerC ≤ 1.96),
    let X := Real.log n
    let V := localWidth n^2/n
    localFixedPaperSmall n q (localWidth n)+(201/200)*localFixedTailBound n q (localWidth n) ≤
      if X<50 then V*localPaperNumericLow q else if X<2000 then V*localPaperNumericMiddle q else V*(X/2000)*localPaperNumericHigh q := by
  intro localWidth localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedTailBound localFixedPaperSmall localPaperNumericLow localPaperNumericMiddle localPaperNumericHigh n q hn q6 ec
  let localPaperNumericNormalized (q : ℕ) (X z t : ℝ) : ℝ :=
    let g := X-z
    Real.log (4*g) +
      1.03*q.totient*((1+z-Real.log (2*q))/(Real.log 3.9+X-3*z))*(Real.log 7+z) +
      10*q.totient/Real.log 99*(t*(g/2-Real.log 10)^2) +
      0.3*(Real.log 100+z-Real.log q+q+1) + 13*q*t+23*(q:ℝ)^2*t^2
  let localPaperNumericBudget (q : ℕ) (F Z D T B : ℝ) : ℝ :=
    F + 1.03*q.totient*((1+Z)/D)*(2+Z)+10*q.totient/4*B+
      0.3*(5+Z+q+1)+13*q*T+23*(q:ℝ)^2*T^2
  intro X V
  let G := localWidth n
  let R := (n:ℝ)/G
  let t := R/Real.sqrt G
  have xp : 28 ≤ X := (log_gt_28_of_large hn).le
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have gp : 0<G := (paperWidth_bounds hn).1
  have th : 1000*G≤n := (paperWidth_bounds hn).2.1
  have ge := paperWidth_five_sqrt hn
  change 5*(n:ℝ)≤G*Real.sqrt G at ge
  have qp := Nat.pos_of_dvd_of_pos q6 (by decide)
  have r0 : 0<R := div_pos np gp
  have r1 : 1≤R := (le_div_iff₀ gp).mpr (by linarith)
  have z0 := Real.log_nonneg r1
  have tp : 0≤t := div_nonneg r0.le (Real.sqrt_nonneg _)
  have tu : t≤0.2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 gp)).mpr
    apply (div_le_iff₀ gp).mpr
    linarith only [ge]
  have te : t^2*Real.exp X=R^3 := by
    have nr : R*G=n := div_mul_cancel₀ _ gp.ne'
    change (R/Real.sqrt G)^2*Real.exp (Real.log n)=R^3
    rw [div_pow,Real.sq_sqrt gp.le,Real.exp_log np,← nr]
    field_simp
  have Vp : 0≤V := by dsimp [V];positivity
  have Mp : 0≤2.01*(localFixedMeanCoefficient q)^2 := by positivity
  have budgets := budget_four q6 ec
  rw [normalize np qp gp]
  change V*(2.01*(localFixedMeanCoefficient q)^2)*localPaperNumericNormalized q X (Real.log R) t ≤ _
  have finish {F Z D T B K s : ℝ} (ss : 1 ≤ s)
      (norm : localPaperNumericNormalized q X (Real.log R) t ≤ localPaperNumericBudget q F Z D T B*s)
      (con : 2.01*(localFixedMeanCoefficient q)^2*localPaperNumericBudget q F Z D T B ≤ K) :
      V*(2.01*(localFixedMeanCoefficient q)^2)*localPaperNumericNormalized q X (Real.log R) t ≤ V*s*K := by
    have h := mul_le_mul_of_nonneg_left norm (mul_nonneg Vp Mp)
    have j := mul_le_mul_of_nonneg_left con (mul_nonneg Vp (by linarith : 0 ≤ s))
    linarith only [h,j]
  by_cases lowx : X<50
  · rw [if_pos lowx]
    have re : R=5*X^2 := by
      change (n:ℝ)/(if X<50 then _ else _) = _
      rw [if_pos lowx]
      field_simp
      rfl
    obtain ⟨z1,z2,f,b⟩ := low_data xp lowx re tp tu te
    have a : 25*R^3≤Real.exp X := by
      rw [← te]
      have sq := (sq_le_sq₀ tp (by norm_num)).mpr tu
      have m := mul_le_mul_of_nonneg_right sq (Real.exp_pos X).le
      linarith only [m]
    have h := Real.log_le_log (by positivity : 0<25*R^3) a
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp,
      show (25:ℝ)=5^2 by norm_num,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    have lg := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤3.9)
    have norm := norm_bound (X:=X) (s:=1) (q:=q) qp (by norm_num) z0 (by simpa only [mul_one] using z2)
      tp tu (by norm_num : (0:ℝ)<4) (by linarith only [h,lg,Real.log_five_gt_d9,Real.log_three_gt_d9])
      (by simpa only [mul_one] using f) (by simpa only [mul_one] using b)
    simpa only [mul_one] using finish (by norm_num : (1:ℝ)≤1) norm budgets.1
  rw [if_neg lowx]
  by_cases mid : X<2000
  · rw [if_pos mid]
    have re : R=30*X := by
      change (n:ℝ)/(if X<50 then _ else if X<2000 then _ else _) = _
      rw [if_neg lowx,if_pos mid]
      field_simp
      rfl
    have rh : R≤X^2 := by rw [re]; nlinarith only [le_of_not_gt lowx,sq_nonneg (X-50)]
    obtain ⟨hd,tu'⟩ := mid_late_decay (le_of_not_gt lowx) r0.le rh tp te
    obtain ⟨zu,den,diff,f⟩ := middle_data (le_of_not_gt lowx) mid re
    have b := large_log_moment tp diff z0 hd
    have norm := norm_bound (X:=X) (s:=1) (q:=q) qp (by norm_num) z0 (by simpa only [mul_one] using zu)
      tp tu' (by norm_num : (0:ℝ)<27) (by simpa only [mul_one] using den)
      (by simpa only [mul_one] using f) (by simpa only [mul_one] using b)
    simpa only [mul_one] using finish (by norm_num : (1:ℝ)≤1) norm budgets.2.1
  rw [if_neg mid]
  have re : R=X^2/40 := by
    change (n:ℝ)/(if X<50 then _ else if X<2000 then _ else _) = _
    rw [if_neg lowx,if_neg mid]
    field_simp
    rfl
  have rh : R≤X^2 := by rw [re];nlinarith only [sq_nonneg X]
  obtain ⟨hd,tu'⟩ := mid_late_decay (le_of_not_gt lowx) r0.le rh tp te
  obtain ⟨zu,den,diff,f⟩ := high_data (le_of_not_gt mid) re
  have b := large_log_moment tp diff z0 hd
  have ss : 1≤X/2000 := by linarith only [le_of_not_gt mid]
  have norm := norm_bound (X:=X) (q:=q) qp ss z0 zu tp tu' (by norm_num : (0:ℝ)<1800) den f
    (show t*((X-Real.log R)/2-Real.log 10)^2≤0.25*(X/2000) by linarith only [b,ss])
  exact finish ss norm budgets.2.2

/-- The version for combining the corrected small rows and the tail directly. -/

theorem paper_numeric_direct :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedTailBound (n : ℕ) (q : ℕ) (G : ℝ) : ℝ :=
    2*(localFixedMeanCoefficient q)^2*((3/10)*(G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
      13*q*Real.sqrt G + 23*(q:ℝ)^2*(n/G))
  let localFixedPaperSmall (n q : ℕ) (G : ℝ) : ℝ :=
    let V := G^2/n
    2.01*(localFixedMeanCoefficient q)^2*(V*Real.log (4*Real.log G) +
      1.03*q.totient*V*(Real.log (Real.exp 1*n/(2*q*G))/Real.log (3.9*G^3/(n:ℝ)^2))*
        Real.log (7*n/G) +
      (10*q.totient*Real.sqrt G/Real.log 99)*(Real.log (Real.sqrt G/10))^2)
  let localPaperNumericLow (q : ℕ) : ℝ := if q=1 then 800 else if q=2 then 100 else if q=3 then 520 else 70
  let localPaperNumericMiddle (q : ℕ) : ℝ := if q=1 then 190 else if q=2 then 24 else if q=3 then 74 else 10
  let localPaperNumericHigh (q : ℕ) : ℝ := if q=1 then 180 else if q=2 then 24 else if q=3 then 75 else 10
  ∀ {n q : ℕ} (_hn : 2220000000000<n) (_q6 : q∣6) (_ec : localFixedEulerC ≤ 1.96),
    let X := Real.log n
    let V := localWidth n^2/n
    localFixedPaperSmall n q (localWidth n)+localFixedTailBound n q (localWidth n) ≤
      if X<50 then V*localPaperNumericLow q else if X<2000 then V*localPaperNumericMiddle q else V*(X/2000)*localPaperNumericHigh q := by
  intro localWidth localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedTailBound localFixedPaperSmall localPaperNumericLow localPaperNumericMiddle localPaperNumericHigh n q hn q6 ec
  have localPaperNumericPaper_numeric_all :
    ∀ {n q : ℕ} (hn : 2220000000000<n) (q6 : q∣6) (ec : localFixedEulerC ≤ 1.96),
      let X := Real.log n
      let V := localWidth n^2/n
      localFixedPaperSmall n q (localWidth n)+(201/200)*localFixedTailBound n q (localWidth n) ≤
        if X<50 then V*localPaperNumericLow q else if X<2000 then V*localPaperNumericMiddle q else V*(X/2000)*localPaperNumericHigh q := @Erdos402.SectionFive.PaperNumeric.paper_numeric_all
  have gp : 0<localWidth n := (paperWidth_bounds hn).1
  have th : 1000*localWidth n ≤ n := (paperWidth_bounds hn).2.1
  have qp := Nat.pos_of_dvd_of_pos q6 (by decide)
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have ql : (q:ℝ)≤6 := by exact_mod_cast Nat.le_of_dvd (by decide : 0<6) q6
  have h : 1≤(100*(n:ℝ)/localWidth n)/q := by
    apply (one_le_div qr).mpr
    apply (le_div_iff₀ gp).mpr
    have a := mul_le_mul_of_nonneg_right ql gp.le
    linarith
  have lg := Real.log_nonneg h
  have tail : 0 ≤ localFixedTailBound n q (localWidth n) := by unfold localFixedTailBound;positivity
  apply le_trans _ (localPaperNumericPaper_numeric_all hn q6 ec)
  linarith only [tail]

end Erdos402.SectionFive.PaperNumeric

namespace Erdos402.SectionFive.GlobalNumeric

open OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic


private lemma mixed_expand :
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  let localMixedBound (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
    let V := localWidth n^2/(n:ℝ)
    let L := Real.log (3*V/localLemma51Ratio n D)
    (1.01/4*V*L+4.01*V)*max (w 6) 0 +
    (1.01/32*V*L+1.3*V)*max (w 3-w 6) 0 +
    (2.02/27*V*L+4.5*V)*max (w 2-w 6) 0 +
    (1.01/108*V*L+0.51*V)*max (w 1-w 2-w 3+w 6) 0
  let localGlobalNumericIntercept (a : ℕ → ℝ) :=
    4.01*a 6 + 1.3*(a 3-a 6) + 4.5*(a 2-a 6) + 0.51*(a 1-a 2-a 3+a 6)
  let localGlobalNumericSlope (a : ℕ → ℝ) :=
    (1.01/4)*a 6 + (1.01/32)*(a 3-a 6) + (2.02/27)*(a 2-a 6) + (1.01/108)*(a 1-a 2-a 3+a 6)
  ∀ (n D : ℕ) (a : ℕ → ℝ) {scale : ℝ} (_sp : 0 ≤ scale)
      (_signs : 0≤a 6 ∧ a 6≤a 3 ∧ a 6≤a 2 ∧ 0≤a 1-a 2-a 3+a 6),
    let V := localWidth n^2/n
    let L := Real.log (3*V/localLemma51Ratio n D)
    localMixedBound n D (fun q => V*scale*a q) = V^2*scale*(localGlobalNumericIntercept a + localGlobalNumericSlope a*L) := by
  intro localWidth localLemma51Ratio localMixedBound localGlobalNumericIntercept localGlobalNumericSlope n D a scale sp signs V L
  have vs : 0≤V*scale := by dsimp [V]; positivity
  have p6 := mul_nonneg vs signs.1
  have p3 := mul_le_mul_of_nonneg_left signs.2.1 vs
  have p2 := mul_le_mul_of_nonneg_left signs.2.2.1 vs
  have p1 := mul_nonneg vs signs.2.2.2
  unfold localMixedBound
  rw [max_eq_left p6, max_eq_left (sub_nonneg.mpr p3), max_eq_left (sub_nonneg.mpr p2), max_eq_left (by linarith only [p1])]
  dsimp [localGlobalNumericIntercept,localGlobalNumericSlope,L,V]; ring


private lemma log_three_upper : Real.log 3 ≤ 1.1 := by
  have h : (3:ℝ)^10 ≤ Real.exp 11 := by
    rw [show Real.exp 11 = Real.exp 1 ^(11:ℕ) by simp]
    exact (by norm_num : (3:ℝ)^10 ≤ (2.718:ℝ)^11).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_exp] at l
  norm_num at l; linarith


private lemma log_forty_upper : Real.log 40 ≤ 3.7 := by
  have h : (40:ℝ)^10 ≤ Real.exp 37 := by
    rw [show Real.exp 37 = Real.exp 1 ^(37:ℕ) by simp]
    exact (by norm_num : (40:ℝ)^10 ≤ (2.718:ℝ)^37).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_exp] at l
  norm_num at l; linarith


private lemma terminal {X r d B k U V : ℝ} (x0 : 0≤X) (k0 : 0≤k) (v0 : 0≤V)
    (cap : X ≤ 2*(d-r)) (line : 1+k*V ≤ B/2) (b0 : 0≤B)
    (base : 3.7 + k*(U+1.1*V) ≤ B*r) : Real.log 40+X + k*(U+V*(Real.log 3+X)) ≤ B*d := by
  nlinarith only [log_forty_upper, base, mul_le_mul_of_nonneg_right line x0,
    mul_le_mul_of_nonneg_left log_three_upper (mul_nonneg k0 v0),
    mul_le_mul_of_nonneg_left cap b0]


private lemma log_ratio :
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  ∀ {n D : ℕ} {G : ℝ} (_np : 0<n) (_dp : 0<D) (_gp : 0<G)
      (_large : (n:ℝ) < G*D) (_sq : (n:ℝ)≤G^2),
    let V := G^2/n
    let X := Real.log (V/localLemma51Ratio n D)
    0≤X ∧ X ≤ 2*(Real.log D-Real.log ((n:ℝ)/G)) := by
  intro localLemma51Ratio n D G np dp gp large sq V X
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have dr : 0<(D:ℝ) := by exact_mod_cast dp
  have vp : 0<V := by dsimp [V]; positivity
  have rp : 0<localLemma51Ratio n D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have sqcap : (n:ℝ)^2≤(G*D)^2 := by gcongr
  have below : localLemma51Ratio n D ≤ V := by
    apply max_le
    · exact (one_le_div nr).mpr sq
    · change _ ≤ G^2/n
      apply (div_le_div_iff₀ (by positivity) nr).mpr
      nlinarith only [sqcap]
  refine ⟨Real.log_nonneg ((one_le_div rp).mpr below),?_⟩
  have cut : V/localLemma51Ratio n D ≤ (D/((n:ℝ)/G))^2 := by
    calc
      _ ≤ V/((n:ℝ)/D^2) := div_le_div_of_nonneg_left vp.le (by positivity) (le_max_right ..)
      _ = _ := by dsimp [V]; field_simp
  have l := Real.log_le_log (div_pos vp rp) cut
  rw [Real.log_pow,Real.log_div dr.ne' (div_pos nr gp).ne'] at l
  simpa using l


private lemma log_seven {s : ℝ} (hs : 1500 ≤ s) : 7 ≤ Real.log s := by
  apply (Real.le_log_iff_exp_le (by linarith)).mpr
  rw [show Real.exp 7 = Real.exp 1 ^(7:ℕ) by simp]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 2.719 by linarith [Real.exp_one_lt_d9]) _).trans
    ((by norm_num : (2.719:ℝ)^7 ≤ 1500).trans hs)


private lemma log_eight {s : ℝ} (hs : 3900 ≤ s) : 8 ≤ Real.log s := by
  apply (Real.le_log_iff_exp_le (by linarith)).mpr
  rw [show Real.exp 8 = Real.exp 1 ^(8:ℕ) by simp]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 2.719 by linarith [Real.exp_one_lt_d9]) _).trans
    ((by norm_num : (2.719:ℝ)^8 ≤ 3900).trans hs)

/-- The three logarithmic regimes and every allowed normalized height D.
Only the outer prime density enters this numeric comparison. -/

theorem compare_fourWeights :
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localCoefficient (n : ℕ) : ℝ :=
    if Real.log n < 50 then (3.6/10)/(Real.log n)^2
    else if Real.log n < 2000 then (3.72/60)/Real.log n else (20*2.9)/(Real.log n)^2
  let localMass (n : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, (2*n-p)
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  let localMixedBound (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
    let V := localWidth n^2/(n:ℝ)
    let L := Real.log (3*V/localLemma51Ratio n D)
    (1.01/4*V*L+4.01*V)*max (w 6) 0 +
    (1.01/32*V*L+1.3*V)*max (w 3-w 6) 0 +
    (2.02/27*V*L+4.5*V)*max (w 2-w 6) 0 +
    (1.01/108*V*L+0.51*V)*max (w 1-w 2-w 3+w 6) 0
  let localGlobalNumericDensity (_ : ℕ) : ℝ := 3/4
  let localGlobalNumericLo (q : ℕ) : ℝ := if q=1 then 800 else if q=2 then 100 else if q=3 then 520 else 70
  let localGlobalNumericMd (q : ℕ) : ℝ := if q=1 then 190 else if q=2 then 24 else if q=3 then 74 else 10
  let localGlobalNumericHi (q : ℕ) : ℝ := if q=1 then 180 else if q=2 then 24 else if q=3 then 75 else 10
  let localGlobalNumericFourWeights (n q : ℕ) : ℝ :=
    let L := Real.log n
    let V := localWidth n^2/n
    if L<50 then V*localGlobalNumericLo q else if L<2000 then V*localGlobalNumericMd q else V*(L/2000)*localGlobalNumericHi q
  ∀ {n D : ℕ} (_hn : 2220000600000<n)
      (_big : (n:ℝ)<localWidth n*D)
      (_densityLower : localGlobalNumericDensity n*localWidth n^2/Real.log n ≤ (localMass n (localWidth n):ℝ)),
    (localMass n (localWidth n):ℝ)*(localWidth n/(2*n)*Real.log (40*(localWidth n^2/n)/localLemma51Ratio n D))+
      localMixedBound n D (localGlobalNumericFourWeights n) ≤ localCoefficient n*((localMass n (localWidth n):ℝ)*Real.log D) := by
  intro localWindow localWidth localCoefficient localMass localLemma51Ratio localMixedBound localGlobalNumericDensity localGlobalNumericLo localGlobalNumericMd localGlobalNumericHi localGlobalNumericFourWeights n D hn big densityLower
  let localGlobalNumericIntercept (a : ℕ → ℝ) :=
    4.01*a 6 + 1.3*(a 3-a 6) + 4.5*(a 2-a 6) + 0.51*(a 1-a 2-a 3+a 6)
  let localGlobalNumericSlope (a : ℕ → ℝ) :=
    (1.01/4)*a 6 + (1.01/32)*(a 3-a 6) + (2.02/27)*(a 2-a 6) + (1.01/108)*(a 1-a 2-a 3+a 6)
  let G := localWidth n
  let P : ℝ := localMass n G
  let V := G^2/(n:ℝ)
  let L := Real.log n
  let X := Real.log (V/localLemma51Ratio n D)
  let F := P*(G/(2*n))
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have L28 : 28<L := log_gt_28_of_large (by omega)
  have Lp : 0<L := by linarith
  have ⟨gp,thin,_⟩ := paperWidth_bounds (n:=n) (by omega)
  change 0<G at gp
  change 1000*G≤n at thin
  change (n:ℝ)<G*D at big
  have dp : 0<D := by
    by_contra! h
    have d0 : D=0 := by omega
    rw [d0,Nat.cast_zero,mul_zero] at big
    linarith
  have vp : 0<V := by dsimp [V]; positivity
  have rp : 0<localLemma51Ratio n D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have pp : 0≤P := by dsimp [P]; positivity
  have fp : 0≤F := by dsimp [F]; positivity
  have shape := paperWidth_five_sqrt (n:=n) (by omega)
  change 5*(n:ℝ)≤G*Real.sqrt G at shape
  have sq : (n:ℝ)≤G^2 := by
    have one : 1≤G := by
      by_contra! h
      have root := Real.sqrt_le_sqrt h.le
      rw [Real.sqrt_one] at root
      nlinarith [mul_le_mul_of_nonneg_left root gp.le, (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))]
    have sqrt_le : Real.sqrt G≤G := (Real.sqrt_le_iff).mpr ⟨gp.le,by nlinarith [mul_nonneg gp.le (sub_nonneg.mpr one)]⟩
    nlinarith only [shape,mul_le_mul_of_nonneg_left sqrt_le gp.le,nr]
  obtain ⟨x0,cap⟩ := log_ratio (n:=n) (D:=D) (G:=G) (by omega) dp gp big sq
  change 0≤X at x0
  change X ≤ 2*(Real.log D-Real.log ((n:ℝ)/G)) at cap
  have lg (a : ℝ) (ap : 0<a) :
      Real.log (a*V/localLemma51Ratio n D) = Real.log a + X := by
    rw [mul_div_assoc,Real.log_mul ap.ne' (div_pos vp rp).ne']
  have go (a : ℕ → ℝ) (t k B b : ℝ) (t0 : 0≤t) (k0 : 0≤k) (B0 : 0≤B)
      (signs : 0≤a 6 ∧ a 6≤a 3 ∧ a 6≤a 2 ∧ 0≤a 1-a 2-a 3+a 6)
      (inter0 : 0 ≤ localGlobalNumericIntercept a) (slope0 : 0 ≤ localGlobalNumericSlope a)
      (wEq : localGlobalNumericFourWeights n = fun q => V*t*a q)
      (scaleCap : (8/3:ℝ)*L*(G/n)*t ≤ k)
      (cEq : localCoefficient n = G/(2*n)*B)
      (logCap : b ≤ Real.log ((n:ℝ)/G))
      (checkBase : 3.7+k*(localGlobalNumericIntercept a+1.1*localGlobalNumericSlope a) ≤ B*b)
      (checkSlope : 1+k*localGlobalNumericSlope a ≤ B/2) :
      P*(G/(2*n)*Real.log (40*V/localLemma51Ratio n D))+
         localMixedBound n D (localGlobalNumericFourWeights n) ≤ localCoefficient n*(P*Real.log D) := by
    have mass0 : 0≤(3/4:ℝ)*G^2/L := by positivity
    have dens : (3/4:ℝ)*G^2/L≤P := densityLower
    have sc : V^2*t≤ F*k := by
      calc
        _ = ((3/4:ℝ)*G^2/L)*(G/(2*n))*((8/3:ℝ)*L*(G/n)*t) := by dsimp [V]; field_simp; ring
        _ ≤ F*k := mul_le_mul (mul_le_mul_of_nonneg_right dens (by positivity)) scaleCap
          (by positivity) fp
    have vpos : 0 ≤ localGlobalNumericIntercept a+localGlobalNumericSlope a*(Real.log 3+X) := by
      have lp := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
      positivity
    have num := terminal x0 k0 slope0 cap checkSlope B0 (checkBase.trans (mul_le_mul_of_nonneg_left logCap B0))
    have mix := mixed_expand n D a t0 signs
    change localMixedBound n D (fun q => V*t*a q) = V^2*t*(localGlobalNumericIntercept a + localGlobalNumericSlope a*Real.log (3*V/localLemma51Ratio n D)) at mix
    rw [wEq,mix,lg 3 (by norm_num),lg 40 (by norm_num),cEq]
    change P*(G/(2*n)*(Real.log 40+X)) + _ ≤ _
    have h1 := mul_le_mul_of_nonneg_right sc vpos
    have h2 := mul_le_mul_of_nonneg_left num fp
    dsimp [F] at h1 h2
    nlinarith only [h1,h2]

  by_cases low : L<50
  · have gw : G=(n:ℝ)/(5*L^2) := if_pos low
    have sEq : (n:ℝ)/G=5*L^2 := by rw [gw]; field_simp
    apply go localGlobalNumericLo 1 (8/(15*28)) 3.6 8 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [localGlobalNumericLo]) (by norm_num [localGlobalNumericLo,localGlobalNumericIntercept]) (by norm_num [localGlobalNumericLo,localGlobalNumericSlope])
    · funext q; change (if L<50 then _ else _) = V*1*localGlobalNumericLo q; rw [if_pos low,mul_one]
    · rw [gw]; field_simp; nlinarith only [L28,sq_nonneg (L-28),nr]
    · change (if L<50 then _ else _) = _; rw [if_pos low,gw]; change (3.6/10)/L^2 = _; field_simp; ring
    · rw [sEq]; exact log_eight (by nlinarith only [L28,sq_nonneg (L-28)])
    · norm_num [localGlobalNumericLo,localGlobalNumericIntercept,localGlobalNumericSlope]
    · norm_num [localGlobalNumericLo,localGlobalNumericSlope]
  by_cases mid : L<2000
  · have gw : G=(n:ℝ)/(30*L) := by change (if L<50 then _ else _) = _; rw [if_neg low,if_pos mid]
    have sEq : (n:ℝ)/G=30*L := by rw [gw]; field_simp
    apply go localGlobalNumericMd 1 (8/90) 3.72 7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [localGlobalNumericMd]) (by norm_num [localGlobalNumericMd,localGlobalNumericIntercept]) (by norm_num [localGlobalNumericMd,localGlobalNumericSlope])
    · funext q; change (if L<50 then _ else if L<2000 then _ else _) = V*1*localGlobalNumericMd q; rw [if_neg low,if_pos mid,mul_one]
    · rw [gw]; field_simp; ring_nf; norm_num
    · change (if L<50 then _ else _) = _; rw [if_neg low,if_pos mid,gw]; change (3.72/60)/L = _; field_simp; ring
    · rw [sEq]; exact log_seven (by linarith)
    · norm_num [localGlobalNumericMd,localGlobalNumericIntercept,localGlobalNumericSlope]
    · norm_num [localGlobalNumericMd,localGlobalNumericSlope]
  have gw : G=40*(n:ℝ)/L^2 := by change (if L<50 then _ else _) = _; rw [if_neg low,if_neg mid]
  have sEq : (n:ℝ)/G=L^2/40 := by rw [gw]; field_simp
  apply go localGlobalNumericHi (L/2000) (8/150) 2.9 7 (by positivity) (by norm_num) (by norm_num)
    (by norm_num [localGlobalNumericHi]) (by norm_num [localGlobalNumericHi,localGlobalNumericIntercept]) (by norm_num [localGlobalNumericHi,localGlobalNumericSlope])
  · funext q; change (if L<50 then _ else if L<2000 then _ else _) = _; rw [if_neg low,if_neg mid]
  · rw [gw]; field_simp; ring_nf; norm_num
  · change (if L<50 then _ else _) = _; rw [if_neg low,if_neg mid,gw]; change (20*2.9)/L^2 = _; field_simp; ring
  · rw [sEq]; exact log_seven (by nlinarith only [le_of_not_gt mid,sq_nonneg (L-2000)])
  · norm_num [localGlobalNumericHi,localGlobalNumericIntercept,localGlobalNumericSlope]
  · norm_num [localGlobalNumericHi,localGlobalNumericSlope]

/-- Separate the fixed-coordinate small-row inequality from the three scalar weight bounds. -/

theorem H3_of_mass_rows_and_four_weights :
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localMass (n : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, (2*n-p)
  let localFixedLower (n a : ℕ) (G : ℝ) : ℕ := ⌈2*(n:ℝ)-2*G⌉₊ - a
  let localFixedFirst (n D L q : ℕ) : Finset ℕ :=
    (Finset.Icc 2 D).filter fun x => L ≤ (n-L)*x ∧ q.Coprime x
  let localFixedBrunTitchmarshAP : Prop :=
    ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
      (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
        2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
  let localFixedEulerTerm (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d:ℝ)^2 / ((d:ℝ)*d.totient)
  let localFixedEulerC : ℝ := ∑' d, localFixedEulerTerm d
  let localFixedLocalEuler (q : ℕ) : ℝ :=
    ∑ t ∈ q.divisors.filter Squarefree, ((t:ℝ)*t.totient)⁻¹
  let localFixedMeanCoefficient (q : ℕ) : ℝ := (localFixedEulerC/localFixedLocalEuler q)*(q.totient/q)
  let localFixedTailBound (n : ℕ) (q : ℕ) (G : ℝ) : ℝ :=
    2*(localFixedMeanCoefficient q)^2*((3/10)*(G^2/n)*(Real.log ((100*(n:ℝ)/G)/q)+q+1) +
      13*q*Real.sqrt G + 23*(q:ℝ)^2*(n/G))
  let localFixedSmallRows (n D a q : ℕ) (G : ℝ) : ℝ :=
    let H := min D ⌊Real.sqrt G/10⌋₊
    let L := localFixedLower n a G
    (∑ x ∈ localFixedFirst n H L q,
      let U := min H (n*x/L)
      (2*(⌈G⌉₊:ℝ)/((x.totient:ℝ)*Real.log (0.99*G/(x:ℝ)^2))) *
        (localFixedMeanCoefficient q*((U:ℝ)-x+q.totient*((q:ℝ)+1+Real.log (U/q : ℕ)))/x))
  let localFixedPaperSmall (n q : ℕ) (G : ℝ) : ℝ :=
    let V := G^2/n
    2.01*(localFixedMeanCoefficient q)^2*(V*Real.log (4*Real.log G) +
      1.03*q.totient*V*(Real.log (Real.exp 1*n/(2*q*G))/Real.log (3.9*G^3/(n:ℝ)^2))*
        Real.log (7*n/G) +
      (10*q.totient*Real.sqrt G/Real.log 99)*(Real.log (Real.sqrt G/10))^2)
  let localGlobalNumericLo (q : ℕ) : ℝ := if q=1 then 800 else if q=2 then 100 else if q=3 then 520 else 70
  let localGlobalNumericMd (q : ℕ) : ℝ := if q=1 then 190 else if q=2 then 24 else if q=3 then 74 else 10
  let localGlobalNumericHi (q : ℕ) : ℝ := if q=1 then 180 else if q=2 then 24 else if q=3 then 75 else 10
  let localGlobalNumericFourWeights (n q : ℕ) : ℝ :=
    let L := Real.log n
    let V := localWidth n^2/n
    if L<50 then V*localGlobalNumericLo q else if L<2000 then V*localGlobalNumericMd q else V*(L/2000)*localGlobalNumericHi q
  ∀ (_bt : localFixedBrunTitchmarshAP)
      (_massLower : ∀ n : ℕ, 2220000600000 < n →
        (3/4:ℝ) * localWidth n^2 / Real.log n ≤ (localMass n (localWidth n):ℝ))
      (_rows : ∀ {n D a : ℕ}, 2220000600000 < n → (n:ℝ)<localWidth n*D →
        a ∈ Finset.Icc ⌈(n:ℝ)-localWidth n⌉₊ n →
        localFixedSmallRows n D a (a.gcd 6) (localWidth n) ≤ localFixedPaperSmall n (a.gcd 6) (localWidth n))
      (_paper : ∀ {n q : ℕ}, 2220000600000 < n → q∣6 →
        localFixedPaperSmall n q (localWidth n) + localFixedTailBound n q (localWidth n) ≤ localGlobalNumericFourWeights n q),
    OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.H3 := by
  intro localWindow localWidth localMass localFixedLower localFixedFirst localFixedBrunTitchmarshAP localFixedEulerTerm localFixedEulerC localFixedLocalEuler localFixedMeanCoefficient localFixedTailBound localFixedSmallRows localFixedPaperSmall localGlobalNumericLo localGlobalNumericMd localGlobalNumericHi localGlobalNumericFourWeights bt massLower rows paper
  let localCoefficient (n : ℕ) : ℝ :=
    if Real.log n < 50 then (3.6/10)/(Real.log n)^2
    else if Real.log n < 2000 then (3.72/60)/Real.log n else (20*2.9)/(Real.log n)^2
  let localLemma51Ratio (n D : ℕ) : ℝ := max 1 ((n:ℝ)/(D:ℝ)^2)
  let localFixedPrimes (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localFixedRowCost (n D a q : ℕ) (G : ℝ) : ℝ :=
    localFixedSmallRows n D a q G + localFixedTailBound n q G
  let localMixedBound (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
    let V := localWidth n^2/(n:ℝ)
    let L := Real.log (3*V/localLemma51Ratio n D)
    (1.01/4*V*L+4.01*V)*max (w 6) 0 +
    (1.01/32*V*L+1.3*V)*max (w 3-w 6) 0 +
    (2.02/27*V*L+4.5*V)*max (w 2-w 6) 0 +
    (1.01/108*V*L+0.51*V)*max (w 1-w 2-w 3+w 6) 0
  let localLargeSieveNumerics : Prop :=
    ∀ (n : ℕ) (A : Finset ℕ), 2220000600000 < n →
      A.card = n → 0 ∉ A → A.gcd id = 1 →
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n) →
      let G := localWidth n
      let P := localFixedPrimes n G
      let occurs (D : ℕ) := ∃ p ∈ P, ∃ a ∈ Finset.Ioc (p/2) n, ∃ d e : ℕ,
        d < e ∧ a*d ∈ A ∧ (p-a)*d ∈ A ∧ a*e ∈ A ∧ (p-a)*e ∈ A ∧ e/d.gcd e = D
      ∀ D : ℕ, occurs D → (∀ E : ℕ, occurs E → E ≤ D) → (n:ℝ) < G*D →
        ∃ w : ℕ → ℝ, (∀ a ∈ Finset.Icc ⌈(n:ℝ)-G⌉₊ n, localFixedRowCost n D a (a.gcd 6) G ≤ w (a.gcd 6)) ∧
          (localMass n G:ℝ)*(G/(2*n)*Real.log (40*(G^2/(n:ℝ))/localLemma51Ratio n D)) +
            localMixedBound n D w ≤ localCoefficient n*((localMass n G:ℝ)*Real.log D)
  have localH3_of_corrected_sieve :
    ∀ (bt : localFixedBrunTitchmarshAP) (numerics : localLargeSieveNumerics),
      OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.H3 := @Erdos402.SectionFive.H3_of_corrected_sieve
  apply localH3_of_corrected_sieve bt
  intro n A hn size zero prim smooth compat G P occurs D witness maximal large
  refine ⟨localGlobalNumericFourWeights n,?_,compare_fourWeights hn large (massLower n hn)⟩
  intro a ha
  exact (add_le_add_left (rows hn large ha) (localFixedTailBound n (a.gcd 6) G)).trans
    (paper hn (Nat.gcd_dvd_right a 6))

end Erdos402.SectionFive.GlobalNumeric

namespace Erdos402.SectionFive

/-- A sharp Brun–Titchmarsh progression bound and a lower bound for the mass
of the outer prime window suffice throughout the three cardinality ranges. -/

theorem H3_of_brun_and_mass :
  let localWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let localWidth (n : ℕ) : ℝ :=
    if Real.log n < 50 then n/(5*(Real.log n)^2)
    else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/(Real.log n)^2
  let localMass (n : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ localWindow n G, (2*n-p)
  let localFixedBrunTitchmarshAP : Prop :=
    ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
      (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
        2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
  ∀ (_bt : localFixedBrunTitchmarshAP)
      (_massLower : ∀ n : ℕ, 2220000600000<n →
        (3/4:ℝ)*localWidth n^2/Real.log n ≤ (localMass n (localWidth n):ℝ)),
    OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.H3 := by
  intro localWindow localWidth localMass localFixedBrunTitchmarshAP bt massLower
  apply GlobalNumeric.H3_of_mass_rows_and_four_weights bt massLower
  · intro n D a hn _ ha
    exact Fixed.smallRows_le_paperSmall hn (Finset.mem_Icc.mp ha).2 (Nat.gcd_dvd_right a 6)
  · intro n q hn q6
    exact PaperNumeric.paper_numeric_direct (by omega) q6 Fixed.eulerC_upper_196

end Erdos402.SectionFive


namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2

/-- The short-interval Brun–Titchmarsh inequality in integer arithmetic progressions. -/
def H1 : Prop :=
  ∀ B Y k a : ℕ, 0 < B → 0 < k → k < Y → a.Coprime k →
    (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
      2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

/-- A lower bound for the weighted mass of the actual outer prime window. -/
def H2 : Prop :=
  ∀ n : ℕ, 2220000600000 < n →
    let L := Real.log n
    let G : ℝ := if L < 50 then n / (5 * L^2) else if L < 2000 then n / (30 * L) else 40 * n / L^2
    let P := (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n : ℝ)-2*G ≤ p ∧ (p : ℝ) ≤ 2*n-G)
    (3/4 : ℝ) * G^2 / L ≤ ((∑ p ∈ P, (2*n-p) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.H3 := by
  intro ap primeMass
  exact Erdos402.SectionFive.H3_of_brun_and_mass ap primeMass

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2
