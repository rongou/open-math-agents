import OMAStatements.S_oeis_a005809

/-!
Write B(n) = (3n choose n). For an odd prime p dividing n and q = p^v_p(n),
B(n) and B(n/p) agree modulo q³. For p = 2 the multiplier is 1 + q³/2.
The proof separates the p-divisible factors in the binomial product, pairs
the remaining indices i and n-i, and evaluates the sum of inverse squares.

Consequently B(p^k) agrees with B(p) modulo p⁶ for p ≥ 5 and k ≥ 2.
At k = 2 this is exactly the modulus in the question. For inputs with two
distinct prime factors, the Chinese remainder theorem gives the exact
smaller-index criterion in the second hypothesis. Removing all copies of an odd
prime p also gives a necessary test on the p-free cofactor modulo p³. A finite
certificate eliminates cofactors from 2 through 11 for arbitrary p and exponent.
-/

namespace OMA.R_oeis_a005809_R2

open Finset
open scoped Nat

private theorem prod_interval_choose (a n : ℕ) :
    ∏ i ∈ Icc 1 n, (a+i) = n.factorial * (a+n).choose n := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  refine prod_bij (fun i _ => i-1) (fun i hi => ?_) (fun i hi j hj hij => ?_)
    (fun j hj => ?_) (fun i hi => ?_)
  · simp only [mem_Icc, mem_range] at *; omega
  · simp only [mem_Icc] at *; omega
  · exact ⟨j+1, mem_Icc.mpr (by simp only [mem_range] at hj; omega), by omega⟩
  · simp only [mem_Icc] at hi; omega

private theorem prod_multiples_interval (p m a : ℕ) (hp : 0 < p) :
    ∏ i ∈ (Icc 1 (p*m)).filter (p ∣ ·), (p*a+i) =
      p^m * ∏ j ∈ Icc 1 m, (a+j) := by
  have h : ∏ i ∈ (Icc 1 (p*m)).filter (p ∣ ·), (p*a+i) =
      ∏ j ∈ Icc 1 m, (p*(a+j)) := by
    symm
    refine prod_bij (fun j _ => p*j) (fun j hj => ?_) (fun j hj k hk hjk => ?_)
      (fun i hi => ?_) (fun j hj => ?_)
    · rw [mem_Icc] at hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hj.1, Nat.mul_le_mul_left p hj.2⟩,
        dvd_mul_right _ _⟩
    · exact Nat.eq_of_mul_eq_mul_left hp hjk
    · obtain ⟨hi, j, rfl⟩ := mem_filter.mp hi
      rw [mem_Icc] at hi
      refine ⟨j, mem_Icc.mpr ⟨?_, Nat.le_of_mul_le_mul_left hi.2 hp⟩, rfl⟩
      by_contra! hj
      have : j = 0 := by omega
      simp [this] at hi
    · ring
  rw [h, Finset.prod_mul_distrib]
  simp

/-- Cancel the factors indexed by multiples of p before passing to modular arithmetic. -/
private theorem choose_lift_cross (p m : ℕ) (hp : 0 < p) :
    (3*(p*m)).choose (p*m) * ∏ i ∈ (Icc 1 (p*m)).filter (¬ p ∣ ·), i =
    (3*m).choose m * ∏ i ∈ (Icc 1 (p*m)).filter (¬ p ∣ ·), (2*(p*m)+i) := by
  let n := p*m
  have h (a : ℕ) := Finset.prod_filter_mul_prod_filter_not (Icc 1 n) (p ∣ ·) (fun i => p*a+i)
  have h0 := h 0
  have h2 := h (2*m)
  dsimp only [n] at h0 h2
  rw [prod_multiples_interval _ _ _ hp, prod_interval_choose, prod_interval_choose] at h0 h2
  simp only [Nat.mul_zero, zero_add, Nat.choose_self, mul_one] at h0
  rw [show p*(2*m)=2*(p*m) by ring, show 2*m+m=3*m by omega, show 2*(p*m)+p*m=3*(p*m) by omega] at h2
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^m * m.factorial from Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos _))
  calc
    _ = (3*(p*m)).choose (p*m) * ((p^m*m.factorial) * ∏ i ∈ (Icc 1 (p*m)).filter (¬ p ∣ ·), i) := by ring
    _ = (p*m).factorial * (3*(p*m)).choose (p*m) := by rw [h0, mul_comm]
    _ = _ := by rw [← h2]; ring

private theorem lift_zmod {p m k : ℕ} (hp : p.Prime) :
    ((3*(p*m)).choose (p*m) : ZMod (p^k)) =
    ((3*m).choose m : ZMod (p^k)) * ∏ i ∈ (Icc 1 (p*m)).filter (¬ p ∣ ·),
      (1 + 2*((p*m : ℕ) : ZMod (p^k))* Ring.inverse (i : ZMod (p^k))) := by
  let s := (Icc 1 (p*m)).filter (¬ p ∣ ·)
  let R := ZMod (p^k)
  have hu (i : ℕ) (hi : i ∈ s) : IsUnit (i : R) :=
    ⟨ZMod.unitOfCoprime i ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm.pow_right k), rfl⟩
  have hD : IsUnit (∏ i ∈ s, (i : R)) := by
    exact IsUnit.prod_iff.mpr hu
  apply hD.mul_right_cancel
  have hc : ((3*(p*m)).choose (p*m) : R) * (∏ i ∈ s, (i : R)) = ((3*m).choose m : R) * (∏ i ∈ s, (2*((p:R)*m)+i)) := by
    have h := congrArg (Nat.castRingHom R) (choose_lift_cross p m hp.pos)
    simpa only [map_mul, map_prod, map_add, map_ofNat, Nat.coe_castRingHom, s] using h
  rw [hc, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have h := Ring.inverse_mul_cancel _ (hu i hi)
  push_cast
  linear_combination -(2*(p:R)*(m:R)) * h




/-- Doubling permutes the units at an odd prime power. Their sum of squares S therefore satisfies 4S = S. -/
private theorem primePow_three_sum_inv_sq {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e) :
    3 * (∑ i ∈ (Finset.range (p ^ e)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ e))⁻¹) ^ 2) = 0 := by
  classical
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu (u : (ZMod (p ^ e))ˣ) :
      ¬ p ∣ (u : ZMod (p ^ e)).val := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mp
    simp
  have heq : ∑ u : (ZMod (p ^ e))ˣ, (u : ZMod (p ^ e)) ^ 2 =
      ∑ i ∈ (Finset.range (p ^ e)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ e))⁻¹) ^ 2 := by
    refine Finset.sum_bij (fun (u : (ZMod (p ^ e))ˣ) _ => ((↑u⁻¹ : ZMod (p ^ e))).val)
      (fun u _ => ?_) (fun u _ v _ huv => ?_) (fun i hi => ?_) (fun u _ => ?_)
    · exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hu _⟩
    · apply inv_injective
      apply Units.ext
      exact ZMod.val_injective _ huv
    · obtain ⟨hi, hpi⟩ := mem_filter.mp hi
      have hunit := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hpi
      exact ⟨hunit.unit⁻¹, mem_univ _, by
        simp [ZMod.val_natCast_of_lt (mem_range.mp hi)]⟩
    · simp [ZMod.inv_coe_unit]
  rw [← heq]
  have nd (i : ℕ) (hi : 0 < i) (hlt : i < p) : ¬ p ∣ i := fun h => hlt.not_ge (Nat.le_of_dvd hi h)
  have twoU : IsUnit (2 : ZMod (p ^ e)) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp he (a := 2)).mpr (nd 2 (by decide) (by omega))
  have hs := (Group.mulLeft_bijective twoU.unit).sum_comp
    (fun u : (ZMod (p ^ e))ˣ => (u : ZMod (p ^ e)) ^ 2)
  simp only [Units.val_mul, IsUnit.unit_spec, mul_pow, ← Finset.mul_sum] at hs
  linear_combination hs


private theorem primePow_three_sum_inv_sq_blocks {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e) (m : ℕ) :
    3 * (∑ i ∈ (range (p ^ e * m)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ e))⁻¹) ^ 2) = 0 := by
  let q := p ^ e
  let f (i : ℕ) : ZMod q := if ¬p ∣ i then (i : ZMod q)⁻¹ ^ 2 else 0
  have block : 3 * (∑ i ∈ range q, f i) = 0 := by
    simpa only [Finset.sum_filter, f] using primePow_three_sum_inv_sq hp hp3 he
  have hq : p ∣ q := dvd_pow_self p (by omega)
  have periodic (a i : ℕ) : f (q*a+i) = f i := by
    have hx : p ∣ q*a := dvd_mul_of_dvd_left hq a
    simp [f, Nat.dvd_add_right hx, Nat.cast_add, Nat.cast_mul]
  rw [Finset.sum_filter]
  change 3 * (∑ i ∈ range (q*m), f i) = 0
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, mul_add, ih]
    simpa only [periodic, zero_add] using block

private theorem primePow_three_sum_inv_sq_Icc {p e n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e)
    (hd : p^e ∣ n) :
    3 * (∑ i ∈ (Icc 1 n).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ e))⁻¹) ^ 2) = 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hpn : p ∣ p^e*m := dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e ≠ 0)) m
  have hr : (Icc 1 (p^e*m)).filter (fun i => ¬ p ∣ i) = (range (p^e*m)).filter (fun i => ¬ p ∣ i) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_,hi⟩, hu⟩
      exact ⟨lt_of_le_of_ne hi (fun h => hu (h.symm ▸ hpn)), hu⟩
    · rintro ⟨hi, hu⟩
      have hn : i ≠ 0 := fun h => hu (h ▸ dvd_zero p)
      exact ⟨⟨by omega,hi.le⟩,hu⟩
  rw [hr]
  exact primePow_three_sum_inv_sq_blocks hp hp3 he m



private theorem prod_to_second_order {R α : Type*} [CommRing R] {n : R} (hn : n^3=0)
    (s : Finset α) (u : α → R) :
    (∏ i ∈ s, (1+2*n*u i)) =
      1+2*n*(∑ i ∈ s, u i) + 2*n^2*((∑ i ∈ s, u i)^2 - ∑ i ∈ s, (u i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi, ih]
    linear_combination (4*u i*((∑ j ∈ s,u j)^2 - ∑ j ∈ s,(u j)^2))*hn

/-- Pair i with N-i and expand the product through degree two. The modulus kills every term of degree three. -/
private theorem prime_unit_product {p : ℕ} (hp : p.Prime) (e m c : ℕ) (he : 0 < e)
    (hsq : 3 * (∑ i ∈ (Icc 1 (p^e*m)).filter (¬ p ∣ ·),
       ((i : ZMod (p^e))⁻¹)^2) = (c : ZMod (p^e))) :
    (∏ i ∈ (Icc 1 (p^e*m)).filter (¬ p ∣ ·),
      (1+2*((p^e*m : ℕ) : ZMod ((p^e)^3)) *
        Ring.inverse (i : ZMod ((p^e)^3)))) =
      1 - ((p^e*m : ℕ) : ZMod ((p^e)^3))^2 * c := by
  classical
  let q := p^e
  let N := q*m
  let R := ZMod (q^3)
  let t : R := (q : R)
  let n : R := (N : R)
  let s := (Icc 1 N).filter (¬ p ∣ ·)
  let u (i : ℕ) : R := Ring.inverse (i : R)
  let red : R →+* ZMod q := ZMod.castHom (dvd_pow_self q (by decide : 3 ≠ 0)) _
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (q^3) := ⟨pow_ne_zero _ (NeZero.ne q)⟩
  have ht : t^3 = 0 := by
    change (q : ZMod (q^3)) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnt : n = t*(m:R) := by dsimp [n,N,t]; rw [Nat.cast_mul]
  have hn : n^3 = 0 := by rw [hnt,mul_pow,ht,zero_mul]
  have hredt : red t = 0 := by
    change red (q : R) = 0
    rw [map_natCast, ZMod.natCast_self]
  have hredn : red n = 0 := by rw [hnt,map_mul,hredt,zero_mul]
  have cast_zero (x : R) (hx : red x = 0) : ∃ c : R, x = t * c := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨c,hc⟩ := hx
    refine ⟨(c : R), ?_⟩
    have hc' := congrArg (Nat.cast : ℕ → ZMod (q^3)) hc
    rw [ZMod.natCast_zmod_val, Nat.cast_mul] at hc'
    exact hc'
  have hq : p ∣ q := dvd_pow_self p (by omega)
  have hN : p ∣ N := dvd_mul_of_dvd_left hq m
  have hmem {i : ℕ} (hi : i ∈ s) : 1 ≤ i ∧ i < N ∧ ¬ p ∣ i := by
    obtain ⟨h,hn⟩ := mem_filter.mp hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp h
    exact ⟨ha,lt_of_le_of_ne hb (fun h => hn (h ▸ hN)),hn⟩
  have reflmem {i : ℕ} (hi : i ∈ s) : N-i ∈ s := by
    obtain ⟨ha,hb,hpnd⟩ := hmem hi
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), fun hd => hpnd ?_⟩
    have := Nat.dvd_sub hN hd
    rwa [Nat.sub_sub_self hb.le] at this
  have hrefl {i : ℕ} (hi : i ∈ s) : N-(N-i) = i := Nat.sub_sub_self (hmem hi).2.1.le
  have hcop {i : ℕ} (hi : i ∈ s) : i.Coprime q :=
    (hp.coprime_iff_not_dvd.mpr (hmem hi).2.2).symm.pow_right e
  have hu {i : ℕ} (hi : i ∈ s) : (i : R)*u i = 1 := by
    apply Ring.mul_inverse_cancel
    exact (ZMod.isUnit_iff_coprime _ _).mpr ((hcop hi).pow_right 3)
  have hpair {i : ℕ} (hi : i ∈ s) : u i + u (N-i) = n*u i*u (N-i) := by
    have hnat : i + (N-i) = N := by have := hmem hi; omega
    have hh : (i : R) + ((N-i : ℕ) : R) = n := by
      change (i : R) + ((N-i : ℕ) : R) = (N : R)
      rw [← Nat.cast_add, hnat]
    calc
      u i + u (N-i) = u i * (((N-i : ℕ) : R)*u (N-i)) + u (N-i)*((i:R)*u i) := by
        rw [hu (reflmem hi), hu hi]; ring
      _ = ((i : R) + ((N-i : ℕ) : R))*u i*u (N-i) := by ring
      _ = _ := by rw [hh]
  have hmap {i : ℕ} (hi : i ∈ s) : red (u i) = (i : ZMod q)⁻¹ := by
    apply ((ZMod.isUnit_iff_coprime _ _).mpr (hcop hi)).mul_left_cancel
    have hm := congrArg red (hu hi)
    rw [map_mul, map_natCast, map_one] at hm
    rw [ZMod.coe_mul_inv_eq_one _ (hcop hi)]
    exact hm
  let T := ∑ i ∈ s, u i*u (N-i)
  let S := ∑ i ∈ s, u i
  let V := ∑ i ∈ s, (u i)^2
  have hsPerm : (∑ i ∈ s, u (N-i)) = S :=
    sum_bij (fun i _ => N-i) (fun _ hi => reflmem hi)
      (fun a ha b hb h => by simpa only [hrefl ha, hrefl hb] using congrArg (N-·) h)
      (fun i hi => ⟨N-i,reflmem hi,hrefl hi⟩) (fun _ _ => rfl)
  have hS : 2*S = n*T := by
    calc 2*S = (∑ i ∈ s, u i) + ∑ i ∈ s, u (N-i) := by rw [hsPerm]; change 2*S=S+S; ring
         _ = ∑ i ∈ s, n*(u i*u (N-i)) := by
           rw [← sum_add_distrib]
           exact sum_congr rfl fun i hi => by rw [hpair hi]; ring
         _ = n*T := (mul_sum ..).symm
  have hSr : (2 : ZMod q)*red S = 0 := by
    have h := congrArg red hS
    simpa only [map_mul,map_ofNat,hredn,zero_mul] using h
  have hTr : red T = -red V := by
    dsimp only [T, V]
    rw [map_sum, map_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have h := congrArg red (hpair hi)
    simp only [map_add, map_mul, hredn, zero_mul] at h
    rw [map_mul, map_pow, show red (u (N-i)) = -red (u i) by linear_combination h]
    ring
  have hVr : 3 * red V = (c : ZMod q) := by
    dsimp only [V]
    rw [map_sum]
    convert hsq using 2
    exact sum_congr rfl fun i hi => by rw [map_pow,hmap hi]
  have hD : red ((T+2*(S^2-V))+(c:R)) = 0 := by
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_natCast,hTr]
    linear_combination (red S)*hSr - hVr
  obtain ⟨z,hz⟩ := cast_zero _ hD
  change (∏ i ∈ s, (1+2*n*u i)) = 1-n^2*(c : R)
  calc _ = 1+2*n*S+2*n^2*(S^2-V) := prod_to_second_order hn s u
       _ = 1+n^2*(T+2*(S^2-V)) := by linear_combination n*hS
       _ = 1-n^2*(c:R) := by
         rw [hnt]
         linear_combination (t*(m:R))^2*hz + ((m:R)^2*z)*ht

private theorem lift_odd {p m e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e)
    (hd : p^e ∣ p*m) :
    (3*(p*m)).choose (p*m) ≡ (3*m).choose m [MOD (p^e)^3] := by
  obtain ⟨a,ha⟩ := hd
  have h := lift_zmod (m := m) (k := e*3) hp
  have hs := primePow_three_sum_inv_sq_Icc hp hp3 he (dvd_mul_right (p^e) a)
  have hprod := prime_unit_product hp e a 0 he (by simpa only [Nat.cast_zero] using hs)
  rw [← ha, Nat.cast_zero, mul_zero, sub_zero] at hprod
  rw [pow_mul, hprod, mul_one] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

private theorem primePowerCube (p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (3 * p^(e+1)).choose (p^(e+1)) ≡
        (3 * p^e).choose (p^e) [MOD (p^(e+1))^3] := by
  have hd : p^(e+1) ∣ p*p^e := by rw [pow_succ']
  simpa only [← pow_succ' p e] using lift_odd (m := p^e) hp (by omega) (by omega : 0 < e+1) hd

private theorem primePowerSquare (p e : ℕ) (hp : p.Prime) :
    (3 * p^(e+1)).choose (p^(e+1)) ≡
        (3 * p^e).choose (p^e) [MOD (p^(e+1))^2] := by
  let n := p^(e+1)
  let V : ZMod n := 3 * (∑ i ∈ (Icc 1 n).filter (¬ p ∣ ·), ((i : ZMod n)⁻¹)^2)
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hprod := prime_unit_product hp (e+1) 1 V.val (Nat.zero_lt_succ _) (by simp [n,V])
  simp only [mul_one] at hprod
  have h := lift_zmod (m := p^e) (k := (e+1)*3) hp
  rw [pow_mul, ← pow_succ' p e, hprod] at h
  let red := ZMod.castHom (pow_dvd_pow n (by decide : 2 ≤ 3)) (ZMod (n^2))
  have hred := congrArg red h
  change ((red _ : ZMod (n^2)) = red _) at hred
  simp only [map_mul, map_sub, map_one, map_pow, map_natCast] at hred
  have hzero : (n : ZMod (n^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  change _ = _ * (1 - (n : ZMod (n^2))^2 * _) at hred
  rw [hzero, zero_mul, sub_zero, mul_one] at hred
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hred

private theorem sum_odd_positions {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ i ∈ (Icc 1 (2*m)).filter (¬ 2 ∣ ·), f i = ∑ j ∈ range m, f (2*j+1) := by
  symm
  refine sum_bij (fun j _ => 2*j+1) (fun j hj => ?_) (fun j hj k hk h => by omega)
    (fun i hi => ?_) (fun _ _ => rfl)
  · simp only [mem_range, mem_filter, mem_Icc] at *
    omega
  · obtain ⟨h,hi⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact ⟨i/2, mem_range.mpr (by omega), by omega⟩

private theorem dyadic_period {e a : ℕ} (f : ZMod (2^(e+1)) → ZMod (2^(e+1))) :
    ∑ i ∈ (Icc 1 (2^(e+1)*a)).filter (¬ 2 ∣ ·), f (i : ZMod (2^(e+1)))⁻¹ =
      (a : ZMod (2^(e+1))) * ∑ j ∈ range (2^e), f (2*(j : ZMod (2^(e+1)))+1) := by
  let q := 2^(e+1)
  let r := 2^e
  let g (j : ℕ) := f (2*(j : ZMod q)+1)⁻¹
  have hq : q = 2*r := pow_succ' 2 e
  have h2r : 2*(r : ZMod q) = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 2), ← Nat.cast_mul, ← hq, ZMod.natCast_self]
  have periodic (a j : ℕ) : g (r*a+j) = g j := by
    dsimp [g]
    push_cast
    congr 2
    linear_combination ((a : ZMod q))*h2r
  have blocks (a : ℕ) : ∑ j ∈ range (r*a), g j = (a : ZMod q) * ∑ j ∈ range r, g j := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [periodic, Nat.cast_succ]
      ring
  have hv (i : ℕ) (hi : i ∈ (range q).filter (¬ 2 ∣ ·)) : IsUnit (i : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.zero_lt_succ e)).mpr (mem_filter.mp hi).2
  have hpre (i : ℕ) (hi : i ∈ (range q).filter (¬ 2 ∣ ·)) :
      ((i : ZMod q)⁻¹).val ∈ (range q).filter (¬ 2 ∣ ·) := by
    have : NeZero q := ⟨pow_ne_zero _ (by decide)⟩
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.zero_lt_succ e)).mp
    rw [ZMod.natCast_zmod_val, ← (hv i hi).unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  have inv_inv (i : ℕ) (hi : i ∈ (range q).filter (¬ 2 ∣ ·)) :
      (((i : ZMod q)⁻¹).val : ZMod q)⁻¹ = i := by
    rw [ZMod.natCast_zmod_val, ← (hv i hi).unit_spec, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv]
  have perm : ∑ i ∈ (range q).filter (¬ 2 ∣ ·), f (i : ZMod q)⁻¹ =
      ∑ i ∈ (range q).filter (¬ 2 ∣ ·), f (i : ZMod q) := by
    refine sum_bij (fun i _ => ((i : ZMod q)⁻¹).val) (fun i hi => hpre i hi)
      (fun i hi j hj hij => ?_) (fun j hj => ?_) (fun _ _ => by rw [ZMod.natCast_zmod_val])
    · have h := congrArg (fun k : ℕ => (k : ZMod q)⁻¹) hij
      change _ = _ at h
      rw [inv_inv _ hi, inv_inv _ hj] at h
      have h' := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1), ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] using h'
    · exact ⟨_, hpre j hj, by rw [inv_inv j hj, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)]⟩
  have heq : (range q).filter (¬ 2 ∣ ·) = (Icc 1 (2*r)).filter (¬ 2 ∣ ·) := by
    ext i
    simp only [mem_filter, mem_range, mem_Icc, hq]
    omega
  rw [heq, sum_odd_positions, sum_odd_positions] at perm
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at perm
  change ∑ i ∈ (Icc 1 (q*a)).filter (¬ 2 ∣ ·), f (i : ZMod q)⁻¹ = _
  rw [show q*a = 2*(r*a) by rw [hq]; ring, sum_odd_positions]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact (blocks a).trans (congrArg ((a : ZMod q)*·) perm)

private theorem dyadic_sum_squares {e a : ℕ} (ha : ¬ 2 ∣ a) :
    let q := 2^(e+1)
    let s := (Icc 1 (q*a)).filter (¬ 2 ∣ ·)
    (∑ i ∈ s, ((i : ZMod q)⁻¹)^2) = ((2^e : ℕ) : ZMod q) := by
  let q := 2^(e+1)
  let r := 2^e
  have hq : q = 2*r := pow_succ' 2 e
  have h2r : 2*(r : ZMod q) = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 2), ← Nat.cast_mul, ← hq, ZMod.natCast_self]
  have htwo (m : ℕ) : 3 * (∑ j ∈ range m, (2*(j : ZMod q)+1)^2) = 4*(m:ZMod q)^3-m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih, Nat.cast_succ]; ring
  have threeunit : IsUnit (3 : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.zero_lt_succ e) (a:=3)).mpr (by decide)
  have hsum : (∑ j ∈ range r, (2*(j : ZMod q)+1)^2) = (r : ZMod q) := by
    apply threeunit.mul_left_cancel
    linear_combination (htwo r) + (2*(r : ZMod q)^2-2)*h2r
  have haodd : a = 2*(a/2)+1 := by omega
  dsimp only
  rw [dyadic_period (f := fun x => x^2), hsum]
  change (a : ZMod q) * r = (r : ZMod q)
  conv_lhs => rw [haodd]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linear_combination ((a/2 : ℕ) : ZMod q)*h2r

/-- The sum of odd squares supplies the extra factor at the prime two. -/
private theorem dyadic_lift (n : ℕ) (hn : 0 < n) (hd : 2 ∣ n) :
    let e := n.factorization 2
    (3*n).choose n ≡ (3*(n/2)).choose (n/2) * (1+2^(3*e-1)) [MOD (2^e)^3] := by
  let a := n / 2^(n.factorization 2)
  obtain ⟨k,hk⟩ : ∃ k, n.factorization 2 = k+1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.prime_two.factorization_pos_of_dvd hn.ne' hd).ne'
  let q := 2^(k+1)
  let r := 2^k
  have hq : q = 2*r := pow_succ' 2 k
  have ha : ¬2 ∣ a := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hN : q*a = n := by
    change 2^(k+1)*a=n
    rw [← hk]
    exact Nat.ordProj_mul_ordCompl_eq_self n 2
  have hsq := dyadic_sum_squares (e:=k) ha
  have h3sq : 3 * ∑ i ∈ (Icc 1 (q*a)).filter (¬ 2 ∣ ·), ((i : ZMod q)⁻¹)^2 = ((3*r : ℕ) : ZMod q) := by
    rw [hsq, Nat.cast_mul, Nat.cast_ofNat]
  have hprod := prime_unit_product Nat.prime_two (k+1) a (3*r) (by omega) h3sq
  have hdiv : 2*(n/2) = n := Nat.mul_div_cancel' hd
  have hB := lift_zmod (k:=(k+1)*3) (m:=n/2) Nat.prime_two
  rw [pow_mul, hdiv] at hB
  rw [hN] at hprod
  rw [hprod] at hB
  let R := ZMod (q^3)
  have hnull : 2 * (q:R)^2 * r = 0 := by
    have h2r : (q:R) = 2*r := by
      simpa only [map_mul, map_ofNat, Nat.coe_castRingHom] using congrArg (Nat.castRingHom R) hq
    have hq3 : (q:R)^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    linear_combination -(q:R)^2*h2r + hq3
  have hc : ∃ b : ℕ, 3*a^2 + 1 = 2*b := by
    have hoa : a = 2*(a/2)+1 := by omega
    refine ⟨6*(a/2)^2+6*(a/2)+2, ?_⟩
    conv_lhs => rw [hoa]
    ring
  obtain ⟨b,hb⟩ := hc
  have hb' : 3*(a:R)^2 + 1 = 2*b := by
    simpa only [map_add, map_mul, map_one, map_ofNat, map_pow, Nat.coe_castRingHom] using congrArg (Nat.castRingHom R) hb
  have hpow : 2^(3*(k+1)-1) = q^2*r := by
    change 2^(3*(k+1)-1) = (2^(k+1))^2 * 2^k
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hcor : (1:R) - (n:R)^2 * ((3*r : ℕ) : R) = 1 + ((q^2*r : ℕ) : R) := by
    have hn' : (q:R)*a=n := by
      simpa only [map_mul, Nat.coe_castRingHom] using congrArg (Nat.castRingHom R) hN
    have hA : ((3*r : ℕ) : R) = 3 * (r:R) := by
      exact map_mul (Nat.castRingHom R) 3 r
    have hB : ((q^2*r : ℕ) : R) = (q:R)^2 * r := by
      exact (map_mul (Nat.castRingHom R) (q^2) r).trans (congrArg (·*(r:R)) (map_pow (Nat.castRingHom R) q 2))
    rw [← hn', hA, hB]
    linear_combination -((q:R)^2*r)*hb' - (b:R)*hnull
  dsimp only
  rw [hk, hpow, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact hB.trans (congrArg (((3*(n/2)).choose (n/2) : R)*·) hcor)

private theorem modEq_cube_iff {n x y : ℕ} (hn : 0 < n) :
    x ≡ y [MOD n^3] ↔
      ∀ p ∈ n.primeFactors, x ≡ y [MOD (p ^ n.factorization p)^3] := by
  constructor
  · intro h p _
    exact h.of_dvd (pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 3)
  · intro h
    rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
      Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    cases k with
    | zero => simp
    | succ k =>
      have hpn : p ∣ n := hp.dvd_of_dvd_pow <|
        (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
      have hm := h p (hp.mem_primeFactors hpn hn.ne')
      rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hm
      apply dvd_trans _ hm
      rw [← pow_mul]
      apply pow_dvd_pow
      have he := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 3 hn.ne')).mp hpk
      simpa [Nat.factorization_pow, mul_comm] using he

/-- Each prime-power component can be evaluated after removing one prime factor. -/
private theorem cofactor_criterion {n : ℕ} (hn : 0 < n) :
    (3*n).choose n ≡ 3 [MOD n^3] ↔ ∀ p ∈ n.primeFactors,
      (3*(n/p)).choose (n/p) * (if p=2 then 1+2^(3*n.factorization p-1) else 1)
        ≡ 3 [MOD (p^n.factorization p)^3] := by
  rw [modEq_cube_iff hn]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hpn
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hd := Nat.dvd_of_mem_primeFactors hpn
  have hlocal : (3*n).choose n ≡
        (3*(n/p)).choose (n/p) * (if p=2 then 1+2^(3*n.factorization p-1) else 1)
          [MOD (p^n.factorization p)^3] := by
    by_cases heq : p=2
    · subst p
      simpa using dyadic_lift n hn hd
    · rw [if_neg heq, mul_one]
      have hpm : p*(n/p) = n := Nat.mul_div_cancel' hd
      have hdiv : p^n.factorization p ∣ p*(n/p) := by rw [hpm]; exact Nat.ordProj_dvd n p
      have h := lift_odd hp (by have := hp.two_le; omega)
        (hp.factorization_pos_of_dvd hn.ne' hd) hdiv
      rwa [hpm] at h
  exact ⟨hlocal.symm.trans, hlocal.trans⟩

private theorem odd_cofactor_cube {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpn : p ∣ n) (hc : (3*n).choose n ≡ 3 [MOD n^3]) :
    (3*(n/p^n.factorization p)).choose (n/p^n.factorization p) ≡ 3 [MOD p^3] := by
  let m := n/p^n.factorization p
  have iter (k : ℕ) :
      (3*(p^k*m)).choose (p^k*m) ≡ (3*m).choose m [MOD p^3] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [pow_succ' p k, Nat.mul_assoc p]
      have h := lift_odd (p := p) (e := 1) (m := p^k*m) hp hp3 (by decide)
        (by rw [pow_one]; exact dvd_mul_right ..)
      exact (by simpa only [pow_one] using h : _ ≡ _ [MOD p^3]).trans ih
  have h := iter (n.factorization p)
  rw [show p^n.factorization p*m = n from Nat.ordProj_mul_ordCompl_eq_self n p] at h
  exact h.symm.trans (hc.of_dvd (pow_dvd_pow_of_dvd hpn 3))

private theorem small_cofactor {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpm : ¬ p ∣ m) (hlo : 2 ≤ m) (hhi : m ≤ 11) :
    ¬ Nat.choose (3*m) m ≡ 3 [MOD p^3] := by
  let v (a : ℕ) := (3*a).factorial / (a.factorial * (2*a).factorial) - 3
  have heq : (3*m).choose m - 3 = v m := by
    rw [Nat.choose_eq_factorial_div_factorial (by omega)]
    change (3*m).factorial / (m.factorial * (3*m-m).factorial) - 3 =
      (3*m).factorial / (m.factorial * (2*m).factorial) - 3
    rw [show 3*m-m=2*m by omega]
  have cert : ∀ j : Fin 10, let a := 2+j.val; let w := v a
      0 < w ∧ w < 600^3 ∧ ∀ r : Fin 600, 2 < r.val → r.val % 2 = 1 → ¬ r.val ∣ a → ¬ r.val^3 ∣ w := by
    dsimp [v]
    decide +kernel
  let j : Fin 10 := ⟨m-2,by omega⟩
  have hj : 2+j.val = m := by dsimp [j]; omega
  have hc := cert j
  dsimp only at hc
  rw [hj] at hc
  intro hm
  have hd : p^3 ∣ v m := by rw [← heq]; exact hm.symm.dvd'
  have hlt : p < 600 := by
    by_contra! hn
    have hb := Nat.le_of_dvd hc.1 hd
    have := Nat.pow_le_pow_left hn 3
    omega
  exact hc.2.2 ⟨p,hlt⟩ hp2 (hp.eq_two_or_odd.resolve_left (by omega)) hpm hd

/-- Telescope the one-step congruences at a fixed modulus. -/
private theorem stabilize_scale {p d s j k : ℕ}
    (hstep : ∀ e : ℕ, Nat.choose (3 * p^(e+1)) (p^(e+1)) ≡
      Nat.choose (3 * p^e) (p^e) [MOD (p^(e+1))^d])
    (hjk : j ≤ k) (hs : s ≤ (j+1)*d) :
    Nat.choose (3 * p^k) (p^k) ≡ Nat.choose (3 * p^j) (p^j) [MOD p^s] := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ e he ih =>
    apply Nat.ModEq.trans _ ih
    apply (hstep e).of_dvd
    rw [← pow_mul]
    exact pow_dvd_pow p (hs.trans (Nat.mul_le_mul_right d (by omega)))

private theorem reject_proper_prime_powers
    (hnosix : ∀ p : ℕ, p.Prime → 5 ≤ p →
      ¬ Nat.choose (3*p) p ≡ 3 [MOD p^6])
    (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    ¬ Nat.choose (3 * p^k) (p^k) ≡ 3 [MOD (p^k)^3] := by
  intro h
  have h6 := h.of_dvd (show p ^ 6 ∣ (p^k)^3 by
    rw [← pow_mul]; exact pow_dvd_pow p (by omega))
  by_cases h5 : 5 ≤ p
  · have hc := stabilize_scale (p := p) (d := 3) (s := 6) (j := 1)
      (fun e => primePowerCube p e hp h5) (by omega : 1 ≤ k) (by decide)
    exact hnosix p hp h5 (by simpa using hc.symm.trans h6)
  have hcases : p = 2 ∨ p = 3 := by
    interval_cases p <;> norm_num at *
  rcases hcases with rfl | rfl
  · have hc := stabilize_scale (p := 2) (d := 2) (s := 3) (j := 1)
      (fun e => primePowerSquare 2 e hp) (by omega : 1 ≤ k) (by decide)
    have hbad := hc.symm.trans (h6.of_dvd (show 2^3 ∣ 2^6 by decide))
    exact (by decide : ¬ Nat.choose (3 * 2^1) (2^1) ≡ 3 [MOD 2^3]) hbad
  · have hc := stabilize_scale (p := 3) (d := 2) (s := 6) (j := 2)
      (fun e => primePowerSquare 3 e hp) hk (by decide)
    exact (by decide : ¬ Nat.choose (3 * 3^2) (3^2) ≡ 3 [MOD 3^6]) (hc.symm.trans h6)

/-- Only the value at the prime itself is needed to test all its proper powers. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (3*p).choose p ≡ 3 [MOD p^6]

/-- A mixed input must have a prime divisor detecting failure at a smaller index. -/
def H2 : Prop := ∀ n : ℕ, n.primeFactors.Nontrivial →
    (∀ p ∈ n.primeFactors, 2 < p →
      let m := n / p^n.factorization p
      11 < m ∧ (3*m).choose m ≡ 3 [MOD p^3]) →
    ∃ p ∈ n.primeFactors,
      ¬ (3*(n/p)).choose (n/p) * (if p=2 then 1+2^(3*n.factorization p-1) else 1)
          ≡ 3 [MOD (p^n.factorization p)^3]

/-- A counterexample in any proper prime power exists exactly when the test at
some prime p ≥ 5 succeeds. In that event p² itself is a counterexample. -/
theorem primePower_criterion : H1 ↔ ∀ p k : ℕ, p.Prime → 2 ≤ k →
    ¬ (3*p^k).choose (p^k) ≡ 3 [MOD (p^k)^3] := by
  constructor
  · exact reject_proper_prime_powers
  · intro hexcl p hp hp5 hpass
    apply hexcl p 2 hp (by decide)
    have h : (3*p^2).choose (p^2) ≡ (3*p).choose p [MOD (p^2)^3] := by
      simpa only [pow_one] using primePowerCube p 1 hp hp5
    apply h.trans
    rwa [← pow_mul]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005809.main := by
  intro h1 h2 n hn
  constructor
  · intro hc
    by_cases hpow : IsPrimePow n
    · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
      by_cases hk2 : 2 ≤ k
      · exact (primePower_criterion.mp h1 p k hp hk2 hc).elim
      have hk1 : k = 1 := by omega
      subst k
      simp only [pow_one] at hc ⊢
      refine ⟨hp,hp.mod_two_eq_one_iff_ne_two.mpr ?_⟩
      rintro rfl
      exact (by decide : ¬ (3*2).choose 2 ≡ 3 [MOD 2^3]) hc
    · have hmix := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hpow
      have admissible (p : ℕ) (hpn : p ∈ n.primeFactors) (hp2 : 2 < p) :
          let m := n / p^n.factorization p
          11 < m ∧ (3*m).choose m ≡ 3 [MOD p^3] := by
        let m := n / p^n.factorization p
        have hp := Nat.prime_of_mem_primeFactors hpn
        have hd := Nat.dvd_of_mem_primeFactors hpn
        have hco := odd_cofactor_cube hp hp2 hd hc
        have hm : 1 < m := by
          have hmpos : 0 < m := Nat.ordCompl_pos p (by omega : n ≠ 0)
          by_contra! hsmall
          have hm1 : m = 1 := by omega
          apply hpow
          refine (isPrimePow_nat_iff n).mpr ⟨p, n.factorization p, hp,
            hp.factorization_pos_of_dvd (by omega) hd, ?_⟩
          have h : p^n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
          simpa only [hm1, mul_one] using h
        refine ⟨?_, hco⟩
        by_contra! hsmall
        exact small_cofactor hp hp2 (Nat.not_dvd_ordCompl hp (by omega)) hm hsmall hco
      obtain ⟨p,hp,hfail⟩ := h2 n hmix admissible
      exact (hfail ((cofactor_criterion (by omega)).mp hc p hp)).elim
  · rintro ⟨hp, ho⟩
    by_cases h5 : 5 ≤ n
    · simpa using primePowerCube n 0 hp h5
    have h3 : n = 3 := by interval_cases n <;> norm_num at *
    subst n
    decide

end OMA.R_oeis_a005809_R2
