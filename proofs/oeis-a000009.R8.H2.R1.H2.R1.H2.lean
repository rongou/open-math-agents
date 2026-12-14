import OMAReductions.R_oeis_a000009_R8_H2_R1_H2_R1

/-!
For the signed congruence in betaww's reduction of Sun's partition question,
we compare the unsigned and signed Euler products modulo four. The linear
correction counts divisors. Its odd coefficients are the positive squares.
At each allowed prime, the quadratic form x²+24y² is anisotropic modulo
that prime. Its representations therefore descend bijectively.

This proof uses classical mathematics. A related theta identity is equation
(3) of Merca, Ramanujan-type congruences modulo 4 for partitions into
distinct parts, https://doi.org/10.2478/auom-2022-0040.
The divisor-parity argument follows Solitude1312's project proof of A376114.
The target formulation and prime dilation are due to betaww.
Credit: @PythonProgrammer77
-/

open Filter Finset PowerSeries PowerSeries.WithPiTopology Topology
open scoped PowerSeries

namespace StrictPartitionSearch

noncomputable def lambert (d : ℕ) : (ZMod 4)⟦X⟧ :=
  PowerSeries.mk fun n => if 0 < n ∧ d ∣ n then 1 else 0

theorem lambert_factor (d : ℕ) (hd : 0 < d) :
    (1-X^d)*lambert d = X^d := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow]
  simp only [lambert, coeff_mk]
  rcases lt_trichotomy n d with h|rfl|h
  · have hn : ¬(0<n ∧ d∣n) := fun hh => h.not_ge (Nat.le_of_dvd hh.1 hh.2)
    simp [hn, h.not_ge, h.ne]
  · simp [hd]
  · have he : d ∣ n-d ↔ d ∣ n := by rw [Nat.dvd_sub_self_right]; simp [h.not_ge]
    simp [h.le, h.ne', Nat.zero_lt_of_lt h, Nat.sub_pos_of_lt h, he]

theorem variable_factor (d : ℕ) (hd : 0 < d) :
    (1-X^d)*(1+2*lambert d) = 1+X^d := by
  linear_combination 2 * lambert_factor d hd

theorem two_square_zero (a b : (ZMod 4)⟦X⟧) :
    (1+2*a)*(1+2*b) = 1+2*(a+b) := by
  have h : (4 : (ZMod 4)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C (R := ZMod 4)) (show (4 : ZMod 4) = 0 by decide)
  linear_combination (a*b) * h

theorem finite_factors (m : ℕ) :
    (∏ i ∈ range m, (1+X^(i+1) : (ZMod 4)⟦X⟧)) =
    (∏ i ∈ range m, (1-X^(i+1) : (ZMod 4)⟦X⟧)) *
    (1+2*(∑ i ∈ range m,lambert (i+1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ, ih, ←variable_factor (m+1) (by omega),
      ←two_square_zero]
    ring

theorem finite_lambert_coeff (n m : ℕ) (hm : n ≤ m) :
    (coeff n) (∑ i ∈ range m,lambert (i+1)) = (n.divisors.card : ZMod 4) := by
  classical
  rw [map_sum]
  simp only [lambert, coeff_mk, sum_boole]
  suffices hh : ((range m).filter fun i => 0 < n ∧ i+1 ∣ n).map
      ⟨(·+1), fun _ _ e => Nat.add_right_cancel e⟩ = n.divisors by
    rw [← hh, card_map]
  ext d
  simp only [Finset.mem_map, mem_filter, mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨i,⟨_,hn,hdiv⟩,rfl⟩
    exact ⟨hdiv,hn.ne'⟩
  · rintro ⟨hdiv,hn⟩
    have d0 := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hn)
    have dn := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
    refine ⟨d-1,⟨by omega,by omega,?_⟩,by change d-1+1=d; omega⟩
    rwa [Nat.sub_add_cancel (by omega : 1≤d)]

theorem q_mod_four_series :
    (PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ZMod 4))) =
    pentagonalSeries (ZMod 4) * (1+2*PowerSeries.mk (fun n => (n.divisors.card : ZMod 4))) := by
  let : TopologicalSpace (ZMod 4) := ⊥
  let : DiscreteTopology (ZMod 4) := ⟨rfl⟩
  have qlim := (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 4)
    (by decide : 0<2)).tendsto_prod_nat
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.mul_zero, pow_zero,
    Nat.mul_one, Nat.Partition.countRestricted_two] at qlim
  have elim := (hasProd_one_sub_X_pow (ZMod 4)).tendsto_prod_nat
  have dlim : Tendsto (fun m => ∑ i ∈ range m,lambert (i+1)) atTop
    (𝓝 (PowerSeries.mk (fun n => (n.divisors.card : ZMod 4)))) := by
    apply (tendsto_iff_coeff_tendsto _ _ _ _).mpr
    intro n
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro m hm
    simpa only [coeff_mk] using finite_lambert_coeff n m hm
  refine tendsto_nhds_unique qlim ?_
  exact (elim.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul dlim))).congr'
    (Eventually.of_forall fun m => (finite_factors m).symm)

end StrictPartitionSearch

namespace StrictPartitionSearch

theorem pent_discriminant (k : ℤ) :
    24 * (pentagonal k : ℤ) + 1 = (6*k-1)^2 := by
  nlinarith only [two_mul_natCast_pentagonal k]

theorem dilation_diff (h k j : ℤ) :
    (pentagonal ((6*h+1)*k-h) : ℤ) - pentagonal ((6*h+1)*j-h) =
      (6*h+1)^2 * ((pentagonal k : ℤ)-pentagonal j) := by
  have step (t : ℤ) : 6*((6*h+1)*t-h)-1 = (6*h+1)*(6*t-1) := by ring
  have a := pent_discriminant ((6*h+1)*k-h)
  have b := pent_discriminant ((6*h+1)*j-h)
  rw [step, mul_pow] at a b
  rw [← pent_discriminant] at a b
  linarith only [a,b]

theorem symbol_neg_six (p : ℕ) (hp : p.Prime)
    (hc : p % 24 ∈ ([13,17,19,23] : List ℕ)) : jacobiSym (-6) p = -1 := by
  have h2 : p ≠ 2 := by rintro rfl; norm_num at hc
  have hj := jacobiSym.mod_right (-6) (hp.odd_of_ne_two h2)
  change jacobiSym (-6) p = jacobiSym (-6) (p%24) at hj
  rw [hj]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h|h|h|h <;> rw [h] <;> norm_num

theorem descend_square (h k j : ℤ) (s : ℕ) (hp : (6*h+1).natAbs.Prime)
    (hc : (6*h+1).natAbs % 24 ∈ ([13,17,19,23] : List ℕ))
    (he : pentagonal ((6*h+1)*k-h) = pentagonal j + s^2) :
    ∃ t : ℕ, s = (6*h+1).natAbs*t ∧ ∃ i : ℤ, pentagonal k = pentagonal i+t^2 := by
  let d := 6*h+1
  let p := d.natAbs
  have hd0 : d ≠ 0 := by dsimp [d]; omega
  have hp0 : p ≠ 2 := by change d.natAbs ≠ 2; intro h'; rw [show 6*h+1 = d from rfl,h'] at hc; norm_num at hc
  let : Fact p.Prime := ⟨hp⟩
  have hm : (p : ℤ) ∣ d := Int.natAbs_dvd.mpr (dvd_refl _)
  have hdvd : (p : ℤ) ∣ (6*j-1)^2 - (-6)*(2*(s:ℤ))^2 := by
    have hbase := pent_discriminant (d*k-h)
    have hj := pent_discriminant j
    have hz : (pentagonal (d*k-h) : ℤ) = (pentagonal j : ℤ)+(s:ℤ)^2 := by exact_mod_cast he
    have hw : 6*(d*k-h)-1=d*(6*k-1) := by dsimp [d]; ring
    rw [hw,mul_pow] at hbase
    have eqn : (6*j-1)^2 - (-6)*(2*(s:ℤ))^2 = d^2*(6*k-1)^2 := by
      linear_combination hbase - hj - 24*hz
    rw [eqn]
    exact dvd_mul_of_dvd_left (dvd_pow hm (by decide : 2 ≠ 0)) _
  have both := jacobiSym.prime_dvd_of_eq_neg_one (symbol_neg_six p hp hc) hdvd
  have dsj : d ∣ 6*j-1 := by
    apply Int.natAbs_dvd.mp
    exact both.1
  obtain ⟨w, hw⟩ := dsj
  have hs2 : p ∣ 2*s := by exact_mod_cast both.2
  obtain ⟨t,ht⟩ := (hp.dvd_mul.mp hs2).resolve_left (fun bad => hp0 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp bad))
  refine ⟨t,ht,j-h*w,?_⟩
  have hj' : d*(j-h*w)-h=j := by
    dsimp [d] at hw ⊢
    linear_combination h * hw
  have hx := dilation_diff h k (j-h*w)
  change (pentagonal (d*k-h) : ℤ) - pentagonal (d*(j-h*w)-h) =
    d^2 * ((pentagonal k : ℤ)-pentagonal (j-h*w)) at hx
  rw [hj'] at hx
  have hz : (pentagonal (d*k-h) : ℤ) = (pentagonal j : ℤ)+(s:ℤ)^2 := by exact_mod_cast he
  have ht' : (s:ℤ) = (p:ℤ)*t := by exact_mod_cast ht
  have hpow : (p:ℤ)^2=d^2 := Int.natAbs_pow_two d
  rw [ht',mul_pow,hpow] at hz
  have cancel : d^2 * (t:ℤ)^2 = d^2 * ((pentagonal k : ℤ)-pentagonal (j-h*w)) := by linarith only [hx,hz]
  have out := mul_left_cancel₀ (pow_ne_zero 2 hd0) cancel
  exact_mod_cast (show (pentagonal k : ℤ) = pentagonal (j-h*w)+(t:ℤ)^2 by linarith only [out])

noncomputable def squareMarks (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n.sqrt).filter (fun s => ∃ j : ℤ, n = pentagonal j+s^2)

theorem marks_mem {n s : ℕ} : s ∈ squareMarks n ↔ 0 < s ∧ ∃ j : ℤ, n = pentagonal j+s^2 := by
  classical
  simp only [squareMarks,Finset.mem_filter,Finset.mem_Icc,Nat.le_sqrt']
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hs,j,hj⟩
    exact ⟨⟨hs,by omega⟩,j,hj⟩

theorem marks_card_dilate (h k : ℤ) (hp : (6*h+1).natAbs.Prime)
    (hc : (6*h+1).natAbs % 24 ∈ ([13,17,19,23] : List ℕ)) :
    (squareMarks (pentagonal ((6*h+1)*k-h))).card = (squareMarks (pentagonal k)).card := by
  let d := 6*h+1
  have hp0 : 0 < d.natAbs := hp.pos
  let f : ℕ ↪ ℕ := ⟨(d.natAbs*·), fun _ _ e => Nat.eq_of_mul_eq_mul_left hp0 e⟩
  suffices eqs : squareMarks (pentagonal (d*k-h)) = (squareMarks (pentagonal k)).map f by
    rw [eqs, Finset.card_map]
  ext s
  rw [marks_mem,Finset.mem_map]
  constructor
  · rintro ⟨hs,j,hj⟩
    obtain ⟨t,ht,i,hi⟩ := descend_square h k j s hp hc hj
    refine ⟨t,marks_mem.mpr ⟨?_,i,hi⟩,ht.symm⟩
    by_contra! hh
    simp_all
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨ht0,j,hj⟩ := marks_mem.mp ht
    refine ⟨Nat.mul_pos hp0 ht0,(d*j-h),?_⟩
    have H := dilation_diff h k j
    change (pentagonal (d*k-h) : ℤ)-pentagonal (d*j-h) =
      d^2*((pentagonal k : ℤ)-pentagonal j) at H
    have J : (pentagonal k : ℤ) = pentagonal j+(t:ℤ)^2 := by exact_mod_cast hj
    have Z : (pentagonal (d*k-h) : ℤ) = pentagonal (d*j-h)+((d.natAbs:ℤ)*t)^2 := by
      rw [mul_pow,Int.natAbs_pow_two]
      rw [J,add_sub_cancel_left] at H
      linarith only [H]
    exact_mod_cast Z

end StrictPartitionSearch
open Filter Finset PowerSeries PowerSeries.WithPiTopology Topology
open scoped PowerSeries Classical

namespace StrictPartitionSearch

/-- The divisor parity test also appears in the project proof for OEIS A376114
by Solitude1312. We apply it over ZMod 4 to the Lambert series coefficients. -/
private theorem divisor_parity {n : ℕ} (hn : n ≠ 0) : Odd n.divisors.card ↔ IsSquare n := by
  have prodOdd (s : Finset ℕ) (f : ℕ → ℕ) :
      Odd (∏ p ∈ s, f p) ↔ ∀ p ∈ s, Odd (f p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, Nat.odd_mul, ih]
  rw [Nat.card_divisors hn, prodOdd]
  constructor
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p^(n.factorization p/2), ?_⟩
    rw [← pow_two, ← Finset.prod_pow]
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul]
        have hh := Nat.odd_iff.mp (h p hp)
        congr 1
        omega
  · rintro ⟨x,rfl⟩ p _
    have hx : x ≠ 0 := by aesop
    rw [Nat.factorization_mul hx hx, Finsupp.add_apply]
    exact ⟨x.factorization p,by omega⟩

theorem two_divisors (d : ℕ) :
    2*(d.divisors.card : ZMod 4) = if 0<d ∧ IsSquare d then 2 else 0 := by
  classical
  by_cases hd : d=0
  · subst d; simp
  by_cases hs : IsSquare d
  · simp only [Nat.pos_of_ne_zero hd, hs, and_self, if_true]
    obtain ⟨k,hk⟩ := (divisor_parity hd).mpr hs
    rw [hk]
    push_cast
    have four : (4 : ZMod 4) = 0 := by decide
    linear_combination (k : ZMod 4) * four
  · simp only [hs, and_false, if_false]
    have he : Even d.divisors.card := by
      rcases Nat.even_or_odd d.divisors.card with h|h
      · exact h
      · exact (hs ((divisor_parity hd).mp h)).elim
    obtain ⟨k,hk⟩ := he
    rw [hk]
    push_cast
    have four : (4 : ZMod 4) = 0 := by decide
    linear_combination (k : ZMod 4) * four

theorem signed_euler_twice (n : ℕ) :
    2*(coeff n) (pentagonalSeries (ZMod 4)) =
      if n ∈ Set.range pentagonal then 2 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨j,rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal]
    by_cases hj : Even j
    · rw [Int.negOnePow_even _ hj]; norm_num
    · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp hj)]; decide
  · rw [coeff_pentagonalSeries_eq_zero _ h, mul_zero]

theorem mark_image (n : ℕ) :
    (squareMarks n).image (fun s => s^2) =
      (Finset.range (n+1)).filter (fun d => 0<d ∧ IsSquare d ∧ n-d ∈ Set.range pentagonal) := by
  classical
  ext d
  rw [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨hs,j,hj⟩ := marks_mem.mp hs
    exact ⟨by omega, by positivity, ⟨s,pow_two _⟩, j, by omega⟩
  · rintro ⟨hd,hd0,⟨s,hs⟩,j,hj⟩
    have eqs : d=s^2 := by simpa only [pow_two] using hs
    refine ⟨s,marks_mem.mpr ⟨?_,j,by omega⟩,eqs.symm⟩
    by_contra! hh
    simp_all

theorem q_mod_four_coeff (n : ℕ) :
    ((Nat.Partition.distincts n).card : ZMod 4) =
      (coeff n) (pentagonalSeries (ZMod 4))+2*((squareMarks n).card : ZMod 4) := by
  classical
  let E := pentagonalSeries (ZMod 4)
  let D := PowerSeries.mk (fun d : ℕ => (d.divisors.card : ZMod 4))
  have h := congrArg (coeff (R := ZMod 4) n) q_mod_four_series
  change _ = (coeff n) (E*(1+2*D)) at h
  have rwprod : E*(1+2*D) = E + C (2 : ZMod 4)*(D*E) := by
    rw [map_ofNat]; ring
  rw [rwprod,map_add,coeff_C_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (coeff a) D * (coeff b) E) n,
      Finset.mul_sum] at h
  have term (d : ℕ) : 2*((coeff d) D*(coeff (n-d)) E) =
      if 0<d ∧ IsSquare d ∧ n-d ∈ Set.range pentagonal then 2 else 0 := by
    rw [← mul_assoc]
    simp only [D,coeff_mk,two_divisors]
    by_cases hz : 0<d ∧ IsSquare d
    · rw [if_pos hz,signed_euler_twice]
      simp [hz.1,hz.2]
    · rw [if_neg hz,zero_mul,if_neg (by tauto)]
  simp_rw [term] at h
  have hf : ((Finset.range (n+1)).filter (fun d => 0<d ∧ IsSquare d ∧ n-d ∈ Set.range pentagonal)).card =
      (squareMarks n).card := by
    rw [←mark_image]
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    dsimp at hab
    nlinarith
  rw [←Finset.sum_filter,Finset.sum_const, nsmul_eq_mul, hf, mul_comm] at h
  simpa only [E,coeff_mk] using h

end StrictPartitionSearch

open StrictPartitionSearch in
theorem OMA.solution : OMA.R_oeis_a000009_R8_H2_R1_H2_R1.H2 := by
  classical
  intro h k hc
  change ((Nat.Partition.distincts (pentagonal ((6*h+1)*k-h))).card : ZMod 4) =
    ((Int.negOnePow (h+k) : ℤ) : ZMod 4)+2*((squareMarks (pentagonal k)).card : ZMod 4)
  rw [q_mod_four_coeff, coeff_pentagonalSeries_pentagonal]
  have parity : ((6*h+1)*k-h).negOnePow = (h+k).negOnePow := by
    apply (Int.negOnePow_eq_iff _ _).mpr
    exact ⟨3*h*k-h,by ring⟩
  rw [parity]
  rcases hc with rfl | ⟨hp,hc⟩
  · simp
  · rw [marks_card_dilate h k hp hc]
