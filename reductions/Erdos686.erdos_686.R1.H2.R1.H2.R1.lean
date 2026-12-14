import OMAReductions.R_Erdos686_erdos_686_R1_H2_R1
import Mathlib

/-! Bounds at fixed positive even length for the remaining square quotients.

For a monic polynomial of degree `2*r`, cancel the leading terms of a
square after clearing denominators: `D² P = Q² + R` with `deg R < r`.
A ratio `P(m) = a² P(n)` with large lower endpoint forces the integer
`Q(m) - a Q(n)` to have absolute value below one. This gives
`R(m) = a² R(n)` as well. If the lower endpoints were unbounded, the
leading terms of `Q` and `R` would force incompatible growth rates.
Here `R ≠ 0` because the consecutive-product polynomial has a simple root.

See Erdős and Straus, *On Products of Consecutive Integers* (1977), for
the fixed-ratio finiteness problem.
-/

namespace OMA.R_Erdos686_erdos_686_R1_H2_R1_H2_R1

open Polynomial Filter Finset
open scoped Topology BigOperators

private theorem drop_lead {p : ℤ[X]} (hd : 0 < p.natDegree) :
    (p - C p.leadingCoeff * X ^ p.natDegree).natDegree < p.natDegree := by
  rw [C_mul_X_pow_eq_monomial, self_sub_monomial_natDegree_leadingCoeff]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact h
  · simpa [h] using hd

private theorem square_part {P : ℤ[X]} {r : ℕ} (hr : 0 < r)
    (hp : P.Monic) (hP : P.natDegree = 2*r) :
    ∃ (D : ℤ) (Q : ℤ[X]), 0 < D ∧ Q.natDegree = r ∧ Q.leadingCoeff = D ∧
      (C (D^2)*P - Q^2).natDegree < r := by
  have helper : ∀ s : ℕ, ∀ (D : ℤ) (Q : ℤ[X]), 0 < D → Q.natDegree = r →
      Q.leadingCoeff = D → (C (D^2)*P-Q^2).natDegree = s → s < 2*r →
      ∃ (D : ℤ) (Q : ℤ[X]), 0 < D ∧ Q.natDegree = r ∧ Q.leadingCoeff = D ∧
        (C (D^2)*P-Q^2).natDegree < r := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro D Q hD hQ hL hS hs
      by_cases hsr : s < r
      · exact ⟨D,Q,hD,hQ,hL,hS ▸ hsr⟩
      let R := C (D^2)*P-Q^2
      let t := s-r
      let c := R.leadingCoeff
      let D' : ℤ := 2*D^2
      let Q' := C (2*D)*Q + C c * X^t
      have ht : t < r := by dsimp [t]; omega
      have ht' : r+t=s := by dsimp [t]; omega
      have hD' : 0 < D' := by dsimp [D']; positivity
      have hD2 : (2*D : ℤ) ≠ 0 := by positivity
      have hbase : (C (2*D)*Q).natDegree = r := by rw [natDegree_C_mul hD2,hQ]
      have hsmall : (C c*X^t).natDegree < r := (natDegree_C_mul_X_pow_le c t).trans_lt ht
      have hlt : (C c*X^t).natDegree < (C (2*D)*Q).natDegree := by rw [hbase]; exact hsmall
      have hq' : Q'.natDegree = r := (natDegree_add_eq_left_of_natDegree_lt hlt).trans hbase
      have hbase0 : C (2*D)*Q ≠ 0 := by
        intro h0
        rw [h0,natDegree_zero] at hbase
        omega
      have hld : (C c*X^t).degree < (C (2*D)*Q).degree := by
        rw [degree_eq_natDegree hbase0]
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hlt)
      have hl' : Q'.leadingCoeff = D' := by
        unfold Q'
        rw [add_comm, leadingCoeff_add_of_degree_lt hld,
          leadingCoeff_mul,leadingCoeff_C,hL]
        dsimp [D']
        ring
      have hdropR : (R-C c*X^s).natDegree < s := by
        have hR : R.natDegree = s := hS
        simpa [c,hR] using drop_lead (p:=R) (by omega)
      have hdropQ : (Q-C D*X^r).natDegree < r := by
        simpa [hQ,hL] using drop_lead (p:=Q) (by omega)
      have hx : X^s = (X : ℤ[X])^r * X^t := by rw [← pow_add,ht']
      have hex : C (D'^2)*P-Q'^2 =
          C (4*D^2)*(R-C c*X^s) - C (4*D*c)*(Q-C D*X^r)*X^t -
            C (c^2)*X^(2*t) := by
        rw [hx,pow_mul]
        dsimp [D',Q',R]
        simp only [map_mul,map_pow,map_ofNat]
        ring
      have hdeg : (C (D'^2)*P-Q'^2).natDegree < s := by
        rw [hex]
        apply (natDegree_sub_le _ _).trans_lt
        apply max_lt
        · apply (natDegree_sub_le _ _).trans_lt
          apply max_lt
          · exact (natDegree_C_mul_le ..).trans_lt hdropR
          · apply (natDegree_mul_le (p:=C (4*D*c)*(Q-C D*X^r)) (q:=X^t)).trans_lt
            have h := (natDegree_C_mul_le (4*D*c) (Q-C D*X^r)).trans_lt hdropQ
            rw [natDegree_X_pow]
            omega
        · exact (natDegree_C_mul_X_pow_le ..).trans_lt (by omega)
      exact ih _ hdeg D' Q' hD' hq' hl' rfl (hdeg.trans hs)
  have he : (C ((1:ℤ)^2)*P-(X^r)^2).natDegree < 2*r := by
    have := drop_lead (p:=P) (by omega)
    rw [hP,hp.leadingCoeff] at this
    simpa [mul_comm 2 r,pow_mul] using this
  exact helper _ 1 (X^r) (by norm_num) (by simp) (by simp) rfl he


private noncomputable abbrev realPoly (P : ℤ[X]) : ℝ[X] := P.map (Int.castRingHom ℝ)

private theorem realPoly_ne_zero {P : ℤ[X]} (h : P ≠ 0) : realPoly P ≠ 0 :=
  (Polynomial.map_ne_zero_iff (Int.cast_injective : Function.Injective (Int.castRingHom ℝ))).mpr h

private theorem eval_realPoly_nat (P : ℤ[X]) (n : ℕ) :
    (realPoly P).eval (n : ℝ) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  simpa only [show ((Int.castRingHom ℝ) : ℤ → ℝ) = Int.cast by rfl, Int.cast_natCast] using
    (Polynomial.eval_map_apply (p:=P) (Int.castRingHom ℝ) (n:ℤ))

private theorem norm_limit (P : ℤ[X]) (hP : P ≠ 0) :
    Tendsto (fun x : ℝ => (realPoly P).eval x / x ^ P.natDegree) atTop
      (𝓝 (P.leadingCoeff : ℝ)) := by
  let Q : ℝ[X] := X ^ P.natDegree
  have hd : (realPoly P).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)) P
  have hn : realPoly P ≠ 0 := realPoly_ne_zero hP
  have hdeg : (realPoly P).degree = Q.degree := by
    rw [degree_eq_natDegree hn, hd]
    simp [Q]
  have hlead : (realPoly P).leadingCoeff = (P.leadingCoeff : ℝ) :=
    leadingCoeff_map_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)) P
  simpa [Q,hlead] using div_tendsto_atTop_leadingCoeff_div_of_degree_eq (realPoly P) Q hdeg

private theorem lower_order (P : ℤ[X]) (r : ℕ) (h : P.natDegree < r) :
    Tendsto (fun x : ℝ => (realPoly P).eval x / x ^ r) atTop (𝓝 0) := by
  have hd : (realPoly P).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)) P
  have he : (realPoly P).degree < (X ^ r : ℝ[X]).degree := by
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (hd ▸ h))
  simpa using div_tendsto_atTop_zero_of_degree_lt (realPoly P) (X ^ r) he

private theorem ratio_limit (P : ℤ[X]) (hP : P ≠ 0) (b : ℤ)
    (u v : ℕ → ℕ) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (he : ∀ j, P.eval (u j : ℤ) = b * P.eval (v j : ℤ)) :
    Tendsto (fun j => (((u j : ℕ) : ℝ) / v j) ^ P.natDegree) atTop (𝓝 (b : ℝ)) := by
  have hu' : Tendsto (fun j => (u j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hu
  have hv' : Tendsto (fun j => (v j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hv
  have hl := norm_limit P hP
  have hn : (P.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hP
  have hr := ((hl.comp hv').const_mul (b:ℝ)).div (hl.comp hu') hn
  rw [mul_div_cancel_right₀ _ hn] at hr
  apply hr.congr'
  have hf : ∀ᶠ j in atTop, ¬ (realPoly P).IsRoot (u j : ℝ) :=
    hu'.eventually (eventually_atTop_not_isRoot (realPoly P)
      (realPoly_ne_zero hP))
  filter_upwards [hu'.eventually_gt_atTop 0, hv'.eventually_gt_atTop 0, hf] with j h1 h2 h3
  have h3' : (realPoly P).eval (u j : ℝ) ≠ 0 := h3
  have hrel : (realPoly P).eval (u j : ℝ) = (b : ℝ) * (realPoly P).eval (v j : ℝ) := by
    have hc := congrArg (fun z : ℤ => (z:ℝ)) (he j)
    push_cast at hc
    simpa only [eval_realPoly_nat] using hc
  change (b : ℝ) * ((realPoly P).eval (v j : ℝ) / (v j : ℝ)^P.natDegree) /
     ((realPoly P).eval (u j : ℝ) / (u j : ℝ)^P.natDegree) =
      ((u j : ℝ)/(v j : ℝ))^P.natDegree
  rw [div_pow]
  field_simp [h1.ne',h2.ne',h3']
  rw [hrel]

private theorem lattice_trap {P Q : ℤ[X]} {D : ℤ} {r : ℕ} (hD : 0 < D)
    (hQ : Q.natDegree = r) (hL : Q.leadingCoeff = D)
    (hR : (C (D^2)*P-Q^2).natDegree < r) {b : ℤ} (hb : 2 ≤ b) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ m ≥ n, P.eval (m : ℤ) = b^2 * P.eval (n : ℤ) →
      Q.eval (m : ℤ) = b * Q.eval (n : ℤ) := by
  let R := C (D^2)*P-Q^2
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hQne : Q ≠ 0 := fun h => by rw [h,leadingCoeff_zero] at hL; omega
  have hql : Tendsto (fun x : ℝ => (realPoly Q).eval x / x^r) atTop (𝓝 (D:ℝ)) := by
    simpa only [hQ,hL] using norm_limit Q hQne
  let eps : ℝ := D/(2*((b : ℝ)^2+1))
  have hep : 0 < eps := by dsimp [eps]; positivity
  have hqa := hql.eventually_const_lt (show (D:ℝ)/2 < D by linarith)
  have hra : ∀ᶠ x in atTop, |(realPoly R).eval x / x^r| < eps :=
    ((lower_order R r hR).abs).eventually_lt_const (by simpa using hep)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hqa.and (hra.and (eventually_gt_atTop (0 : ℝ))))
  obtain ⟨B,hB⟩ := exists_nat_ge T
  refine ⟨B,fun n hn m hm hh => ?_⟩
  have htreal : T ≤ (n:ℝ) := hB.trans (by exact_mod_cast hn)
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨qn,rn,pn⟩ := hT _ htreal
  obtain ⟨qm,rm,pm⟩ := hT _ (htreal.trans hnm)
  change (D:ℝ)/2 < (realPoly Q).eval (n:ℝ)/(n:ℝ)^r at qn
  change (D:ℝ)/2 < (realPoly Q).eval (m:ℝ)/(m:ℝ)^r at qm
  rw [lt_div_iff₀ (pow_pos pn _)] at qn
  rw [lt_div_iff₀ (pow_pos pm _)] at qm
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^r), div_lt_iff₀ (pow_pos pn _)] at rn
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^r), div_lt_iff₀ (pow_pos pm _)] at rm
  have rn' : |(realPoly R).eval (n:ℝ)| < eps*(m:ℝ)^r :=
    rn.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn.le hnm _) hep.le)
  have h0 : 0 < (realPoly Q).eval (n:ℝ) := (by positivity : (0:ℝ)<(D:ℝ)/2*(n:ℝ)^r).trans qn
  have hnorm : (b:ℝ)^2*eps*(m:ℝ)^r + eps*(m:ℝ)^r = (D:ℝ)/2*(m:ℝ)^r := by
    dsimp [eps]
    field_simp
  have hquot : (realPoly P).eval (m:ℝ) = (b:ℝ)^2*(realPoly P).eval (n:ℝ) := by
    have he := congrArg (fun z : ℤ => (z:ℝ)) hh
    push_cast at he
    simpa only [eval_realPoly_nat] using he
  have hid : (realPoly R).eval (m:ℝ) = (b:ℝ)^2* (realPoly R).eval (n:ℝ) -
        ((realPoly Q).eval (m:ℝ) - (b:ℝ)*(realPoly Q).eval (n:ℝ)) *
        ((realPoly Q).eval (m:ℝ) + (b:ℝ)*(realPoly Q).eval (n:ℝ)) := by
    have he (x : ℝ) : (realPoly R).eval x = (D:ℝ)^2*(realPoly P).eval x - (realPoly Q).eval x ^ 2 := by
      simp [realPoly,R]
    rw [he,he,hquot]
    ring
  have hsum : (D:ℝ)/2*(m:ℝ)^r <
      (realPoly Q).eval (m:ℝ) + (b:ℝ)*(realPoly Q).eval (n:ℝ) :=
    qm.trans_le (le_add_of_nonneg_right (by positivity))
  have hnum : |(b:ℝ)^2*(realPoly R).eval (n:ℝ) - (realPoly R).eval (m:ℝ)| <
      (D:ℝ)/2*(m:ℝ)^r := by
    calc
      _ ≤ |(b:ℝ)^2*(realPoly R).eval (n:ℝ)| + |(realPoly R).eval (m:ℝ)| := abs_sub _ _
      _ < (b:ℝ)^2*eps*(m:ℝ)^r + eps*(m:ℝ)^r := by
        rw [abs_mul,abs_pow,abs_of_nonneg (by linarith : (0:ℝ) ≤ b),mul_assoc]
        exact add_lt_add (mul_lt_mul_of_pos_left rn' (by positivity)) rm
      _ = _ := hnorm
  have hlattice : |(realPoly Q).eval (m:ℝ) - (b:ℝ)*(realPoly Q).eval (n:ℝ)| < 1 := by
    have heq : (b:ℝ)^2*(realPoly R).eval (n:ℝ) - (realPoly R).eval (m:ℝ) =
        ((realPoly Q).eval (m:ℝ) - (b:ℝ)*(realPoly Q).eval (n:ℝ)) *
        ((realPoly Q).eval (m:ℝ) + (b:ℝ)*(realPoly Q).eval (n:ℝ)) := by linarith only [hid]
    have hpos : 0 < (realPoly Q).eval (m:ℝ) +
        (b:ℝ)*(realPoly Q).eval (n:ℝ) := (by positivity : 0 < (D:ℝ)/2*(m:ℝ)^r).trans hsum
    rw [heq,abs_mul,abs_of_pos hpos] at hnum
    exact (mul_lt_mul_iff_right₀ hpos).mp (by simpa only [one_mul,mul_one,mul_comm] using hnum.trans hsum)
  have hi : |Q.eval (m:ℤ)-b*Q.eval (n:ℤ)| < (1:ℤ) := by
    exact_mod_cast (show |((Q.eval (m:ℤ) : ℤ):ℝ) - (b:ℝ)*((Q.eval (n:ℤ):ℤ):ℝ)| < 1 by
      simpa only [eval_realPoly_nat] using hlattice)
  have ⟨hlo,hhi⟩ := abs_lt.mp hi
  omega

private theorem finite_square_ratio_poly (P : ℤ[X]) (r : ℕ) (hr : 0 < r)
    (hp : P.Monic) (hP : P.natDegree = 2*r)
    (nonsq : ∀ (D : ℤ), 0 < D → ∀ Q : ℤ[X], C (D^2)*P ≠ Q^2)
    (b : ℤ) (hb : 2 ≤ b) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ m ≥ n, P.eval (m : ℤ) ≠ b^2 * P.eval (n : ℤ) := by
  obtain ⟨D,Q,hD,hQ,hL,horder⟩ := square_part hr hp hP
  let R := C (D^2)*P-Q^2
  have hRn : R ≠ 0 := sub_ne_zero.mpr (nonsq D hD Q)
  have hQn : Q ≠ 0 := fun h => by rw [h,leadingCoeff_zero] at hL; omega
  obtain ⟨B,htrap⟩ := lattice_trap (P:=P) (Q:=Q) hD hQ hL horder hb
  by_contra! h
  have hs : ∀ j : ℕ, ∃ n ≥ B+j, ∃ m ≥ n, P.eval (m:ℤ)=b^2*P.eval (n:ℤ) := fun j => h (B+j)
  choose v hv u hu he using hs
  have hvt : Tendsto v atTop atTop :=
    tendsto_atTop_atTop.2 fun N => ⟨N, fun j hj => by have := hv j; omega⟩
  have hut : Tendsto u atTop atTop :=
    tendsto_atTop_atTop.2 fun N => ⟨N, fun j hj => by have := hv j; have := hu j; omega⟩
  have hq (j : ℕ) : Q.eval (u j : ℤ) = b * Q.eval (v j : ℤ) :=
    htrap _ (by have := hv j; omega) _ (hu j) (he j)
  have heR (j : ℕ) : R.eval (u j : ℤ) = b^2 * R.eval (v j : ℤ) := by
    simp only [R,eval_sub,eval_mul,eval_C,eval_pow,he j,hq j]
    ring
  have hT1 := (ratio_limit Q hQn b u v hut hvt hq).pow R.natDegree
  have hT2 := (ratio_limit R hRn (b^2) u v hut hvt heR).pow r
  simp only [hQ,← pow_mul,Int.cast_pow] at hT1 hT2
  rw [Nat.mul_comm R.natDegree r] at hT2
  have heq := tendsto_nhds_unique hT1 hT2
  have hc : (1:ℝ) < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlt : (b:ℝ)^R.natDegree < (b:ℝ)^(2*r) :=
    pow_lt_pow_right₀ hc (by have h : R.natDegree < r := horder; omega)
  rw [heq] at hlt
  exact lt_irrefl _ hlt

open scoped BigOperators

private noncomputable def blockPoly (k : ℕ) : ℤ[X] :=
  ∏ i ∈ Icc 1 k, (X + C (i : ℤ))

private theorem blockPoly_monic (k : ℕ) : (blockPoly k).Monic := by
  unfold blockPoly
  exact monic_prod_of_monic _ _ fun i _ => monic_X_add_C _

private theorem blockPoly_degree (k : ℕ) : (blockPoly k).natDegree = k := by
  unfold blockPoly
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp_rw [natDegree_X_add_C]
  simp

private theorem blockPoly_eval (k n : ℕ) :
    (blockPoly k).eval (n:ℤ) = ((∏ i ∈ Icc 1 k, (n + i) : ℕ):ℤ) := by
  simp [blockPoly,eval_prod]

private theorem blockPoly_not_square {k : ℕ} (hk : 0 < k) (D : ℤ) (hD : 0 < D)
    (Q : ℤ[X]) : C (D^2)*blockPoly k ≠ Q^2 := by
  have hp : (blockPoly k) = (X+C (1:ℤ)) * ∏ i ∈ Icc 2 k, (X+C (i:ℤ)) := by
    unfold blockPoly
    have hh : Icc 1 k = insert 1 (Icc 2 k) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hh, prod_insert (by simp)]
    norm_num
  let G : ℤ[X] := ∏ i ∈ Icc 2 k, (X+C (i:ℤ))
  change blockPoly k = (X+C (1:ℤ))*G at hp
  have hG : 0 < G.eval (-1) := by
    simp only [G,eval_prod,eval_add,eval_X,eval_C]
    exact Finset.prod_pos fun i hi => by
      have h := (mem_Icc.mp hi).1
      omega
  intro hh
  have ha := congrArg (Polynomial.eval (-1)) hh
  rw [hp] at ha
  simp only [eval_mul,eval_C,eval_add,eval_X,neg_add_cancel,zero_mul,mul_zero,eval_pow] at ha
  have hQ : Q.eval (-1) = 0 := by nlinarith
  have hd := congrArg (fun P : ℤ[X] => P.derivative.eval (-1)) hh
  rw [hp] at hd
  simp [Polynomial.derivative_mul,Polynomial.derivative_pow,hQ] at hd
  have hpos : 0 < D^2 * G.eval (-1) := by positivity
  rcases hd with hd | hd <;> omega

/-- At each fixed positive even length, a fixed square ratio has no solutions with
unbounded lower endpoint. This does not bound the possible block lengths. -/
theorem finite_even_square_ratio (r a : ℕ) (hr : 0 < r) (ha : 2 ≤ a) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ m ≥ n,
      ((a^2 : ℕ):ℚ) ≠ ((∏ i ∈ Icc 1 (2*r), (m+i) : ℕ):ℚ) /
          ((∏ i ∈ Icc 1 (2*r), (n+i) : ℕ):ℚ) := by
  obtain ⟨B,hB⟩ := finite_square_ratio_poly (blockPoly (2*r)) r hr
    (blockPoly_monic _) (blockPoly_degree _) (blockPoly_not_square (by omega)) (a:ℤ)
    (by exact_mod_cast ha)
  refine ⟨B,fun n hn m hm he => hB n hn m hm ?_⟩
  have hn0 : (0 : ℚ) < ((∏ i ∈ Icc 1 (2*r), (n+i) : ℕ):ℚ) := by
    have hpos : 0 < (∏ i ∈ Icc 1 (2*r), (n+i) : ℕ) := by
      exact Finset.prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega
    exact_mod_cast hpos
  have h := (eq_div_iff hn0.ne').mp he
  rw [blockPoly_eval,blockPoly_eval]
  exact_mod_cast h.symm

private def SquareRatio (k a n m : ℕ) : Prop :=
  ((a ^ 2 : ℕ) : ℚ) = ((∏ i ∈ Icc 1 k, (m + i) : ℕ) : ℚ) /
    ((∏ i ∈ Icc 1 k, (n + i) : ℕ) : ℚ)

private def ValidCutoff (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ r a : ℕ, 0 < r → 2 ≤ a → ∀ n ≥ B r a, ∀ m ≥ n, ¬ SquareRatio (2*r) a n m

/-- At each positive even length and each fixed square quotient,
all solutions have bounded lower endpoint. -/
def H1 : Prop := ∃ B, ValidCutoff B

/-- The uniform even-length cutoff, proved without fixing the length. -/
theorem even_cutoffs : H1 := by
  have hex : ∀ r a : ℕ, ∃ B : ℕ, ∀ (_ : 0 < r) (_ : 2 ≤ a),
      ∀ n ≥ B, ∀ m ≥ n, ¬ SquareRatio (2*r) a n m := by
    intro r a
    by_cases hr : 0 < r
    · by_cases ha : 2 ≤ a
      · obtain ⟨B,hB⟩ := finite_even_square_ratio r a hr ha
        exact ⟨B,fun _ _ => hB⟩
      · exact ⟨0,fun _ h => (ha h).elim⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  choose B hB using hex
  exact ⟨B,hB⟩

/-- The remaining squares need a longer representation. At an odd length
there is no cutoff imposed; at an even length only lower endpoints below the
corresponding cutoff need to be considered. -/
def H2 : Prop :=
  ∀ B, ValidCutoff B → ∀ a : ℕ, 2 ≤ a → a ≠ 3 → (∀ s : ℕ, a ≠ 4*s+6) →
    (∀ n < a, ∀ j < a,
      ((fun z : ℤ × ℤ => (2 * (2 * (n : ℤ) + 3) * z.1 - z.2, z.1))^[j] (1, 0)).1 ≠ a) →
    ∃ k ≥ 3, ∃ n m : ℕ, n + k ≤ m ∧ SquareRatio k a n m ∧
      (∀ r : ℕ, k = 2*r → n < B r a)

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_R1_H2_R1.H2 := by
  rintro ⟨B,hB⟩ h a ha h3 h6 hPell
  obtain ⟨k,hk,n,m,hm,he,_⟩ := h B hB a ha h3 h6 hPell
  exact ⟨k,hk,n,m,hm,he⟩

/-- The cutoff condition loses no witnesses. -/
theorem bounded_witness_iff : H2 ↔ OMA.R_Erdos686_erdos_686_R1_H2_R1.H2 := by
  refine ⟨main even_cutoffs, ?_⟩
  intro h B hB a ha h3 h6 hPell
  obtain ⟨k,hk,n,m,hm,he⟩ := h a ha h3 h6 hPell
  refine ⟨k,hk,n,m,hm,he,?_⟩
  intro r hr
  subst k
  by_contra! hBn
  exact hB r a (by omega) ha n hBn m (by omega) he

end OMA.R_Erdos686_erdos_686_R1_H2_R1_H2_R1
