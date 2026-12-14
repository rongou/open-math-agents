import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2_H1_R1

-- Credit: @FransDevelopment

/-! An endpoint obstruction for the proper-multiple branch of Erdős 388. -/

open Polynomial Finset Filter
open scoped Topology

namespace Erdos388

private noncomputable def linear (i : ℕ) : ℚ[X] := X - C (-(i : ℚ))

private lemma monicFactor {s : Finset ℕ} {f g : ℚ[X]} (hf : f.Monic)
    (h : f * g = ∏ i ∈ s, linear i) :
    ∃ t ⊆ s, f = ∏ i ∈ t, linear i := by
  classical
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    refine ⟨∅, by simp, ?_⟩
    simpa using hf.eq_one_of_isUnit (isUnit_of_dvd_one ⟨g, by simpa using h.symm⟩)
  | @insert i s hi ih =>
    rw [prod_insert hi] at h
    have hm : (linear i).Monic := monic_X_sub_C _
    have hd : linear i ∣ f * g := ⟨_, h⟩
    have hp : Prime (linear i) := prime_X_sub_C _
    rcases hp.dvd_or_dvd hd with hd | hd
    · obtain ⟨f', rfl⟩ := hd
      have hc : f' * g = ∏ j ∈ s, linear j := by
        apply mul_left_cancel₀ hm.ne_zero
        simpa only [mul_assoc] using h
      obtain ⟨t, ht, he⟩ := ih (hm.of_mul_monic_left hf) hc
      exact ⟨insert i t, insert_subset_insert _ ht, by
        rw [prod_insert (fun h => hi (ht h)), he]⟩
    · obtain ⟨g', rfl⟩ := hd
      rw [mul_left_comm] at h
      have hc := mul_left_cancel₀ hm.ne_zero h
      obtain ⟨t, ht, he⟩ := ih hf hc
      exact ⟨t, ht.trans (subset_insert _ _), he⟩

/-- A monic rational divisor of the block taking value ±1 at its last root
has degree at most one. Its only possible linear factor is X + 2. -/
private theorem endpoint {n : ℕ} {f : ℚ[X]} (hf : f.Monic)
    (hd : f ∣ ∏ i ∈ Icc 1 n, linear i)
    (hu : f.eval (-1) = 1 ∨ f.eval (-1) = -1) : f.natDegree ≤ 1 := by
  classical
  obtain ⟨g, hg⟩ := hd
  obtain ⟨t, ht, rfl⟩ := monicFactor hf hg.symm
  have ev : (∏ i ∈ t, linear i).eval (-1) = ∏ i ∈ t, ((i : ℚ) - 1) := by
    simp [linear, eval_prod, sub_eq_add_neg, add_comm]
  rw [ev] at hu
  have hpos (i : ℕ) (hi : i ∈ t) : 1 ≤ (i : ℚ) - 1 := by
    have hmin := (mem_Icc.mp (ht hi)).1
    have hne : i ≠ 1 := by
      rintro rfl
      have hz : (∏ k ∈ t, ((k : ℚ) - 1)) = 0 := prod_eq_zero hi (by norm_num)
      rcases hu with hu | hu <;> linarith
    have : (2 : ℚ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    linarith
  -- Any additional root would make the endpoint product strictly larger than one.
  have hs : t ⊆ {2} := by
    intro i hi
    rw [mem_singleton]
    have hlo := hpos i hi
    suffices (i : ℚ) - 1 ≤ 1 by exact_mod_cast (show (i : ℚ) = 2 by linarith)
    by_contra! h
    have hlt := prod_lt_prod (s := t) (f := fun _ => (1 : ℚ))
      (fun _ _ => zero_lt_one) hpos ⟨i, hi, h⟩
    rw [prod_const_one] at hlt
    rcases hu with hu | hu <;> linarith
  have htcard : t.card ≤ 1 := by simpa using card_le_card hs
  simpa only [linear, natDegree_finsetProd_X_sub_C_eq_card] using htcard

/-- No monic nonlinear rational polynomial can transform a block with at
least two consecutive shifts into another block of consecutive shifts. -/
private theorem noBlockComposition (n j : ℕ) (hn : 1 ≤ n) (hj : 2 ≤ j)
    (q : ℚ[X]) (hm : q.Monic) (hdeg : 2 ≤ q.natDegree) :
    (∏ i ∈ Icc 1 n, (X + C (i : ℚ))) ≠
      ∏ i ∈ Icc 1 j, (q + C (i : ℚ)) := by
  classical
  intro h
  have he : (∏ i ∈ Icc 1 j, (q.eval (-1) + (i : ℚ))) = 0 := by
    have hh := congrArg (Polynomial.eval (-1 : ℚ)) h
    simp only [eval_prod, eval_add, eval_X, eval_C] at hh
    rw [← hh]
    exact prod_eq_zero (mem_Icc.mpr ⟨le_rfl, hn⟩) (by norm_num)
  obtain ⟨a, ha, hzero⟩ := prod_eq_zero_iff.mp he
  obtain ⟨b, hb, hadj⟩ : ∃ b ∈ Icc 1 j,
      q.eval (-1) + (b : ℚ) = 1 ∨ q.eval (-1) + (b : ℚ) = -1 := by
    have hab := mem_Icc.mp ha
    by_cases hlt : a < j
    · exact ⟨a+1, mem_Icc.mpr (by omega), Or.inl (by push_cast; linarith)⟩
    · refine ⟨a-1, mem_Icc.mpr (by omega), Or.inr ?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ a)]
      push_cast
      linarith
  have hm' : (q + C (b : ℚ)).Monic :=
    hm.add_of_left (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hd : q + C (b : ℚ) ∣ ∏ i ∈ Icc 1 n, linear i := by
    simp only [linear, map_neg, sub_neg_eq_add]
    rw [h]
    exact dvd_prod_of_mem _ hb
  have hsmall := endpoint hm' hd (by simpa using hadj)
  rw [natDegree_add_C] at hsmall
  omega


private noncomputable def block (n : ℕ) (q : ℚ[X]) : ℚ[X] :=
  ∏ i ∈ Icc 1 n, (q + C (i : ℚ))

private lemma block_zero (q : ℚ[X]) : block 0 q = 1 := by simp [block]
private lemma block_succ (n : ℕ) (q : ℚ[X]) :
    block (n+1) q = block n q * (q + C (↑(n+1) : ℚ)) := by
  exact prod_Icc_succ_top (by omega) _

private lemma block_monic {q : ℚ[X]} {d : ℕ} (hq : q.IsMonicOfDegree d)
    (hd : 0 < d) (n : ℕ) : (block n q).IsMonicOfDegree (n*d) := by
  induction n with
  | zero => simp [block_zero]
  | succ n ih =>
    rw [block_succ, Nat.succ_mul]
    exact ih.mul (hq.add_right (by simpa only [natDegree_C] using hd))

/-- Divided difference for a block of k+1 factors, defined also at equal arguments. -/
private noncomputable def slope : ℕ → ℚ[X] → ℚ[X] → ℚ[X]
  | 0, _, _ => 1
  | k+1, p, q => block (k+1) p + (q + C (↑(k+2) : ℚ)) * slope k p q

private lemma block_diff (k : ℕ) (p q : ℚ[X]) :
    block (k+1) p - block (k+1) q = (p-q) * slope k p q := by
  induction k with
  | zero => simp [block_succ, block_zero, slope]
  | succ k ih =>
    simp only [block_succ (k+1), slope]
    linear_combination (q + C (↑(k+2) : ℚ)) * ih

private lemma slope_top (k : ℕ) {d : ℕ} (hd : 0 < d) {p q : ℚ[X]}
    (hp : p.IsMonicOfDegree d) (hq : q.IsMonicOfDegree d) :
    (slope k p q).natDegree ≤ k*d ∧ (slope k p q).coeff (k*d) = (k+1 : ℕ) := by
  induction k with
  | zero => simp [slope]
  | succ k ih =>
    have hb := (isMonicOfDegree_iff ..).mp (block_monic hp hd (k+1))
    have hc := (isMonicOfDegree_iff ..).mp (hq.add_right
      (q := C (↑(k+2) : ℚ)) (by simpa only [natDegree_C] using hd))
    have he : (k+1)*d = d + k*d := by rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨natDegree_add_le_of_degree_le hb.1 ?_, ?_⟩
    · rw [he]
      exact natDegree_mul_le.trans (Nat.add_le_add hc.1 ih.1)
    · simp only [slope, coeff_add, hb.2]
      rw [he, coeff_mul_add_eq_of_natDegree_le hc.1 ih.1, hc.2, ih.2]
      push_cast
      ring

/-- Cancel one leading term at a time. The correction has degree less than d. -/
private theorem approximate (k d : ℕ) (hk : 0 < k) (hd : 0 < d) (P : ℚ[X])
    (hP : P.IsMonicOfDegree ((k+1)*d)) :
    ∃ q : ℚ[X], q.IsMonicOfDegree d ∧ (P - block (k+1) q).natDegree < k*d := by
  have descend (m : ℕ) (q : ℚ[X]) (hq : q.IsMonicOfDegree d)
      (hm : (P - block (k+1) q).natDegree = m) (hbound : m < (k+1)*d) :
      ∃ q' : ℚ[X], q'.IsMonicOfDegree d ∧ (P - block (k+1) q').natDegree < k*d := by
    induction m using Nat.strong_induction_on generalizing q with
    | h m ih =>
      by_cases done : m < k*d
      · exact ⟨q,hq,hm.trans_lt done⟩
      have hkm : k*d ≤ m := by omega
      let R := P - block (k+1) q
      let u := monomial (m-k*d) (R.coeff m / (k+1 : ℕ))
      have hu := natDegree_monomial_le (R.coeff m / (k+1 : ℕ)) (m := m-k*d)
      have hq' : (q+u).IsMonicOfDegree d := hq.add_right (hu.trans_lt (by
        rw [Nat.succ_mul] at hbound
        omega))
      have hs := slope_top k hd hq' hq
      let S := slope k (q+u) q
      have he : m-k*d + k*d = m := Nat.sub_add_cancel hkm
      have hprod : (u*S).natDegree ≤ m := by
        rw [← he]
        exact natDegree_mul_le.trans (Nat.add_le_add hu hs.1)
      have hcoeff : (u*S).coeff m = R.coeff m := by
        conv_lhs => rw [← he, coeff_mul_add_eq_of_natDegree_le hu hs.1]
        rw [show u.coeff (m-k*d) = R.coeff m / (k+1 : ℕ) by simp [u]]
        rw [hs.2, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]
      have hnew : P - block (k+1) (q+u) = R - u*S := by
        have h := block_diff k (q+u) q
        simp only [add_sub_cancel_left] at h
        dsimp only [R,S]
        linear_combination -h
      have hle : (R-u*S).natDegree ≤ m :=
        (natDegree_sub_le ..).trans (max_le (le_of_eq hm) hprod)
      have hlt : (R-u*S).natDegree < m := by
        apply lt_of_le_of_ne hle
        intro heq
        have hpos := Nat.mul_pos hk hd
        have hne : R-u*S ≠ 0 := by
          intro hz
          simp [hz] at heq
          omega
        apply (leadingCoeff_ne_zero.mpr hne)
        change (R-u*S).coeff (R-u*S).natDegree = 0
        rw [heq, coeff_sub, hcoeff, sub_self]
      rw [← hnew] at hlt
      exact ih _ hlt (q+u) hq' rfl (hlt.trans hbound)
  apply descend _ (X^d) (isMonicOfDegree_X_pow ℚ d) rfl
  exact hP.natDegree_sub_lt (Nat.mul_ne_zero (by omega) hd.ne') (block_monic (isMonicOfDegree_X_pow ℚ d) hd _)

private def value (j : ℕ) (x : ℚ) := ∏ i ∈ Icc 1 j, (x + (i : ℚ))

private lemma eval_block (j : ℕ) (q : ℚ[X]) (x : ℚ) :
    (block j q).eval x = value j (q.eval x) := by simp [block, value, eval_prod]

private lemma value_nat (j a : ℕ) :
    value j (a : ℚ) = ((∏ i ∈ Icc 1 j, (a+i) : ℕ) : ℚ) := by
  simp [value, Nat.cast_prod]

private lemma value_strict {j : ℕ} (hj : 0 < j) : StrictMonoOn (value j) (Set.Ici 0) := by
  intro x hx y _ hxy
  apply prod_lt_prod_of_nonempty _ _ (nonempty_Icc.mpr hj)
  · intro i hi
    have hi' : (0 : ℚ) < i := by exact_mod_cast (mem_Icc.mp hi).1
    exact add_pos_of_nonneg_of_pos hx hi'
  · intro i _
    linarith

/-- Clear denominators once for the polynomial, independently of its natural argument. -/
private lemma commonDen (q : ℚ[X]) : ∃ D : ℕ, 0 < D ∧
    ∀ a : ℕ, ∃ z : ℤ, q.eval (a : ℚ) * D = z := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,hD,hp⟩ := hp
    obtain ⟨E,hE,hq⟩ := hq
    refine ⟨D*E, Nat.mul_pos hD hE, fun a => ?_⟩
    obtain ⟨z,hz⟩ := hp a
    obtain ⟨w,hw⟩ := hq a
    refine ⟨z*E+w*D, ?_⟩
    push_cast
    rw [eval_add]
    linear_combination (E : ℚ) * hz + (D : ℚ) * hw
  | monomial n c =>
    refine ⟨c.den, c.den_pos, fun a => ⟨c.num*(a:ℤ)^n, ?_⟩⟩
    have hc := (div_eq_iff (by exact_mod_cast c.den_ne_zero : (c.den : ℚ) ≠ 0)).mp c.num_div_den
    rw [eval_monomial]
    push_cast
    linear_combination -(a : ℚ)^n * hc

private lemma dominates (k d : ℕ) (hk : 0 < k) (hd : 0 < d) {p q : ℚ[X]}
    (hp : p.IsMonicOfDegree d) (hq : q.IsMonicOfDegree d) (R : ℚ[X])
    (hr : R.natDegree < k*d) {c : ℚ} (hc : 0 < c) :
    ∀ᶠ x : ℚ in atTop, R.eval x < c * (slope k p q).eval x := by
  let T := C c * slope k p q
  have hs := slope_top k hd hp hq
  have hcoeff : (slope k p q).coeff (k*d) ≠ 0 := hs.2 ▸ (by positivity)
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hs.1 hcoeff
  have ht : T.natDegree = k*d := by simpa only [T, natDegree_C_mul hc.ne'] using hdeg
  have hlt : R.natDegree < T.natDegree := ht ▸ hr
  have hlc : 0 < (T-R).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)]
    simp only [T, leadingCoeff_mul, leadingCoeff_C]
    apply mul_pos hc
    rw [leadingCoeff, hdeg, hs.2]
    positivity
  have hpos : 0 < (T-R).degree := natDegree_pos_iff_degree_pos.mp (by
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, ht]
    exact Nat.mul_pos hk hd)
  filter_upwards [((T-R).tendsto_atTop_of_leadingCoeff_nonneg hpos hlc.le).eventually_gt_atTop 0] with x hx
  simpa only [eval_sub, T, eval_mul, eval_C, sub_pos] using hx

private theorem fixed_finite (k d : ℕ) (hk : 0 < k) (hd : 2 ≤ d) :
    {p : ℕ × ℕ | value ((k+1)*d) p.1 = value (k+1) p.2}.Finite := by
  let n := (k+1)*d
  let P := block n X
  have hd0 : 0 < d := by omega
  have hn : 0 < n := Nat.mul_pos (by omega) hd0
  have hP : P.IsMonicOfDegree n := by simpa [P] using block_monic (isMonicOfDegree_X ℚ) (by decide) n
  obtain ⟨q,hq,hr⟩ := approximate k d hk hd0 P hP
  let R := P - block (k+1) q
  have hr0 : R ≠ 0 := sub_ne_zero.mpr (noBlockComposition n (k+1) hn (by omega)
    q hq.monic (hq.natDegree_eq ▸ hd))
  obtain ⟨D,hD,hden⟩ := commonDen q
  let e : ℚ := 1 / (D:ℚ)
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have he : 0 < e := one_div_pos.mpr hD'
  have plus := hq.add_right (q := C e) (by simpa only [natDegree_C] using hd0)
  have minus := hq.sub (q := C e) (by simpa only [natDegree_C] using hd0)
  have upper := dominates k d hk hd0 plus hq R hr he
  have lower := dominates k d hk hd0 hq minus (-R) (by simpa using hr) he
  have hqpos : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (hq.natDegree_eq ▸ hd0)
  have hlim := q.tendsto_atTop_of_leadingCoeff_nonneg hqpos (hq.leadingCoeff_eq ▸ zero_le_one)
  have hev : ∀ᶠ x : ℚ in atTop,
      e < q.eval x ∧ value (k+1) (q.eval x - e) < P.eval x ∧
      P.eval x < value (k+1) (q.eval x + e) ∧ R.eval x ≠ 0 := by
    filter_upwards [hlim.eventually_gt_atTop e, upper, lower, R.eventually_atTop_not_isRoot hr0]
      with x hx hu hl hnr
    have hplus := congrArg (Polynomial.eval x) (block_diff k (q+C e) q)
    have hminus := congrArg (Polynomial.eval x) (block_diff k q (q-C e))
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_block] at hplus hminus
    simp only [eval_neg, R, eval_sub, eval_block] at hu hl
    refine ⟨hx, ?_, ?_, hnr⟩
    · linarith only [hl, hminus]
    · linarith only [hu, hplus]
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev :
    ∀ᶠ a : ℕ in atTop, _)
  have mono := value_strict (j := k+1) (by omega)
  have small (a b : ℕ) (hab : value n a = value (k+1) b) : a < N := by
    by_contra! ha
    obtain ⟨hx,hlo,hhi,hnr⟩ := hN a ha
    have hv : P.eval (a:ℚ) = value (k+1) b := by simpa [P, eval_block] using hab
    rw [hv] at hlo hhi
    have hb : (0 : ℚ) ≤ b := by positivity
    have hlow : q.eval (a:ℚ) - e < b := by
      by_contra! h
      exact (mono.monotoneOn hb (sub_nonneg.mpr hx.le) h).not_gt hlo
    have hhigh : (b : ℚ) < q.eval (a:ℚ) + e := by
      by_contra! h
      exact (mono.monotoneOn (by change 0 ≤ q.eval (a:ℚ) + e; linarith) hb h).not_gt hhi
    obtain ⟨z,hz⟩ := hden a
    have hone : e * D = 1 := div_mul_cancel₀ _ hD'.ne'
    have l := mul_lt_mul_of_pos_right hlow hD'
    have u := mul_lt_mul_of_pos_right hhigh hD'
    rw [sub_mul, hz, hone] at l
    rw [add_mul, hz, hone] at u
    have l' : z - 1 < (b:ℤ) * D := by exact_mod_cast l
    have u' : (b:ℤ) * D < z + 1 := by exact_mod_cast u
    have eq : (b:ℤ)*D = z := by omega
    have hbe : (b:ℚ) = q.eval (a:ℚ) := by
      apply mul_right_cancel₀ hD'.ne'
      rw [hz]
      exact_mod_cast eq
    apply hnr
    simp only [R, eval_sub, eval_block, hv, ← hbe, sub_self]
  apply Set.Finite.of_injOn (f := Prod.fst) (t := Set.Iio N) _ _ (Set.finite_Iio N)
  · exact fun p hp => small p.1 p.2 hp
  · intro p hp v hv heq
    apply Prod.ext heq
    have heqv : value (k+1) p.2 = value (k+1) v.2 := hp.symm.trans ((congrArg (fun a : ℕ => value n a) heq).trans hv)
    exact_mod_cast mono.injOn (by change (0:ℚ) ≤ p.2; positivity)
      (by change (0:ℚ) ≤ v.2; positivity) heqv

end Erdos388

-- The formal catalogue restricts the set further to disjoint blocks.
theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R2_H1_R1.H2 := by
  intro n j _ hj hdvd hdouble
  obtain ⟨d, rfl⟩ := hdvd
  have hd : 2 ≤ d := Nat.le_of_mul_le_mul_right (by rwa [Nat.mul_comm d]) (by omega : 0 < j)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  apply (Erdos388.fixed_finite k d (by omega) hd).subset
  intro p hp
  simp only [Set.mem_setOf_eq, Erdos388.value_nat]
  exact_mod_cast hp.2
