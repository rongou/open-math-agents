import OMAStatements.S_mo_109906

open Set Finset Polynomial OMA.S_mo_109906
namespace OMA.Lag
noncomputable abbrev N (n : ℕ) : ℝ := (n:ℝ)+1
noncomputable abbrev y (n : ℕ) := (L n).eval
noncomputable abbrev z (n : ℕ) := (L n).derivative.eval
noncomputable abbrev zz (n : ℕ) := (L n).derivative.derivative.eval
lemma N_ge {n : ℕ} (hn : 1 ≤ n) : 2 ≤ N n := by exact_mod_cast Nat.succ_le_succ hn
noncomputable def A (n k : ℕ) : ℝ := (-1 : ℝ)^k * ((n+1).choose (k+1) : ℝ) / (k.factorial : ℝ)
@[simp] lemma A_zero (n : ℕ) : A n 0 = N n := by simp [A]
lemma A_rec (n k : ℕ) : ((k:ℝ)+1)*((k:ℝ)+2)*A n (k+1) = ((k:ℝ)-n)*A n k := by
  by_cases h : k ≤ n
  · have hc : ((n+1).choose (k+1+1) : ℝ) * (k+1+1 : ℕ) = ((n+1).choose (k+1) : ℝ) * (n+1-(k+1) : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq (n+1) (k+1)
    push_cast at hc
    rw [Nat.cast_sub (by omega : k ≤ n)] at hc
    unfold A
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [show (k.factorial : ℝ) ≠ 0 by positivity, show (k:ℝ)+1 ≠ 0 by positivity]
    linear_combination -hc
  · have h1 : (n+1).choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (n+1).choose (k+1+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [A,h1,h2]
lemma coeff_L (n k : ℕ) : (L n).coeff k = A n k := by
  classical
  unfold L
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  change (∑ i ∈ range (n+1), if i = k then A n i else 0) = A n k
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have hz : (n+1).choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at h; omega)
    simp [A,hz]
lemma ode (n : ℕ) (x : ℝ) : x*zz n x+(2-x)*z n x+(n:ℝ)*y n x=0 := by
  let p := L n
  have h : p.derivative.derivative * X + (C 2 - X)*p.derivative + C (n:ℝ)*p = 0 := by
    ext k
    cases k with
    | zero =>
      simp [sub_mul, mul_comm X, coeff_derivative, p, coeff_L]
      have h0 := A_rec n 0
      norm_num at h0
      linear_combination h0
    | succ k =>
      simp [sub_mul, mul_comm X, coeff_derivative, p, coeff_L]
      have h1 := A_rec n (k+1)
      push_cast at h1 ⊢
      linear_combination h1
  simpa [p, mul_comm x] using congrArg (eval x) h
lemma A_step (n k : ℕ) : ((k:ℝ)+1)*|A n (k+1)| ≤ (N n/2)*|A n k| := by
  by_cases hk : k ≤ n
  · have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
    have h := congrArg abs (A_rec n k)
    simp only [abs_mul, abs_of_pos (show 0 < (k:ℝ)+1 by positivity), abs_of_pos (show 0 < (k:ℝ)+2 by positivity), abs_of_nonpos (sub_nonpos.mpr hk')] at h
    have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg (A n (k+1)))
    have h2 := mul_nonneg (show 0 ≤ (k:ℝ)*((k:ℝ)+1) by positivity) (abs_nonneg (A n (k+1)))
    have h3 := mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (abs_nonneg (A n k))
    nlinarith
  · have hz : (n+1).choose (k+1+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [A, hz]
    positivity
lemma A_bd (n k : ℕ) : |A n k| ≤ N n*(N n/2)^k := by
  induction k with
  | zero => simp [abs_of_nonneg (show 0 ≤ N n by positivity)]
  | succ k ih =>
    rw [pow_succ]
    have h := A_step n k
    have h' := mul_le_mul_of_nonneg_left ih (show 0 ≤ N n/2 by positivity)
    have h'' := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg (A n (k+1)))
    nlinarith
lemma eval_L (n : ℕ) (x : ℝ) : y n x = ∑ i ∈ range (n+1), A n i*x^i := by
  unfold y L
  simp [A, Polynomial.eval_finsetSum]
lemma nonpos_not_root (n : ℕ) {x : ℝ} (hx : x ≤ 0) : 0 < y n x := by
  rw [eval_L, sum_range_succ']
  simp only [pow_zero, A_zero, mul_one]
  have hh : 0 ≤ ∑ i ∈ range n, A n (i+1)*x^(i+1) := by
    apply sum_nonneg
    intro i hi
    unfold A
    calc
      _ = (-x)^(i+1) * ((n+1).choose (i+1+1) : ℝ) / ((i+1).factorial : ℝ) := by rw [← neg_one_mul x, mul_pow]; ring
      _ ≥ 0 := by have := neg_nonneg.mpr hx; positivity
  have : 0 < N n := by positivity
  linarith
noncomputable def s (n : ℕ) := 1/(2*N n)
lemma spos (n : ℕ) : 0 < s n := by unfold s; positivity
lemma sN (n : ℕ) : N n*s n = 1/2 := by unfold s; field_simp
lemma sle {n : ℕ} (hn : 1 ≤ n) : s n ≤ 1/4 := by
  unfold s
  apply (div_le_iff₀ (by positivity)).2
  linarith [N_ge hn]
lemma quarter (m : ℕ) : (∑ i ∈ range m, (1/4:ℝ)^i) ≤ 4/3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ, pow_zero, ← sum_mul]
    linarith
lemma small_eval (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxx : x ≤ s n) : N n/2 ≤ y n x := by
  have hN : 0 < N n := by positivity
  have hNx : N n/2*x ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left hxx hN.le
    linarith only [h, sN n]
  have he (k : ℕ) : |A n k*x^k| ≤ N n*(1/4:ℝ)^k := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
    calc
      _ ≤ (N n*(N n/2)^k)*x^k := mul_le_mul_of_nonneg_right (A_bd n k) (pow_nonneg hx _)
      _ = N n*(N n/2*x)^k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNx _) hN.le
  rw [eval_L, sum_range_succ']
  simp only [pow_zero, A_zero, mul_one]
  have hu := mul_le_mul_of_nonneg_left (quarter n) hN.le
  have hab : |∑ i ∈ range n, A n (i+1)*x^(i+1)| ≤ N n/3 := by
    calc
      _ ≤ _ := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range n, N n*(1/4:ℝ)^(i+1) := sum_le_sum fun i _ => he (i+1)
      _ ≤ _ := by
        simp only [pow_succ, ← mul_assoc, ← sum_mul, ← mul_sum]
        linarith only [hu]
  linarith only [(abs_le.mp hab).1,hN]
lemma dy (n : ℕ) (x : ℝ) : HasDerivAt (y n) (z n x) x := (L n).hasDerivAt x
lemma dz (n : ℕ) (x : ℝ) : HasDerivAt (z n) (zz n x) x := (L n).derivative.hasDerivAt x
lemma root_range {n : ℕ} {r : ℝ} (hr : y n r = 0) : s n ≤ r := by
  have hp : 0 < r := by
    by_contra! hp
    exact (nonpos_not_root n hp).ne' hr
  by_contra! h
  have hh := small_eval n hp.le h.le
  rw [hr] at hh
  have : 0 < N n := by positivity
  linarith
lemma inc_of (f D : ℝ → ℝ) {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (D x) x)
    (hn : ∀ x ∈ Icc a b, 0 ≤ D x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have h := interior_subset hx
    rw [(hd x h).deriv]
    exact hn x h
lemma dec_of (f D : ℝ → ℝ) {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (D x) x)
    (hn : ∀ x ∈ Icc a b, D x ≤ 0) : AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have h := interior_subset hx
    rw [(hd x h).deriv]
    exact hn x h

noncomputable def B (n : ℕ) (x : ℝ) := x*z n x+(3/4-x/2)*y n x
noncomputable def V (n : ℕ) (x : ℝ) := N n*x-x^2/4-3/16
noncomputable def E (n : ℕ) (x : ℝ) := Real.sqrt x*(B n x^2+V n x*y n x^2)
noncomputable def T (x : ℝ) := -(x/4)+3/(16*x)
lemma dE (n : ℕ) (x : ℝ) (hx : 0 < x) : HasDerivAt (E n) (E n x + Real.sqrt x*T x*y n x^2) x := by
  have ho := ode n x
  have hi := hasDerivAt_id x
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have hsq := Real.sq_sqrt hx.le
  have hs' : HasDerivAt Real.sqrt (Real.sqrt x/(2*x)) x := by
    convert hs using 1 <;> try rfl
    field_simp [hx.ne', (Real.sqrt_pos.2 hx).ne']
    nlinarith
  have hb : HasDerivAt (B n) ((x/2-1/4)*z n x-(N n-1/2)*y n x) x := by
    convert (hi.mul (dz n x)).add (((hasDerivAt_const x (3/4:ℝ)).sub (hi.div_const 2)).mul (dy n x)) using 1 <;> try rfl
    simp only [id_eq, Pi.sub_apply]
    linear_combination -ho
  have hv : HasDerivAt (V n) (N n-x/2) x := by
    convert (((hasDerivAt_const x (N n)).mul hi).sub ((hi.pow 2).div_const 4)).sub (hasDerivAt_const x (3/16:ℝ)) using 1 <;> try rfl
    simp only [id_eq]
    ring
  convert hs'.mul ((hb.pow 2).add (hv.mul ((dy n x).pow 2))) using 1 <;> try rfl
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, E, T, B, V]
  field_simp [hx.ne']
  ring
lemma energy_inc {n : ℕ} (hn : 1 ≤ n) : MonotoneOn (E n) (Icc (s n) 3) := by
  apply inc_of (E n) (fun x => E n x + Real.sqrt x * T x * y n x^2)
  · exact fun x hx => dE n x ((spos n).trans_le hx.1)
  · intro x hx
    have hp := (spos n).trans_le hx.1
    have h1 : 1/2 ≤ N n*x := sN n ▸ mul_le_mul_of_nonneg_left hx.1 (by positivity)
    have h2 : x ≤ 3 := hx.2
    have hv : 0 ≤ V n x + T x := by
      have ha := mul_nonneg hp.le (sub_nonneg.mpr h2)
      have hb := mul_nonneg hp.le (sub_nonneg.mpr (N_ge hn))
      have hc : 0 ≤ 3/(16*x) := by positivity
      unfold V T
      linarith only [h1, ha, hb, hc]
    calc
      _ ≤ Real.sqrt x*(B n x^2+(V n x+T x)*y n x^2) := by positivity
      _ = _ := by unfold E; ring

noncomputable def H (n : ℕ) (x : ℝ) := z n x^2-2/x*y n x*z n x+(N n/x-3/x^2)*y n x^2
noncomputable def J (n : ℕ) (x : ℝ) := z n x^2+(n:ℝ)/x*y n x^2
lemma dquot (x : ℝ) (hx : 0 < x) (c : ℝ) : HasDerivAt (fun t : ℝ => c / t) (-c/x^2) x := by
  convert (hasDerivAt_const x c).div (hasDerivAt_id x) hx.ne' using 1 <;> try rfl
  simp [id, neg_div]
lemma zz_eq (n : ℕ) (x : ℝ) (hx : 0 < x) : zz n x = ((x-2)*z n x-(n:ℝ)*y n x)/x := by
  apply (eq_div_iff hx.ne').2
  linear_combination ode n x
lemma dH (n : ℕ) (x : ℝ) (hx : 0 < x) : HasDerivAt (H n) ((2-6/x)*z n x^2 + ((N n-2)/x^2+6/x^3)*y n x^2) x := by
  have hi := hasDerivAt_id x
  have h3 : HasDerivAt (fun t : ℝ => 3/t^2) (-6/x^3) x := by
    convert (hasDerivAt_const x (3:ℝ)).div (hi.pow 2) (pow_ne_zero 2 hx.ne') using 1 <;> try rfl
    simp only [id_eq, Pi.pow_apply]
    field_simp [hx.ne'] <;> ring
  convert (((dz n x).pow 2).sub (((dquot x hx 2).mul (dy n x)).mul (dz n x))).add ((((dquot x hx (N n))).sub h3).mul ((dy n x).pow 2)) using 1 <;> try rfl
  rw [zz_eq n x hx]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp [hx.ne']
  ring
lemma dJ (n : ℕ) (x : ℝ) (hx : 0 < x) : HasDerivAt (J n) ((2-4/x)*z n x^2 - (n:ℝ)/x^2*y n x^2) x := by
  convert ((dz n x).pow 2).add ((dquot x hx (n:ℝ)).mul ((dy n x).pow 2)) using 1 <;> try rfl
  rw [zz_eq n x hx]
  simp only [Pi.pow_apply]
  field_simp [hx.ne']
  ring
lemma H_inc {n : ℕ} (hn : 1 ≤ n) {r : ℝ} : MonotoneOn (H n) (Icc 3 r) := by
  apply inc_of (H n) (fun x => (2-6/x)*z n x^2 + ((N n-2)/x^2+6/x^3)*y n x^2)
  · exact fun x hx => dH n x (lt_of_lt_of_le (by norm_num) hx.1)
  · intro x hx
    have hp : 0 < x := by linarith [hx.1]
    have h1 : 0 ≤ 2-6/x := sub_nonneg.mpr ((div_le_iff₀ hp).2 (by linarith [hx.1]))
    have h2 : 0 ≤ N n-2 := sub_nonneg.mpr (N_ge hn)
    positivity
lemma J_dec (n : ℕ) {a : ℝ} (ha : 0 < a) : AntitoneOn (J n) (Icc a 2) := by
  apply dec_of (J n) (fun x => (2-4/x)*z n x^2 - (n:ℝ)/x^2*y n x^2)
  · exact fun x hx => dJ n x (ha.trans_le hx.1)
  · intro x hx
    have hp := ha.trans_le hx.1
    have h : (2:ℝ) ≤ 4/x := (le_div_iff₀ hp).2 (by linarith [hx.2])
    exact sub_nonpos_of_le ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)).trans (by positivity))
lemma E_H {n : ℕ} (hn : 1 ≤ n) : E n 3 ≤ 36*H n 3 := by
  have hs : Real.sqrt 3 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  let Y := y n 3
  let Z := z n 3
  change Real.sqrt 3*(B n 3^2+V n 3*Y^2) ≤ _
  have hV : 0 ≤ V n 3 := by unfold V; nlinarith [N_ge hn]
  have hJ : 0 ≤ B n 3^2+V n 3*Y^2 := by positivity
  refine (mul_le_mul_of_nonneg_right hs hJ).trans ?_
  have hh := mul_nonneg (sub_nonneg.mpr (N_ge hn)) (sq_nonneg Y)
  have hsq := sq_nonneg (3*(Z-Y/3)-Y/4)
  change 2*(B n 3^2+V n 3*Y^2) ≤ 36*(Z^2-2/3*Y*Z+(N n/3-3/3^2)*Y^2)
  have hB : B n 3 = 3*Z-3/4*Y := by unfold B; change 3*Z+(3/4-3/2)*Y = _; ring
  rw [hB]
  unfold V
  nlinarith only [hh, hsq, sq_nonneg Y]
lemma seed {n : ℕ} (hn : 1 ≤ n) : N n*Real.sqrt (N n)/32 ≤ E n (s n) := by
  have hp := spos n
  have hs := sle hn
  have hN : 0 < N n := by positivity
  have hy := small_eval n hp.le le_rfl
  have hV : 1/4 ≤ V n (s n) := by unfold V; nlinarith [sN n, mul_nonneg hp.le (sub_nonneg.mpr hs)]
  have hsq : Real.sqrt (s n)*Real.sqrt (N n) = Real.sqrt (1/2) := by
    rw [← Real.sqrt_mul hp.le, mul_comm, sN n]
  have hsq1 : 1/2 ≤ Real.sqrt (1/2) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2), Real.sqrt_nonneg (1/2)]
  have heq : (Real.sqrt (s n)*Real.sqrt (N n))*(N n*Real.sqrt (N n)) = Real.sqrt (s n)*N n^2 := by
    calc
      _ = Real.sqrt (s n)*N n*(Real.sqrt (N n))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hN.le]; ring
  have hLo := mul_le_mul_of_nonneg_right hsq1 (show 0 ≤ N n*Real.sqrt (N n) by positivity)
  rw [← hsq, heq] at hLo
  have hyL : (N n/2)^2 ≤ y n (s n)^2 := pow_le_pow_left₀ (by positivity) hy 2
  have hj : N n^2/16 ≤ B n (s n)^2+V n (s n)*y n (s n)^2 := by
    nlinarith only [mul_le_mul hV hyL (sq_nonneg _) (by linarith : 0 ≤ V n (s n)), sq_nonneg (B n (s n))]
  have h := mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg (s n))
  unfold E
  linarith only [h, hLo]
lemma Eroot (n : ℕ) (r : ℝ) (hr : y n r = 0) : E n r = Real.sqrt r*r^2*z n r^2 := by
  simp [E, B, hr, mul_pow, mul_assoc]
lemma lower {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : y n r = 0) : N n*Real.sqrt (N n)/1152 ≤ z n r^2 := by
  have hrs := root_range hr
  have hp := (spos n).trans_le hrs
  have hseed := seed hn
  have hs3 : s n ≤ 3 := (sle hn).trans (by norm_num)
  have he := energy_inc hn
  by_cases h : r ≤ 3
  · have h1 := he ⟨le_rfl, hs3⟩ ⟨hrs, h⟩ hrs
    have hs2 : Real.sqrt r ≤ 2 := (Real.sqrt_le_sqrt h).trans (by norm_num [Real.sqrt_le_iff])
    have hh9 : r^2 ≤ 9 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]
    have h2 : Real.sqrt r*r^2 ≤ 18 := by
      have hh := mul_le_mul hs2 hh9 (sq_nonneg r) (by norm_num : (0:ℝ) ≤ 2)
      norm_num at hh
      exact hh
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (z n r))
    rw [Eroot n r hr] at h1
    nlinarith only [hseed, h1, h3, sq_nonneg (z n r)]
  · have h3 := le_of_not_ge h
    have h1 := he ⟨le_rfl, hs3⟩ ⟨hs3, le_rfl⟩ hs3
    have h2 := H_inc hn (r := r) ⟨le_rfl,h3⟩ ⟨h3, le_rfl⟩ h3
    have h2' : H n 3 ≤ z n r^2 := h2.trans_eq (by simp [H, hr])
    linarith only [hseed, h1, E_H hn, h2']
end OMA.Lag

open OMA.Lag

theorem OMA.solution : type_of% @OMA.S_mo_109906.main := by
  have hk : 0 < K := by unfold K; positivity
  have hk' : K ≤ 1/1152 := by
    have h3 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hsq : (Real.exp (-1)/2)^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hh := mul_le_mul h3 hsq (sq_nonneg _) (zero_le_one (α := ℝ))
    unfold K
    apply (div_le_iff₀ (by norm_num)).2
    norm_num at hh ⊢
    linarith
  refine ⟨hk, fun n hn => ⟨?_, ?_, ?_⟩⟩
  · intro r hr
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (show 0 ≤ N n by positivity)) (Real.sqrt_nonneg (N n))
    exact (by linarith only [h, lower hn r hr] : K * N n * Real.sqrt (N n) ≤ z n r^2)
  · intro a c ha hac hc hya hyc
    have h := J_dec n ha ⟨le_rfl, hac.trans hc⟩ ⟨hac, hc⟩ hac
    have hh : z n c^2 ≤ z n a^2 := by simpa [J, hya, hyc] using h
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simpa only [sq_abs] using hh
  · intro a c ha hac hya hyc
    have h := H_inc hn (r := c) ⟨ha, hac⟩ ⟨ha.trans hac, le_rfl⟩ hac
    have hh : z n a^2 ≤ z n c^2 := by simpa [H, hya, hyc] using h
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simpa only [sq_abs] using hh
