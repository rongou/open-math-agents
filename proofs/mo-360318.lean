import OMAStatements.S_mo_360318

open Filter Topology

namespace OMA.S_mo_360318

def covForm {R : Type} [Ring R] (a b d x y : R) : R := a*x^2 + 2*b*x*y + d*y^2

def covBracket (S Q : ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ x y, Q x y / r ≤ S x y ∧ S x y ≤ r * Q x y

lemma covForm_bounds (a k x y : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hk' : k ≤ 1) :
    a*(1-k)*(x^2+y^2) ≤ covForm a (k*a) a x y ∧
      covForm a (k*a) a x y ≤ 2*a*(x^2+y^2) := by
  constructor
  · unfold covForm
    nlinarith only [mul_nonneg (mul_nonneg ha.le hk) (sq_nonneg (x+y))]
  · unfold covForm
    nlinarith only [mul_nonneg (mul_nonneg ha.le hk) (sq_nonneg (x-y)),
      mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hk')) (add_nonneg (sq_nonneg x) (sq_nonneg y))]

lemma covForm_step (a b d c p z x y : ℝ) :
    covForm (c^2*a - 2*p*c*b + p^2*d + z) (c*a-p*b) a x y =
      covForm a b d (c*x+y) (-p*x) + z*x^2 := by
  unfold covForm
  ring

lemma mixed_bound (c x y : ℝ) :
    x^2+y^2 ≤ (3+2*c^2)*(x^2+(c*x+y)^2) := by
  have h : y^2 ≤ 2*(c*x+y)^2 + 2*c^2*x^2 := by
    nlinarith only [sq_nonneg (2*c*x+y)]
  nlinarith only [h, mul_nonneg (sq_nonneg c) (sq_nonneg (c*x+y)),
    sq_nonneg x, sq_nonneg (c*x+y)]

lemma gap_gain (U D : ℕ → ℝ → ℝ → ℝ) (c p κ s : ℝ)
    (hκ : 0 < κ)
    (hUN : ∀ n x y, 0 ≤ U n x y) (hDN : ∀ n x y, 0 ≤ D n x y)
    (hU : ∀ n x y, U n (c*x+y) (-p*x) + κ * D n 1 0 * x^2 ≤ U (n+1) x y)
    (hD : ∀ n x y, D n (c*x+y) (-p*x) + κ * U n 1 0 * x^2 ≤ D (n+1) x y)
    (hsum : ∀ n, U n 1 0 + D n 1 0 = s) :
    ∀ x y, let δ := min κ (c^2) * κ^2 * s
      δ * (x^2+(c*x+y)^2) ≤ U 4 x y ∧ δ * (x^2+(c*x+y)^2) ≤ D 4 x y := by
  have hlow (F G : ℕ → ℝ → ℝ → ℝ)
      (hFN : ∀ n x y, 0 ≤ F n x y) (hGN : ∀ n x y, 0 ≤ G n x y)
      (hF : ∀ n x y, F n (c*x+y) (-p*x) + κ * G n 1 0 * x^2 ≤ F (n+1) x y)
      (hG : ∀ n x y, G n (c*x+y) (-p*x) + κ * F n 1 0 * x^2 ≤ G (n+1) x y)
      (hFG : ∀ n, F n 1 0 + G n 1 0 = s) (n : ℕ) :
      min κ (c^2) * κ * s ≤ F (n+2) 1 0 := by
    have hn1 : κ * F n 1 0 ≤ G (n+1) 1 0 := by
      have h := hG n 1 0
      norm_num at h
      linarith only [h, hGN n c (-p)]
    have hn2 : κ * G n 1 0 * c^2 ≤ F (n+1) c (-p) :=
      le_trans (le_add_of_nonneg_left (hFN n _ _)) (hF n c (-p))
    have h := hF (n+1) 1 0
    norm_num at h
    have h1 := mul_le_mul_of_nonneg_right (min_le_left κ (c^2))
      (mul_nonneg hκ.le (hFN n 1 0))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right κ (c^2))
      (mul_nonneg hκ.le (hGN n 1 0))
    have h3 := mul_le_mul_of_nonneg_left hn1 hκ.le
    rw [← hFG n]
    nlinarith only [h, h1, h2, h3, hn2]
  have hfinish (F G : ℕ → ℝ → ℝ → ℝ)
      (hFN : ∀ n x y, 0 ≤ F n x y)
      (hF : ∀ n x y, F n (c*x+y) (-p*x) + κ * G n 1 0 * x^2 ≤ F (n+1) x y)
      (h2 : min κ (c^2) * κ * s ≤ G 2 1 0)
      (h3 : min κ (c^2) * κ * s ≤ G 3 1 0) (x y : ℝ) :
      min κ (c^2) * κ^2 * s * (x^2+(c*x+y)^2) ≤ F 4 x y := by
    have h4 := hF 3 x y
    have h5 := hF 2 (c*x+y) (-p*x)
    have h6 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hκ.le (sq_nonneg (c*x+y)))
    have h7 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hκ.le (sq_nonneg x))
    nlinarith only [h4, h5, h6, h7, hFN 2 (c*(c*x+y)+ -p*x) (-p*(c*x+y))]
  intro x y
  have hs' n : D n 1 0 + U n 1 0 = s := by rw [add_comm, hsum]
  exact ⟨hfinish U D hUN hU (hlow D U hDN hUN hD hU hs' 0)
      (hlow D U hDN hUN hD hU hs' 1) x y,
    hfinish D U hDN hD (hlow U D hUN hDN hU hD hsum 0)
      (hlow U D hUN hDN hU hD hsum 1) x y⟩

lemma cov_recip (L A z r : ℝ) (hA : A ≠ 0) (hz : z ≠ 0) (hr : r ≠ 0) :
    r*(L/A) - L/z = (L/A)*(r/z)*(z-A/r) ∧
    L/z - (L/A)/r = (L/A)/(r*z)*(r*A-z) := by
  constructor <;> field_simp

lemma cov_coeff (L A z R r : ℝ) (hL : 0 < L) (hA : 0 < A) (hz : 0 < z)
    (hr : 1 ≤ r) (hrR : r ≤ R) (hzR : z ≤ R*A) :
    let κ := (L/A)/(R*(R*A))
    κ ≤ (L/A)*(r/z) ∧ κ ≤ (L/A)/(r*z) := by
  dsimp only
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hR : 0 ≤ R := (hr0.trans_le hrR).le
  have hle := div_le_div_of_nonneg_left (div_nonneg hL.le hA.le) (mul_pos hr0 hz)
    (mul_le_mul hrR hzR hz.le hR)
  refine ⟨hle.trans ?_, hle⟩
  have hsq : 1 ≤ r^2 := by nlinarith only [hr, sq_nonneg (r-1)]
  calc
    (L/A)/(r*z) ≤ r^2*((L/A)/(r*z)) := le_mul_of_one_le_left (by positivity) hsq
    _ = (L/A)*(r/z) := by field_simp

lemma cov_shrink (F Q : ℝ → ℝ → ℝ) (A c δ η r : ℝ)
    (hA : 0 < A) (hη : 0 ≤ η) (hη' : η ≤ 1) (hr : 1 ≤ r)
    (hηδ : 2*(3+2*c^2)*η ≤ δ)
    (hQ : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 2*A*(x^2+y^2))
    (hF : ∀ x y, let v := δ*((r-1/r)*A)*(x^2+(c*x+y)^2)
      v ≤ r*Q x y - F x y ∧ v ≤ F x y - Q x y/r) :
    covBracket F Q (1+(1-η)*(r-1)) := by
  let r' := 1+(1-η)*(r-1)
  have hr' : 1 ≤ r' := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hη') (sub_nonneg.mpr hr))
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr'0 : 0 < r' := lt_of_lt_of_le zero_lt_one hr'
  have hdiff : r-r' = η*(r-1) := by dsimp [r']; ring
  have hdinv : 1/r' - 1/r ≤ η*(r-1) := calc
    _ = (r-r')/(r'*r) := by field_simp
    _ ≤ (r-r')/1 := div_le_div_of_nonneg_left (by rw [hdiff]; positivity) zero_lt_one
      (one_le_mul_of_one_le_of_one_le hr' hr)
    _ = _ := by rw [div_one, hdiff]
  have hinv : 1/r ≤ 1 := by
    apply (div_le_iff₀ hr0).2
    simpa using hr
  intro x y
  obtain ⟨hQN, hQU⟩ := hQ x y
  have hw : 0 ≤ x^2+(c*x+y)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgain : η*(r-1)*Q x y ≤ δ*((r-1/r)*A)*(x^2+(c*x+y)^2) := calc
    _ ≤ (η*(r-1))*(2*A*(x^2+y^2)) := mul_le_mul_of_nonneg_left hQU (by positivity)
    _ ≤ (η*(r-1))*(2*A*((3+2*c^2)*(x^2+(c*x+y)^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mixed_bound c x y) (by positivity)) (by positivity)
    _ = (2*(3+2*c^2)*η)*((r-1)*A)*(x^2+(c*x+y)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hηδ (mul_le_mul_of_nonneg_right (sub_le_sub_left hinv r) hA.le)
        (by positivity) (le_trans (by positivity) hηδ)) hw
  obtain ⟨hFU, hFD⟩ := hF x y
  have hI := mul_le_mul_of_nonneg_right hdinv hQN
  have hrew : Q x y/r' - Q x y/r = (1/r' - 1/r)*Q x y := by simp only [div_eq_mul_inv]; ring
  have hU : (r-r')*Q x y = η*(r-1)*Q x y := by rw [hdiff]
  exact ⟨by linarith only [hI, hrew, hFD, hgain], by linarith only [hU, hFU, hgain]⟩

lemma cov_limit (S : ℕ → ℝ → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (R q : ℝ)
    (hR : 1 ≤ R) (hq : 0 ≤ q) (hq' : q < 1)
    (hQ : ∀ x y, 0 ≤ Q x y)
    (hbound : ∀ n t : ℕ, 4*n ≤ t → covBracket (S t) Q (1+(R-1)*q^n)) :
    ∀ x y, Tendsto (fun t => S t x y) atTop (nhds (Q x y)) := by
  intro x y
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ((R-1)*Q x y)*q^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul ((R-1)*Q x y)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have hs := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hs
  have hsmall := (le_abs_self _).trans_lt hs
  refine ⟨4*N, fun t ht => ?_⟩
  let r := 1+(R-1)*q^N
  have hr : 0 < r := by dsimp [r]; positivity
  have hri : 2-r ≤ 1/r := by
    apply (le_div_iff₀ hr).2
    nlinarith only [sq_nonneg (r-1)]
  have hlow := mul_le_mul_of_nonneg_right hri (hQ x y)
  have heq : 1/r*Q x y = Q x y/r := by simp [div_eq_mul_inv, mul_comm]
  obtain ⟨hl, hu⟩ := hbound N t ht x y
  change Q x y/r ≤ S t x y at hl
  change S t x y ≤ r*Q x y at hu
  rw [Real.dist_eq, abs_lt]
  have hE : r*Q x y - Q x y = (R-1)*Q x y*q^N := by dsimp [r]; ring
  exact ⟨by linarith only [hlow, heq, hl, hE, hsmall], by linarith only [hu, hE, hsmall]⟩

set_option maxHeartbeats 1200000 in
lemma cov_control (S : ℕ → ℝ → ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (c p L A R : ℝ)
    (hc : 0 < c) (hL : 0 < L) (hA : 0 < A) (hR : 1 ≤ R)
    (hQA : Q 1 0 = A)
    (hQB : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 2*A*(x^2+y^2))
    (hQ : ∀ x y, Q x y = Q (c*x+y) (-p*x) + L/A*x^2)
    (hS : ∀ n x y, S (n+1) x y = S n (c*x+y) (-p*x) + L/(S n 1 0)*x^2)
    (hInit : covBracket (S 0) Q R) :
    (∀ t, 0 < S t 1 0) ∧ ∀ x y, Tendsto (fun t => S t x y) atTop (nhds (Q x y)) := by
  let U (r : ℝ) (n : ℕ) (x y : ℝ) := r*Q x y - S n x y
  let D (r : ℝ) (n : ℕ) (x y : ℝ) := S n x y - Q x y/r
  have hz (n : ℕ) (r : ℝ) (hr : 0 < r) (h : covBracket (S n) Q r) : 0 < S n 1 0 := by
    have hlow := (h 1 0).1
    rw [hQA] at hlow
    exact (div_pos hA hr).trans_le hlow
  have hgap (r : ℝ) (n : ℕ) (hr : 0 < r) (hz' : 0 < S n 1 0) (x y : ℝ) :
      U r (n+1) x y = U r n (c*x+y) (-p*x) + (L/A)*(r/(S n 1 0))*D r n 1 0*x^2 ∧
      D r (n+1) x y = D r n (c*x+y) (-p*x) + (L/A)/(r*S n 1 0)*U r n 1 0*x^2 := by
    have h := cov_recip L A (S n 1 0) r hA.ne' hz'.ne' hr.ne'
    dsimp only [U, D]
    rw [hS n x y, hQ x y, hQA]
    exact ⟨by linear_combination x^2 * h.1, by linear_combination x^2 * h.2⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hAll (t : ℕ) : covBracket (S t) Q R := by
    induction t with
    | zero => exact hInit
    | succ n ih =>
      have hz' := hz n R hR0 ih
      intro x y
      have hU (x y : ℝ) : 0 ≤ U R n x y := sub_nonneg.mpr (ih x y).2
      have hD (x y : ℝ) : 0 ≤ D R n x y := sub_nonneg.mpr (ih x y).1
      have hg := hgap R n hR0 hz' x y
      constructor
      · refine sub_nonneg.mp ?_
        change 0 ≤ D R (n+1) x y
        rw [hg.2]
        exact add_nonneg (hD _ _) (by have := hU 1 0; positivity)
      · refine sub_nonneg.mp ?_
        change 0 ≤ U R (n+1) x y
        rw [hg.1]
        exact add_nonneg (hU _ _) (by have := hD 1 0; positivity)
  let κ := (L/A)/(R*(R*A))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let δ := min κ (c^2)*κ^2
  have hδ : 0 < δ := mul_pos (lt_min hκ (by positivity)) (by positivity)
  let η := min (1/2 : ℝ) (δ/(2*(3+2*c^2)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hηδ : 2*(3+2*c^2)*η ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hshrink (r : ℝ) (hr : 1 ≤ r) (hrR : r ≤ R) (m : ℕ)
      (h : ∀ n, covBracket (S (m+n)) Q r) :
      covBracket (S (m+4)) Q (1+(1-η)*(r-1)) := by
    let F (n : ℕ) := U r (m+n)
    let G (n : ℕ) := D r (m+n)
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hFN n x y : 0 ≤ F n x y := sub_nonneg.mpr (h n x y).2
    have hGN n x y : 0 ≤ G n x y := sub_nonneg.mpr (h n x y).1
    have hsteps (n : ℕ) (x y : ℝ) :
        F n (c*x+y) (-p*x) + κ*G n 1 0*x^2 ≤ F (n+1) x y ∧
        G n (c*x+y) (-p*x) + κ*F n 1 0*x^2 ≤ G (n+1) x y := by
      have hzn := hz (m+n) r hr0 (h n)
      have hzR := (hAll (m+n) 1 0).2
      rw [hQA] at hzR
      have hco := cov_coeff L A (S (m+n) 1 0) R r hL hA hzn hr hrR hzR
      have hg := hgap r (m+n) hr0 hzn x y
      constructor
      · dsimp only [F, G]
        rw [← Nat.add_assoc, hg.1]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hco.1 (hGN n 1 0)) (sq_nonneg x))
      · dsimp only [F, G]
        rw [← Nat.add_assoc, hg.2]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hco.2 (hFN n 1 0)) (sq_nonneg x))
    have hsum n : F n 1 0 + G n 1 0 = (r-1/r)*A := by
      dsimp only [F, G, U, D]
      rw [hQA]
      ring
    exact cov_shrink (S (m+4)) Q A c δ η r hA hη.le hη' hr hηδ hQB
      (gap_gain F G c p κ _ hκ hFN hGN (fun n x y => (hsteps n x y).1)
        (fun n x y => (hsteps n x y).2) hsum)
  let q := 1-η
  have hq : 0 ≤ q := sub_nonneg.mpr hη'
  have hq' : q < 1 := sub_lt_self _ hη
  have hbound (n : ℕ) : ∀ t : ℕ, 4*n ≤ t → covBracket (S t) Q (1+(R-1)*q^n) := by
    induction n with
    | zero => intro t _; simpa using hAll t
    | succ n ih =>
      intro t ht
      let r := 1+(R-1)*q^n
      have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
      have hrR : r ≤ R := by
        have hp : q^n ≤ 1 := pow_le_one₀ hq hq'.le
        have hh := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hR)
        dsimp only [r]
        linarith only [hh]
      have h := hshrink r hr hrR (t-4) (fun k => ih _ (by omega))
      have ht4 : t-4+4 = t := by omega
      rw [ht4] at h
      have hrw : 1+(R-1)*q^(n+1) = 1+(1-η)*(r-1) := by
        dsimp only [r]
        rw [pow_succ]
        dsimp only [q]
        ring
      rw [hrw]
      exact h
  exact ⟨fun t => hz t R hR0 (hAll t), cov_limit S Q R q hR hq hq' (fun x y => (hQB x y).1) hbound⟩

end OMA.S_mo_360318

open OMA.S_mo_360318

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_360318.main := by
  intro α β L a b hα0 hα1 hβ0 hβ1 hL ha0 h0 h1 ha hb
  let c := 1+α-β
  have hc : 0 < c := by dsimp [c]; linarith only [hα0, hβ1]
  let k := c/(1+α)
  have hk : 0 < k := div_pos hc (by positivity)
  have hk' : k < 1 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 1+α)).2
    dsimp [c]
    linarith only [hβ0]
  have hck : (1+α)*k = c := by
    dsimp [k]
    field_simp
  let g := (1-α^2)*(1-k^2)
  have hpos (v : ℝ) (hv : 0 < v) (hv' : v < 1) : 0 < 1-v^2 := by
    have h := mul_pos (sub_pos.mpr hv') (show 0 < 1+v by positivity)
    linarith only [h]
  have hg : 0 < g := mul_pos (hpos α hα0 hα1) (hpos k hk hk')
  let A := Real.sqrt (L/g)
  let B := k*A
  have hA : 0 < A := Real.sqrt_pos.2 (div_pos hL hg)
  have hAsq : A^2 = L/g := Real.sq_sqrt (div_nonneg hL.le hg.le)
  have hAL : g*A = L/A := by
    apply (eq_div_iff hA.ne').2
    calc
      g*A*A = g*A^2 := by ring
      _ = L := by rw [hAsq]; field_simp
  have hB : B = c*A-α*B := by
    dsimp only [B]
    linear_combination A*hck
  have hc_decomp : 1 - (c^2 - 2*α*c*k + α^2) = g := by
    rw [← hck]
    dsimp only [g]
    ring
  have hAf : A = c^2*A - 2*α*c*B + α^2*A + L/A := by
    rw [← hAL]
    change A = c^2*A - 2*α*c*(k*A) + α^2*A + g*A
    linear_combination A*hc_decomp
  let X (n : ℕ) := covForm (a (n+1)) (b (n+1)) (a n)
  let Q := covForm A B A
  have hX10 n : X n 1 0 = a (n+1) := by simp [X, covForm]
  have hQ10 : Q 1 0 = A := by simp [Q, covForm]
  have hX n x y : X (n+1) x y = X n (c*x+y) (-α*x) + L/(X n 1 0)*x^2 := by
    rw [hX10]
    change covForm (a (n+1+1)) (b (n+1+1)) (a (n+1)) x y = _
    rw [ha n, hb (n+1)]
    exact covForm_step (a (n+1)) (b (n+1)) (a n) c α (L/a (n+1)) x y
  have hQ x y : Q x y = Q (c*x+y) (-α*x) + L/A*x^2 := calc
    _ = covForm (c^2*A - 2*α*c*B + α^2*A + L/A) (c*A-α*B) A x y :=
      congrArg (fun z : ℝ × ℝ => covForm z.1 z.2 A x y)
        (show (A, B) = (c^2*A - 2*α*c*B + α^2*A + L/A, c*A-α*B) from Prod.ext hAf hB)
    _ = _ := covForm_step A B A c α (L/A) x y
  have hQB x y : A*(1-k)*(x^2+y^2) ≤ Q x y ∧ Q x y ≤ 2*A*(x^2+y^2) :=
    covForm_bounds A k x y hA hk.le hk'.le
  have ha1 : 0 < a 1 := h1 ▸ ha0
  have hb1 : b 1 = (1-β)*a 1 := by
    have h := hb 0
    rw [← h0, h1] at h
    linear_combination h
  let R := 1+(2*a 1)/(A*(1-k))+(2*A)/(a 1*β)
  have hP : 0 < A*(1-k) := mul_pos hA (sub_pos.mpr hk')
  have hP' : 0 < a 1*β := mul_pos ha1 hβ0
  have hR : 1 ≤ R := by dsimp [R]; linarith only [show 0 ≤ (2*a 1)/(A*(1-k)) by positivity,
    show 0 ≤ (2*A)/(a 1*β) by positivity]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hR1 : 2*a 1 ≤ R*(A*(1-k)) := (div_le_iff₀ hP).mp (by
    dsimp [R]; linarith only [show 0 ≤ (2*A)/(a 1*β) by positivity])
  have hR2 : 2*A ≤ R*(a 1*β) := (div_le_iff₀ hP').mp (by
    dsimp [R]; linarith only [show 0 ≤ (2*a 1)/(A*(1-k)) by positivity])
  have hI : covBracket (X 0) Q R := by
    intro x y
    have hx := covForm_bounds (a 1) (1-β) x y ha1 (sub_nonneg.mpr hβ1.le) (by linarith only [hβ0])
    have hS : X 0 x y = covForm (a 1) ((1-β)*a 1) (a 1) x y := by simp [X, h1, hb1]
    rw [← hS] at hx
    have hSl : a 1*β*(x^2+y^2) ≤ X 0 x y := by linarith only [hx.1]
    have hw := add_nonneg (sq_nonneg x) (sq_nonneg y)
    constructor
    · apply (div_le_iff₀ hR0).2
      calc
        Q x y ≤ 2*A*(x^2+y^2) := (hQB x y).2
        _ ≤ (R*(a 1*β))*(x^2+y^2) := mul_le_mul_of_nonneg_right hR2 hw
        _ = (a 1*β*(x^2+y^2))*R := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hSl hR0.le
    · calc
        X 0 x y ≤ 2*a 1*(x^2+y^2) := hx.2
        _ ≤ (R*(A*(1-k)))*(x^2+y^2) := mul_le_mul_of_nonneg_right hR1 hw
        _ = R*(A*(1-k)*(x^2+y^2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hQB x y).1 hR0.le
  obtain ⟨_, hlim⟩ := cov_control X Q c α L A R hc hL hA hR hQ10
    (fun x y => ⟨le_trans (by positivity) (hQB x y).1, (hQB x y).2⟩) hQ hX hI
  have haLim : Tendsto (fun t => a (t+1)) atTop (nhds A) := by
    simpa only [hX10, hQ10] using hlim 1 0
  have hbExpr (t : ℕ) : (X t 1 1 - X t 1 (-1))/4 = b (t+1) := by
    simp only [X, covForm]
    ring
  have hBExpr : (Q 1 1 - Q 1 (-1))/4 = B := by
    simp only [Q, covForm]
    ring
  have hbLim : Tendsto (fun t => b (t+1)) atTop (nhds B) := by
    simpa only [hbExpr, hBExpr] using ((hlim 1 1).sub (hlim 1 (-1))).div_const 4
  exact haLim.prodMk_nhds hbLim
