import OMAStatements.S_oeis_a186891

open Polynomial OMA.S_oeis_a186891

namespace SternAux

variable {R S : Type*} [Semiring R] [Semiring S]

def bt (x : R) (n : ℕ) : R × R :=
  Nat.binaryRecFromOne (motive := fun _ => R × R) (0, 1) (1, x)
    (fun b _ _ p => if b then (p.1 + p.2, x * p.2) else (x * p.1, p.1 + p.2)) n

@[simp] lemma bt_zero (x : R) : bt x 0 = (0, 1) := by simp [bt]
@[simp] lemma bt_one (x : R) : bt x 1 = (1, x) := by simp [bt]

lemma bt_bit (x : R) (b : Bool) (n : ℕ) : bt x (Nat.bit b n) =
    if b then ((bt x n).1 + (bt x n).2, x * (bt x n).2)
    else (x * (bt x n).1, (bt x n).1 + (bt x n).2) := by
  by_cases h : n = 0
  · subst n
    cases b <;> simp
  · unfold bt
    exact Nat.binaryRecFromOne_eq b n h

lemma stern_even (n : ℕ) : stern (2*n) = X * stern n := by
  by_cases hn : n = 0
  · subst n; simp [stern]
  calc
    stern (2*n) = stern ((2*n-2)+2) := congrArg stern (by omega)
    _ = X * stern n := by
      rw [stern, if_pos (by omega), show (2*n-2+2)/2 = n by omega]

lemma stern_odd (n : ℕ) : stern (2*n+1) = stern n + stern (n+1) := by
  by_cases hn : n = 0
  · subst n; simp [stern]
  calc
    stern (2*n+1) = stern ((2*n-1)+2) := congrArg stern (by omega)
    _ = stern n + stern (n+1) := by
      rw [stern, if_neg (by omega), show (2*n-1+1)/2 = n by omega,
        show (2*n-1+3)/2 = n+1 by omega]

lemma bt_stern (n : ℕ) : bt (X : Polynomial ℤ) n = (stern n, stern (n+1)) := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp [stern]
  | one => simp [stern]
  | bit b n hn ih =>
    rw [bt_bit, ih]
    cases b
    · simp [Nat.bit, two_mul]
      exact ⟨by simpa only [two_mul] using (stern_even n).symm,
        by simpa only [two_mul] using (stern_odd n).symm⟩
    · simp [Nat.bit, show n+n+1+1 = 2*(n+1) by omega, two_mul]
      exact ⟨by simpa only [two_mul] using (stern_odd n).symm,
        by simpa only [two_mul] using (stern_even (n+1)).symm⟩

lemma bt_map (f : R →+* S) (x : R) (n : ℕ) :
    bt (f x) n = (f (bt x n).1, f (bt x n).2) := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp
  | one => simp
  | bit b n hn ih => simp only [bt_bit]; cases b <;> simp [ih]

lemma bt_eval_two (n : ℕ) : bt (2 : ℤ) n = ((n : ℤ), (n : ℤ) + 1) := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp
  | one => norm_num
  | bit b n hn ih => rw [bt_bit, ih]; cases b <;> (simp; ring_nf <;> simp)

lemma bt_pos_one (n : ℕ) (hn : n ≠ 0) : 0 < (bt (1 : ℤ) n).1 ∧ 0 < (bt (1 : ℤ) n).2 := by
  induction n using Nat.binaryRecFromOne with
  | zero => exact (hn rfl).elim
  | one => norm_num
  | bit b n hn' ih =>
    obtain ⟨h₁, h₂⟩ := ih hn'
    rw [bt_bit]
    cases b <;> simp [h₁, h₂, add_pos h₁ h₂]

lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma sqbound {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < a+b by linarith)]

lemma region (z : ℂ) (hz : ‖z - 2‖ ^ 2 ≤ ‖z - 1‖) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ 8/11 ∧ (4/5 : ℝ) * ‖z⁻¹‖ ≤ z⁻¹.re ∧ ‖z‖ - z.re ≤ 1/2 := by
  let t := z.re - 1
  let s := ‖z - 1‖
  let r := ‖z‖
  have ht : z.re = 1 + t := by dsimp [t]; ring
  have hs : s^2 = t^2 + z.im^2 := by
    dsimp [s, t]
    rw [nsq]
    simp
  have hr : r^2 = (1+t)^2 + z.im^2 := by rw [show r^2 = ‖z‖^2 from rfl, nsq, ht]
  have hst : s^2 - 2*t + 1 ≤ s := by
    rw [nsq] at hz
    norm_num [Complex.sub_re, Complex.sub_im] at hz
    rw [ht] at hz
    change _ ≤ s at hz
    nlinarith
  let m := (s^2 - s + 1)/2
  have hm : 3/8 ≤ m := by dsimp [m]; nlinarith [sq_nonneg (s-1/2)]
  have hmt : m ≤ t := by dsimp [m]; linarith
  have ht0 : 0 ≤ t := by linarith
  have hxs : 11/8 ≤ z.re := by linarith
  have hxr : z.re ≤ r := Complex.re_le_norm z
  have hr0 : 0 < r := by linarith
  have hs0 : 0 ≤ s := norm_nonneg _
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have ham : 16*s^2 ≤ 25*m^2 + 18*m + 9 := by
    dsimp [m]
    nlinarith [sq_nonneg (s*(s-1)), sq_nonneg (s-2)]
  have ht2 : m^2 ≤ t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmt) (show 0 ≤ t+m by linarith)]
  have hang : (4/5 : ℝ)*r ≤ z.re := by
    apply sqbound (by linarith)
    rw [ht]
    nlinarith
  have hts : t ≤ s := by
    have hh := Complex.re_le_norm (z-1)
    simpa [t, s] using hh
  have hs3 : s < 3 := by
    by_contra! h
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr h)]
  have hsmall : s ≤ t^2-t+9/4 := by
    by_cases h : s ≤ 2
    · nlinarith [sq_nonneg (t-1/2)]
    · have ht15 : 3/2 ≤ t := by
        nlinarith [mul_nonneg (show 0 ≤ s-2 by linarith) (show 0 ≤ s+1 by linarith)]
      nlinarith [sq_nonneg (t-3/2)]
  refine ⟨hz0, ?_, ?_, ?_⟩
  · rw [norm_inv]
    change r⁻¹ ≤ 8/11
    rw [inv_le_comm₀ hr0 (by norm_num)]
    norm_num
    linarith
  · rw [norm_inv, Complex.inv_re, Complex.normSq_eq_norm_sq]
    change (4/5 : ℝ) * r⁻¹ ≤ z.re / r^2
    apply (le_div_iff₀ (by positivity)).2
    rw [pow_two, ← mul_assoc, mul_assoc (4/5 : ℝ), inv_mul_cancel₀ hr0.ne', mul_one]
    exact hang
  · have h := sqbound (a := r) (b := z.re + 1/2) (by linarith) (by rw [ht]; nlinarith)
    linarith

lemma re_lower (w : ℂ) : -‖w‖ ≤ w.re := by
  have := Complex.re_le_norm (-w)
  simp only [Complex.neg_re, norm_neg] at this
  linarith

lemma power_re (w : ℂ) (h : (4/5 : ℝ)*‖w‖ ≤ w.re) :
    (7/25 : ℝ)*‖w‖^2 ≤ (w^2).re ∧ -(11/25 : ℝ)*‖w‖^3 ≤ (w^3).re := by
  let r := ‖w‖
  have h0 : 0 ≤ r := norm_nonneg _
  change (4/5 : ℝ)*r ≤ w.re at h
  have hx : 0 ≤ w.re := by linarith
  have hx' : w.re ≤ r := Complex.re_le_norm _
  have hs : r^2 = w.re^2 + w.im^2 := nsq _
  have hsq : (16/25 : ℝ)*r^2 ≤ w.re^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ w.re+(4/5 : ℝ)*r by positivity)]
  constructor
  · simp only [pow_two, Complex.mul_re]
    change (7/25 : ℝ)*(r*r) ≤ _
    nlinarith
  · have h1 : 0 ≤ w.re^2-3*w.im^2+(11/25 : ℝ)*r^2 := by nlinarith
    have hw : (w^3).re = w.re*(w.re^2-3*w.im^2) := by
      simp [pow_succ, Complex.mul_re, Complex.mul_im]
      ring
    rw [hw]
    change -(11/25 : ℝ)*r^3 ≤ _
    nlinarith [mul_nonneg hx h1, mul_nonneg (sub_nonneg.mpr hx') (sq_nonneg r)]

open scoped BigOperators

def geom (w : ℂ) (n : ℕ) : ℂ := ∑ j ∈ Finset.range n, w^j

lemma geom_succ (w : ℂ) (n : ℕ) : geom w (n+1) = geom w n + w^n := Finset.sum_range_succ ..

lemma geom_left (w : ℂ) (n : ℕ) : geom w (n+1) = 1 + w * geom w n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ w (n+1)]
    nth_rw 1 [ih]
    rw [geom_succ w n, pow_succ w n]
    ring

lemma score (w : ℂ) (hr : ‖w‖ ≤ 8/11) (hx : (4/5 : ℝ)*‖w‖ ≤ w.re)
    (j : ℕ) : (1/2 : ℝ) ≤ (geom w (j+4)).re - 2*‖w‖^(j+2) := by
  let r := ‖w‖
  change r ≤ _ at hr
  change _ * r ≤ _ at hx
  change _ ≤ _ - 2*r^(j+2)
  have h0 : 0 ≤ r := norm_nonneg _
  have hb : 0 ≤ (8/11 : ℝ) - r := sub_nonneg.mpr hr
  have h2 : r^2 ≤ (8/11 : ℝ)*r := by nlinarith [mul_nonneg h0 hb]
  have h3 : r^3 ≤ (8/11 : ℝ)*r^2 := by nlinarith [mul_nonneg (sq_nonneg r) hb]
  have h4 : r^4 ≤ (8/11 : ℝ)*r^3 := by nlinarith [mul_nonneg (pow_nonneg h0 3) hb]
  have h5 : r^5 ≤ (8/11 : ℝ)*r^4 := by nlinarith [mul_nonneg (pow_nonneg h0 4) hb]
  have ⟨ha, hc⟩ := power_re w hx
  change (7/25 : ℝ)*r^2 ≤ _ at ha
  change -(11/25 : ℝ)*r^3 ≤ _ at hc
  have hd := re_lower (w^4)
  have he := re_lower (w^5)
  rw [norm_pow] at hd he
  change -r^4 ≤ _ at hd
  change -r^5 ≤ _ at he
  have step (i : ℕ) : (geom w (i+4)).re - 2*r^(i+2) ≤
      (geom w (i+1+4)).re - 2*r^(i+1+2) := by
    have hi := re_lower (w^(i+4))
    rw [norm_pow] at hi
    change -r^(i+4) ≤ _ at hi
    have H : 0 ≤ 2 - 2*r - r^2 := by nlinarith
    have hm := mul_nonneg (pow_nonneg h0 (i+2)) H
    rw [show i+1+4 = (i+4)+1 by omega, geom_succ w (i+4), Complex.add_re,
      show i+1+2 = (i+2)+1 by omega, pow_succ r (i+2)]
    rw [show i+4 = (i+2)+2 by omega, pow_add] at hi
    nlinarith only [hm, hi]
  rcases j with _ | _ | j
  · change (1/2 : ℝ) ≤ (geom w 4).re - 2*r^2
    norm_num [geom, Finset.sum_range_succ, Complex.add_re]
    linarith
  · change (1/2 : ℝ) ≤ (geom w 5).re - 2*r^3
    norm_num [geom, Finset.sum_range_succ, Complex.add_re]
    linarith
  · induction j with
    | zero =>
      change (1/2 : ℝ) ≤ (geom w 6).re - 2*r^4
      norm_num [geom, Finset.sum_range_succ, Complex.add_re]
      linarith
    | succ j ih => exact ih.trans (step (j+2))

lemma re_quad (q u : ℂ) (hu : ‖u-1‖ ≤ 1) : q.re - ‖q‖ ≤ (q*u).re := by
  have h := re_lower (q*(u-1))
  rw [norm_mul, mul_sub, mul_one, Complex.sub_re] at h
  have h' := mul_le_mul_of_nonneg_left hu (norm_nonneg q)
  linarith

def runValue (z w : ℂ) (k : ℕ) (u : ℂ) : ℂ := geom w (k+1) + (z * w^k)*u

lemma run_re (z : ℂ) (hz0 : z ≠ 0) (hr : ‖z⁻¹‖ ≤ 8/11)
    (hx : (4/5 : ℝ)*‖z⁻¹‖ ≤ z⁻¹.re) (hzr : ‖z‖ - z.re ≤ 1/2)
    (k : ℕ) (u : ℂ) (hu : ‖u-1‖ ≤ 1) : 1/2 ≤ (runValue z z⁻¹ k u).re := by
  have h_inv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have h_pow (j : ℕ) : z * (z⁻¹)^(j+1) = (z⁻¹)^j := by
    rw [pow_succ, mul_left_comm (z), h_inv, mul_one]
  have hnon := norm_nonneg (z⁻¹)
  have ha := (power_re z⁻¹ hx).1
  have h₁ : geom z⁻¹ 1 = 1 := by simp [geom]
  have h₂ : geom z⁻¹ 2 = 1 + z⁻¹ := by rw [show (2:ℕ)=1+1 by rfl, geom_succ, h₁, pow_one]
  have h₃ : geom z⁻¹ 3 = 1 + z⁻¹ + (z⁻¹)^2 := by rw [show (3:ℕ)=2+1 by rfl, geom_succ, h₂]
  rcases k with _ | _ | _ | k
  · change _ ≤ (geom z⁻¹ 1 + (z * (z⁻¹)^0)*u).re
    simp only [h₁, pow_zero, mul_one, Complex.add_re, Complex.one_re]
    linarith [re_quad z u hu]
  · have h := re_quad (1 : ℂ) u hu
    norm_num at h
    change _ ≤ (geom z⁻¹ 2 + (z * (z⁻¹)^1)*u).re
    simp only [h₂, pow_one, h_inv, one_mul, Complex.add_re, Complex.one_re]
    linarith
  · have h := re_quad (z⁻¹) u hu
    change _ ≤ (geom z⁻¹ 3 + (z * (z⁻¹)^(1+1))*u).re
    rw [h_pow, pow_one, h₃]
    simp only [Complex.add_re, Complex.one_re]
    linarith [sq_nonneg ‖z⁻¹‖]
  · change _ ≤ (geom z⁻¹ (k+4) + (z * (z⁻¹)^(k+2+1))*u).re
    rw [h_pow, Complex.add_re]
    have h := re_quad ((z⁻¹)^(k+2)) u hu
    have h' := re_lower ((z⁻¹)^(k+2))
    rw [norm_pow] at h h'
    linarith [score z⁻¹ hr hx k]

lemma run_one (z w u : ℂ) : runValue z w 0 u = 1 + z*u := by simp [runValue, geom]

lemma run_next (z w u : ℂ) (k : ℕ) : runValue z w (k+1) u = 1 + w * runValue z w k u := by
  simp only [runValue, geom_left w (k+1), pow_succ w k]
  ring

lemma inv_disk {v : ℂ} (hv : (1/2 : ℝ) ≤ v.re) : ‖v⁻¹ - 1‖ ≤ 1 := by
  have hv0 : v ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  rw [show v⁻¹ - 1 = (1-v)/v by field_simp [hv0], norm_div, div_le_iff₀ (norm_pos_iff.mpr hv0), one_mul]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), nsq, nsq]
  norm_num [Complex.sub_re, Complex.sub_im]
  nlinarith

def runPair (z w a b : ℂ) : Prop :=
  b ≠ 0 ∧ ∃ k : ℕ, ∃ u : ℂ, ‖u-1‖ ≤ 1 ∧ a = b * (w * runValue z w k u)

lemma pair_steps (z : ℂ) (hz0 : z ≠ 0)
    (H : ∀ k u, ‖u-1‖ ≤ 1 → (1/2 : ℝ) ≤ (runValue z z⁻¹ k u).re)
    (a b : ℂ) (hp : runPair z z⁻¹ a b) :
    runPair z z⁻¹ (a+b) (z*b) ∧ runPair z z⁻¹ (a+b) (z*a) := by
  obtain ⟨hb, k, u, hu, hab⟩ := hp
  let T := runValue z z⁻¹ k u
  have hT : 1/2 ≤ T.re := H k u hu
  have hT0 : T ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  change a = b * (z⁻¹*T) at hab
  have ha : a ≠ 0 := hab ▸ mul_ne_zero hb (mul_ne_zero (inv_ne_zero hz0) hT0)
  have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have heal (x v : ℂ) : (z*x)*(z⁻¹*(1+v)) = x + x*v := by
    calc
      _ = (z*z⁻¹)*x*(1+v) := by ring
      _ = _ := by rw [hzw]; ring
  constructor
  · refine ⟨mul_ne_zero hz0 hb, k+1, u, hu, ?_⟩
    rw [run_next, heal, hab, add_comm]
  · refine ⟨mul_ne_zero hz0 ha, 0, T⁻¹, inv_disk hT, ?_⟩
    rw [run_one, heal]
    congr 1
    rw [hab]
    field_simp [hz0, hT0]

lemma bt_ne (z : ℂ) (hz0 : z ≠ 0)
    (H : ∀ k u, ‖u-1‖ ≤ 1 → (1/2 : ℝ) ≤ (runValue z z⁻¹ k u).re)
    (n : ℕ) (hn : n ≠ 0) : (bt z n).1 ≠ 0 := by
  have aux (n : ℕ) (hn : n ≠ 0) : runPair z z⁻¹ (bt z n).1 (bt z n).2 ∨
      runPair z z⁻¹ (bt z n).2 (bt z n).1 := by
    induction n using Nat.binaryRecFromOne with
    | zero => exact (hn rfl).elim
    | one =>
      left
      rw [bt_one]
      exact ⟨hz0, 0, 0, by simp, by simp [run_one, mul_inv_cancel₀ hz0]⟩
    | bit b n hn' ih =>
      rw [bt_bit]
      rcases ih hn' with h | h
      · obtain ⟨h₁, h₂⟩ := pair_steps z hz0 H _ _ h
        cases b
        · exact Or.inr h₂
        · exact Or.inl h₁
      · obtain ⟨h₁, h₂⟩ := pair_steps z hz0 H _ _ h
        cases b
        · exact Or.inr (by simpa [add_comm] using h₁)
        · exact Or.inl (by simpa [add_comm] using h₂)
  rcases aux n hn with h | h
  · obtain ⟨hb, k, u, hu, h⟩ := h
    rw [h]
    exact mul_ne_zero hb (mul_ne_zero (inv_ne_zero hz0) (Complex.ne_zero_of_re_pos (by linarith [H k u hu])))
  · exact h.1

lemma region_free (z : ℂ) (n : ℕ) (hz : ‖z - 2‖ ^ 2 ≤ ‖z - 1‖) (hn : n ≠ 0) :
    (bt z n).1 ≠ 0 := by
  obtain ⟨hz0, hr, hx, hzr⟩ := region z hz
  exact bt_ne z hz0 (run_re z hz0 hr hx hzr) n hn

lemma eval_bt_int (n : ℕ) (z : ℤ) : eval z (bt (X : Polynomial ℤ) n).1 = (bt z n).1 := by
  simpa using (congrArg Prod.fst (bt_map (evalRingHom z) X n)).symm

lemma eval_bt_complex (n : ℕ) (z : ℂ) :
    eval z (map (Int.castRingHom ℂ) (bt (X : Polynomial ℤ) n).1) = (bt z n).1 := by
  let f : Polynomial ℤ →+* ℂ := (evalRingHom z).comp (mapRingHom (Int.castRingHom ℂ))
  have hf : f X = z := by simp [f]
  change f (bt (X : Polynomial ℤ) n).1 = (bt z n).1
  simpa only [hf, Prod.fst] using (congrArg Prod.fst (bt_map f X n)).symm

lemma dist_prod (s : Multiset ℂ) (h : ∀ z ∈ s, ‖(1 : ℂ) - z‖ < ‖(2 : ℂ) - z‖ ^ 2) :
    0 < ‖(s.map (fun z => (2 : ℂ) - z)).prod‖ ^ 2 ∧
    ‖(s.map (fun z => (1 : ℂ) - z)).prod‖ ≤ ‖(s.map (fun z => (2 : ℂ) - z)).prod‖ ^ 2 ∧
    (s ≠ 0 → ‖(s.map (fun z => (1 : ℂ) - z)).prod‖ < ‖(s.map (fun z => (2 : ℂ) - z)).prod‖ ^ 2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨hp, hle, _⟩ := ih (fun z hz => h z (by simp [hz]))
    have ha := h a (by simp)
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_pow]
    have hlt := (mul_le_mul_of_nonneg_left hle (norm_nonneg ((1 : ℂ) - a))).trans_lt
      (mul_lt_mul_of_pos_right ha hp)
    exact ⟨mul_pos ((norm_nonneg _).trans_lt ha) hp, hlt.le, fun _ => hlt⟩

lemma int_abs_one (a : ℤ) (h : a ≠ 0) : 1 ≤ |a| := by
  rcases lt_or_gt_of_ne h with hh | hh
  · rw [abs_of_neg hh]; omega
  · rw [abs_of_pos hh]; omega

lemma unit_of_eval_unit (n : ℕ) (hn : n ≠ 0) (q : Polynomial ℤ)
    (hd : q ∣ (bt (X : Polynomial ℤ) n).1) (hu : IsUnit (eval 2 q)) : IsUnit q := by
  by_cases hq : q.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hq
    nth_rw 1 [he]
    apply IsUnit.map C
    rw [show q.eval 2 = q.coeff 0 from by rw [he, eval_C, coeff_C_zero]] at hu
    exact hu
  · let Q := map (Int.castRingHom ℂ) q
    have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
    have hQ : Q.natDegree = q.natDegree := natDegree_map_eq_of_injective hi q
    have hQ₀ : Q ≠ 0 := fun he => hq (by simpa [he] using hQ.symm)
    have hs : Q.Splits := IsAlgClosed.splits Q
    have hroots : Q.roots ≠ 0 := by
      intro he
      have := hs.natDegree_eq_card_roots
      simp [he, hQ] at this
      exact hq this
    have hb : ∀ z ∈ Q.roots, ‖(1 : ℂ) - z‖ < ‖(2 : ℂ) - z‖ ^ 2 := by
      intro z hz
      by_contra! hh
      have hzero : Q.eval z = 0 := (mem_roots hQ₀).1 hz
      have hzz : ‖z - 2‖ ^ 2 ≤ ‖z - 1‖ := by
        simpa only [norm_sub_rev z 2, norm_sub_rev z 1] using hh
      obtain ⟨r, hr⟩ := hd
      apply region_free z n hzz hn
      rw [← eval_bt_complex, hr, Polynomial.map_mul, eval_mul]
      change Q.eval z * _ = 0
      rw [hzero, zero_mul]
    have hl : 1 ≤ ‖Q.leadingCoeff‖ := by
      have hl' : q.leadingCoeff ≠ 0 := by
        intro h
        have : q = 0 := leadingCoeff_eq_zero.mp h
        simp [this] at hq
      rw [show Q.leadingCoeff = (q.leadingCoeff : ℂ) from leadingCoeff_map_of_injective hi q]
      rw [Complex.norm_intCast]
      exact_mod_cast int_abs_one _ hl'
    have hh : ‖Q.eval 1‖ < ‖Q.eval 2‖ ^ 2 := by
      rw [hs.eval_eq_prod_roots 1, hs.eval_eq_prod_roots 2, norm_mul, norm_mul, mul_pow]
      have h := (dist_prod _ hb).2.2 hroots
      refine (mul_lt_mul_of_pos_left h (by linarith : 0 < ‖Q.leadingCoeff‖)).trans_le ?_
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_nonneg (norm_nonneg Q.leadingCoeff) (sub_nonneg.mpr hl)]
    have he (z : ℤ) : Q.eval (z : ℂ) = ((q.eval z : ℤ) : ℂ) := by
      change eval (Int.castRingHom ℂ z) _ = _
      rw [eval_map, eval₂_at_apply]
      rfl
    have hq1 : q.eval 1 ≠ 0 := by
      intro h
      obtain ⟨r, hr⟩ := hd
      have hp := (bt_pos_one n hn).1
      rw [← eval_bt_int, hr, eval_mul, h, zero_mul] at hp
      exact (lt_irrefl _ hp)
    have h1 : 1 ≤ ‖Q.eval 1‖ := by
      rw [show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, he, Complex.norm_intCast]
      exact_mod_cast int_abs_one _ hq1
    have h2 : ‖Q.eval 2‖ = 1 := by
      rw [show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num, he, Complex.norm_intCast]
      rcases Int.isUnit_iff.mp hu with h | h <;> norm_num [h]
    rw [h2, one_pow] at hh
    exact False.elim (not_lt_of_ge h1 hh)

end SternAux

open SternAux

theorem OMA.solution : type_of% @OMA.S_oeis_a186891.main := by
  intro p hp
  have hs : (bt (X : Polynomial ℤ) p).1 = stern p := congrArg Prod.fst (bt_stern p)
  rw [← hs]
  let P := (bt (X : Polynomial ℤ) p).1
  change Irreducible P
  have he₂ : P.eval 2 = (p : ℤ) := by simp [P, eval_bt_int, bt_eval_two]
  have hI : Irreducible (P.eval 2) := by
    rw [he₂]
    exact (Nat.prime_iff_prime_int.mp hp).irreducible
  refine ⟨fun hu => hI.not_isUnit (hu.map (evalRingHom 2)), ?_⟩
  intro a b hab
  have hab' : P.eval 2 = a.eval 2 * b.eval 2 := by rw [hab, eval_mul]
  rcases hI.isUnit_or_isUnit hab' with ha | hb
  · exact Or.inl (unit_of_eval_unit p hp.ne_zero a ⟨b, hab⟩ ha)
  · exact Or.inr (unit_of_eval_unit p hp.ne_zero b ⟨a, by simpa [mul_comm] using hab⟩ hb)