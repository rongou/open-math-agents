import OMAStatements.S_oeis_a004061
import Mathlib

namespace LinearFitAsymptotics

open Filter Finset Real
open scoped Topology BigOperators

private noncomputable def fit (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) * ∑ n ∈ range N, ((n : ℝ) + 1) * y n -
      (∑ n ∈ range N, ((n : ℝ) + 1)) * ∑ n ∈ range N, y n) /
    ((N : ℝ) * ∑ n ∈ range N, ((n : ℝ) + 1) ^ 2 -
      (∑ n ∈ range N, ((n : ℝ) + 1)) ^ 2)

private lemma weighted_zero (e : ℕ → ℝ) (l : ℕ)
    (h : Tendsto (fun i : ℕ => e i / ((i : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, ((i : ℝ)+1)^l * e i) /
      (N : ℝ)^(l+2)) atTop (𝓝 0) := by
  let z (i : ℕ) := e i / ((i : ℝ)+1)
  have hz : Tendsto (fun i => |z i|) atTop (𝓝 0) := by simpa [z] using h.abs
  have hces := hz.cesaro
  apply squeeze_zero_norm' _ hces
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hN' _)]
  have hs : |∑ i ∈ range N, ((i : ℝ)+1)^l * e i| ≤
      (N : ℝ)^(l+1) * ∑ i ∈ range N, |z i| := by
    calc
      _ ≤ ∑ i ∈ range N, |((i : ℝ)+1)^l * e i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range N, (N : ℝ)^(l+1) * |z i| := by
        apply sum_le_sum
        intro i hi
        have hib : ((i : ℝ) + 1) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
        have hip : 0 < ((i : ℝ)+1) := by positivity
        have hei : e i = ((i : ℝ)+1) * z i := by dsimp [z]; field_simp
        rw [hei, ← mul_assoc, ← pow_succ, abs_mul, abs_of_pos (pow_pos hip _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hip.le hib _) (abs_nonneg _)
      _ = _ := by rw [mul_sum]
  calc
    _ ≤ ((N : ℝ)^(l+1) * ∑ i ∈ range N, |z i|) / (N : ℝ)^(l+2) :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by rw [show l+2=(l+1)+1 by omega, pow_succ (N : ℝ) (l+1)]
                field_simp <;> ring

private lemma sum_indices (N : ℕ) :
    (∑ i ∈ range N, ((i : ℝ)+1)) = (N : ℝ) * ((N : ℝ)+1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; push_cast; ring

private lemma sum_square_indices (N : ℕ) :
    (∑ i ∈ range N, ((i : ℝ)+1)^2) =
      (N : ℝ) * ((N : ℝ)+1) * (2*(N : ℝ)+1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; push_cast; ring

private lemma normalized_indices :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, ((i : ℝ)+1)) / (N : ℝ)^2)
      atTop (𝓝 (1/2)) := by
  have hv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have htt : Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ))/2)
      atTop (𝓝 (1/2)) := by simpa using (hv.const_add (1 : ℝ)).div_const 2
  apply htt.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
  have hnz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [sum_indices]
  field_simp

private lemma normalized_squares :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, ((i : ℝ)+1)^2) / (N : ℝ)^3)
      atTop (𝓝 (1/3)) := by
  have hv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have htt : Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ))*(2 + 1 / (N : ℝ))/6)
      atTop (𝓝 (1/3)) := by
    convert ((hv.const_add (1 : ℝ)).mul (hv.const_add (2 : ℝ))).div_const 6 using 1 <;>
      norm_num
  apply htt.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
  have hnz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [sum_square_indices]
  field_simp

/-- Linear growth of the ordinates implies convergence of the fitted slope. -/
theorem fit_tendsto (y : ℕ → ℝ) (c : ℝ)
    (hy : Tendsto (fun i : ℕ => y i / ((i : ℝ)+1)) atTop (𝓝 c)) :
    Tendsto (fit y) atTop (𝓝 c) := by
  let e (i : ℕ) := y i - c*((i : ℝ)+1)
  have he : Tendsto (fun i : ℕ => e i / ((i : ℝ)+1)) atTop (𝓝 0) := by
    have hh := hy.sub_const c
    simp only [sub_self] at hh
    apply hh.congr'
    filter_upwards with i
    have hi : (i : ℝ)+1 ≠ 0 := by positivity
    dsimp [e]
    field_simp
  let M₁ (N : ℕ) := (∑ i ∈ range N, ((i : ℝ)+1)) / (N : ℝ)^2
  let M₂ (N : ℕ) := (∑ i ∈ range N, ((i : ℝ)+1)^2) / (N : ℝ)^3
  let E₁ (N : ℕ) := (∑ i ∈ range N, e i) / (N : ℝ)^2
  let E₂ (N : ℕ) := (∑ i ∈ range N, ((i : ℝ)+1)*e i) / (N : ℝ)^3
  have hM₁ : Tendsto M₁ atTop (𝓝 (1/2)) := normalized_indices
  have hM₂ : Tendsto M₂ atTop (𝓝 (1/3)) := normalized_squares
  have hE₁ : Tendsto E₁ atTop (𝓝 0) := by simpa [E₁] using weighted_zero e 0 he
  have hE₂ : Tendsto E₂ atTop (𝓝 0) := by simpa [E₂,pow_one] using weighted_zero e 1 he
  have hden := hM₂.sub (hM₁.pow 2)
  have hnum := hE₂.sub (hM₁.mul hE₁)
  have hquot := hnum.div hden (by norm_num : (1/3 : ℝ) - (1/2)^2 ≠ 0)
  have hlimit : Tendsto (fun N => c + (E₂ N - M₁ N * E₁ N)/(M₂ N - (M₁ N)^2))
      atTop (𝓝 c) := by simpa using hquot.const_add c
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ)-1 ≠ 0 := by linarith
  have hN2 : (N : ℝ)+1 ≠ 0 := by positivity
  have eq_y (i : ℕ) : y i = c*((i : ℝ)+1) + e i := by dsimp [e]; ring
  have first : (∑ i ∈ range N, y i) =
      c * (∑ i ∈ range N, ((i : ℝ)+1)) + ∑ i ∈ range N, e i := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => eq_y i
  have second : (∑ i ∈ range N, ((i : ℝ)+1)*y i) =
      c * (∑ i ∈ range N, ((i : ℝ)+1)^2) + ∑ i ∈ range N, ((i : ℝ)+1)*e i := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [eq_y]; ring
  have hD : M₂ N - (M₁ N)^2 ≠ 0 := by
    dsimp [M₁,M₂]
    rw [sum_indices, sum_square_indices]
    have hD' : (N : ℝ)^2 - 1 > 0 := by nlinarith
    field_simp
    nlinarith
  unfold fit
  rw [first,second]
  have hfitD :
      ((N : ℝ) * ∑ i ∈ range N, ((i : ℝ)+1)^2 -
        (∑ i ∈ range N, ((i : ℝ)+1))^2) =
      (N : ℝ)^4 * (M₂ N - (M₁ N)^2) := by
    dsimp [M₁,M₂]; field_simp
  rw [hfitD]
  have hh : (N : ℝ)^4 ≠ 0 := pow_ne_zero _ hN0
  field_simp [hD,hh]
  dsimp [M₁,M₂,E₁,E₂]
  field_simp
  ring

end LinearFitAsymptotics

namespace LinearFitAsymptotics

open Filter Finset
open scoped Topology BigOperators

private noncomputable def sumPrefix (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, y i

private noncomputable def doublePrefix (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, sumPrefix y (i+1)

private lemma double_eq (y : ℕ → ℝ) (N : ℕ) :
    doublePrefix y N = ((N : ℝ)+1) * sumPrefix y N -
      ∑ i ∈ range N, ((i : ℝ)+1) * y i := by
  induction N with
  | zero => simp [doublePrefix,sumPrefix]
  | succ N ih =>
    have hs : sumPrefix y (N+1) = sumPrefix y N + y N := sum_range_succ _ _
    unfold doublePrefix
    rw [sum_range_succ, ← doublePrefix, ih, sum_range_succ, hs]
    push_cast
    ring

private noncomputable def scaledDouble (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  doublePrefix y N / ((N : ℝ)*((N:ℝ)+1))

private lemma fit_diff (y : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    fit y (N+1) / 6 = scaledDouble y (N+1) - scaledDouble y N := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hz1 : (N : ℝ)+1 ≠ 0 := by positivity
  have hz2 : (N : ℝ)+2 ≠ 0 := by positivity
  have hrec : doublePrefix y (N+1) = doublePrefix y N + sumPrefix y (N+1) := sum_range_succ _ _
  have heq := double_eq y (N+1)
  have hprev : doublePrefix y N = doublePrefix y (N+1) - sumPrefix y (N+1) := by linarith
  have hs : (∑ i ∈ range (N+1), y i) = sumPrefix y (N+1) := rfl
  unfold fit scaledDouble
  rw [sum_indices, sum_square_indices, hs, hprev]
  have hq :
      (∑ i ∈ range (N+1), ((i : ℝ)+1)*y i) =
        (((N:ℝ)+1)+1) * sumPrefix y (N+1) - doublePrefix y (N+1) := by
    push_cast at heq
    linarith
  rw [hq]
  push_cast
  have hden :
      ((N : ℝ)+1)*(((N:ℝ)+1)*(((N:ℝ)+1)+1)*(2*((N:ℝ)+1)+1)/6) -
      (((N:ℝ)+1)*(((N:ℝ)+1)+1)/2)^2 = (N:ℝ)*((N:ℝ)+1)^2*((N:ℝ)+2)/12 := by ring
  rw [hden]
  field_simp
  ring

private lemma double_asymptotic (y : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fit y) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => doublePrefix y N / (N : ℝ)^3) atTop (𝓝 (c/6)) := by
  have hf := (h.comp (tendsto_add_atTop_nat 1)).div_const 6
  have hstep : Tendsto (fun n : ℕ => scaledDouble y (n+1) - scaledDouble y n)
      atTop (𝓝 (c/6)) := by
    apply hf.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact fit_diff y hN
  have hh : Tendsto (fun N : ℕ => scaledDouble y N / (N : ℝ)) atTop (𝓝 (c/6)) := by
    apply hstep.cesaro.congr'
    refine Eventually.of_forall fun N => ?_
    have hsum : (∑ i ∈ range N, (scaledDouble y (i+1)-scaledDouble y i)) =
        scaledDouble y N := by
      induction N with
      | zero => simp [scaledDouble]
      | succ N ih => rw [sum_range_succ, ih]; ring
    dsimp only
    rw [hsum, div_eq_inv_mul]
  have ht : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
  have hprod := hh.mul ht
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
  have hnz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNs : (N : ℝ)+1 ≠ 0 := by positivity
  dsimp [scaledDouble]
  field_simp

end LinearFitAsymptotics

namespace LinearFitAsymptotics

open Filter Finset
open scoped Topology BigOperators

private lemma upper_block_le {f : ℕ → ℝ} (hm : Monotone f) (N h : ℕ) :
    (h : ℝ)*f N ≤ sumPrefix f (N+h) - sumPrefix f N := by
  unfold sumPrefix
  rw [sum_range_add]
  have hh : ∑ i ∈ range h, f N ≤ ∑ i ∈ range h, f (N+i) :=
    sum_le_sum fun i _ => hm (by omega)
  simpa using hh

private lemma lower_block_le {f : ℕ → ℝ} (hm : Monotone f) (N h : ℕ) (hh : h ≤ N) :
    sumPrefix f N - sumPrefix f (N-h) ≤ (h : ℝ)*f N := by
  have he : (N-h)+h = N := by omega
  have hs : sumPrefix f N - sumPrefix f (N-h) = ∑ i ∈ range h, f (N-h+i) := by
    have hsplit : sumPrefix f ((N-h)+h) =
        sumPrefix f (N-h) + ∑ i ∈ range h, f (N-h+i) := sum_range_add _ _ _
    rw [he] at hsplit
    linarith
  rw [hs]
  calc
    _ ≤ ∑ i ∈ range h, f N := sum_le_sum fun i hi => hm (by have := mem_range.mp hi; omega)
    _ = _ := by simp

private lemma scale_change {F : ℕ → ℝ} {j : ℕ} {L r : ℝ} {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop)
    (h : Tendsto (fun n : ℕ => F n / (n : ℝ)^j) atTop (𝓝 L))
    (hr : Tendsto (fun n : ℕ => (u n : ℝ)/(n : ℝ)) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => F (u n)/(n : ℝ)^j) atTop (𝓝 (L*r^j)) := by
  apply ((h.comp hu).mul (hr.pow j)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), hu (eventually_ge_atTop (1 : ℕ))] with N hN huN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  change 1 ≤ u N at huN
  have hu0 : (u N : ℝ) ≠ 0 := by exact_mod_cast (show u N ≠ 0 by omega)
  change F (u N)/(u N : ℝ)^j * ((u N : ℝ)/(N : ℝ))^j = F (u N)/(N : ℝ)^j
  rw [div_pow]
  field_simp

private lemma density_extract {f : ℕ → ℝ} {j : ℕ} {c : ℝ}
    (hm : Monotone f)
    (h : Tendsto (fun N : ℕ => sumPrefix f N / (N : ℝ)^(j+1)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => f N / (N : ℝ)^j) atTop (𝓝 (((j : ℝ)+1)*c)) := by
  have hd : HasDerivAt (fun t : ℝ => c * (1+t)^(j+1)) (((j:ℝ)+1)*c) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 1+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 1
    simpa only [Nat.cast_add, Nat.cast_one, add_zero, one_pow, mul_one, one_mul, mul_comm, Pi.pow_apply] using
      ((hlin.pow (j+1)).const_mul c)
  have hdlim := hd.tendsto_slope_zero
  have limits (t : ℝ) (ht : 0 < t) (ht2 : t ≤ 1/2) :
      ∃ lo hi : ℕ → ℝ,
      Tendsto lo atTop (𝓝 ((c - c*(1-t)^(j+1))/t)) ∧
      Tendsto hi atTop (𝓝 ((c*(1+t)^(j+1)-c)/t)) ∧
      (∀ᶠ N : ℕ in atTop, lo N ≤ f N/(N : ℝ)^j ∧ f N/(N : ℝ)^j ≤ hi N) := by
    let k (N : ℕ) := ⌊t*(N : ℝ)⌋₊
    have hkTop : Tendsto k atTop atTop := tendsto_nat_floor_mul_atTop t ht
    have hnk (N : ℕ) : k N ≤ N := by
      have ha : 0 ≤ t*(N : ℝ) := mul_nonneg ht.le (Nat.cast_nonneg _)
      have hf := Nat.floor_le ha
      change (k N : ℝ) ≤ t * N at hf
      exact_mod_cast (show (k N : ℝ) ≤ (N : ℝ) from hf.trans
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)))
    have hkhalf (N : ℕ) : 2 * k N ≤ N := by
      have hf := Nat.floor_le (show 0 ≤ t*(N : ℝ) from mul_nonneg ht.le (Nat.cast_nonneg _))
      change (k N : ℝ) ≤ t*N at hf
      have hx : t*(N : ℝ) ≤ (N : ℝ)/2 := by
        have hh := mul_le_mul_of_nonneg_right ht2 (Nat.cast_nonneg N : (0:ℝ) ≤ N)
        linarith
      exact_mod_cast (show 2*(k N : ℝ) ≤ (N : ℝ) by linarith)
    have hk : Tendsto (fun N : ℕ => (k N : ℝ)/(N : ℝ)) atTop (𝓝 t) := by
      exact (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
    let u (N : ℕ) := N + k N
    let v (N : ℕ) := N - k N
    have hTopU : Tendsto u atTop atTop := tendsto_atTop_mono (fun N => by dsimp [u]; omega) tendsto_id
    have hTopV : Tendsto v atTop atTop := tendsto_atTop_mono (fun N => by
      dsimp [v]
      have := hkhalf N
      show N/2 ≤ _
      omega) (Nat.tendsto_div_const_atTop (by decide : (2 : ℕ) ≠ 0))
    have hr₁ : Tendsto (fun N : ℕ => (u N : ℝ)/(N : ℝ)) atTop (𝓝 (1+t)) := by
      apply (hk.const_add 1).congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
      have hz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      simp only [u, Nat.cast_add, add_div, div_self hz]
    have hr₂ : Tendsto (fun N : ℕ => (v N : ℝ)/(N : ℝ)) atTop (𝓝 (1-t)) := by
      apply (hk.const_sub 1).congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
      have hz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      simp only [v, Nat.cast_sub (hnk N), sub_div, div_self hz]
    let F := sumPrefix f
    let L (N : ℕ) := (F N - F (v N)) / ((k N : ℝ)*(N : ℝ)^j)
    let U (N : ℕ) := (F (u N) - F N) / ((k N : ℝ)*(N : ℝ)^j)
    have algebra (a b : ℝ) (N : ℕ) (hnz : (N : ℝ) ≠ 0) (hkz : (k N : ℝ) ≠ 0) :
        (a/(N : ℝ)^(j+1) - b/(N : ℝ)^(j+1)) / ((k N : ℝ)/(N : ℝ)) =
          (a-b)/((k N : ℝ)*(N : ℝ)^j) := by
      rw [← sub_div,pow_succ]; field_simp
    have hL : Tendsto L atTop (𝓝 ((c - c*(1-t)^(j+1))/t)) := by
      apply ((h.sub (scale_change hTopV h hr₂)).div hk ht.ne').congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ), hkTop (eventually_ge_atTop (1 : ℕ))]
        with N hN hKN
      change 1 ≤ k N at hKN
      exact algebra _ _ _ (by exact_mod_cast (show N ≠ 0 by omega))
        (by exact_mod_cast (show k N ≠ 0 by omega))
    have hU : Tendsto U atTop (𝓝 ((c*(1+t)^(j+1)-c)/t)) := by
      apply (((scale_change hTopU h hr₁).sub h).div hk ht.ne').congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ), hkTop (eventually_ge_atTop (1 : ℕ))]
        with N hN hKN
      change 1 ≤ k N at hKN
      exact algebra _ _ _ (by exact_mod_cast (show N ≠ 0 by omega))
        (by exact_mod_cast (show k N ≠ 0 by omega))
    refine ⟨L,U,hL,hU,?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hkTop (eventually_ge_atTop (1 : ℕ))]
      with N hN hKN
    change 1 ≤ k N at hKN
    have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hcK : 0 < (k N : ℝ) := by exact_mod_cast (show 0 < k N by omega)
    have hre : (k N : ℝ)*f N / ((k N : ℝ)*(N : ℝ)^j) = f N/(N : ℝ)^j := by
      field_simp
    constructor
    · dsimp [L,F,v]
      rw [← hre]
      exact div_le_div_of_nonneg_right (lower_block_le hm N (k N) (hnk N)) (by positivity)
    · dsimp [U,F,u]
      rw [← hre]
      exact div_le_div_of_nonneg_right (upper_block_le hm N (k N)) (by positivity)
  apply tendsto_order.2
  constructor
  · intro z hz
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), z <
        t⁻¹ • ((fun u : ℝ => c*(1+u)^(j+1)) (0+t) - (fun u : ℝ => c*(1+u)^(j+1)) 0) :=
      hdlim.eventually (eventually_gt_nhds hz)
    have ex : ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ z < (c - c*(1-t)^(j+1))/t := by
      have hu : ∀ᶠ u : ℝ in 𝓝[<] (0 : ℝ), z <
          u⁻¹ • ((fun v : ℝ => c*(1+v)^(j+1)) (0+u) - (fun v : ℝ => c*(1+v)^(j+1)) 0) :=
        hnear.filter_mono (nhdsWithin_mono _ (by intro u hu; simpa using hu.ne))
      have hmem : ∀ᶠ u : ℝ in 𝓝[<] (0 : ℝ), -(1/2) < u ∧ u < 0 :=
        ((eventually_gt_nhds (by norm_num : -(1/2:ℝ) < 0)).filter_mono nhdsWithin_le_nhds).and
          self_mem_nhdsWithin
      obtain ⟨u,hu',hu₁,hu₂⟩ := (hu.and hmem).exists
      refine ⟨-u,by linarith,by linarith,?_⟩
      have heq : (c - c*(1-(-u))^(j+1))/(-u) =
          u⁻¹ * (c*(1+u)^(j+1)-c) := by
        rw [show 1-(-u)=1+u by ring, div_eq_mul_inv, inv_neg]
        ring
      rw [heq]
      simpa [smul_eq_mul] using hu'
    obtain ⟨t,ht,ht2,hz'⟩ := ex
    obtain ⟨L,U,hL,hU,he⟩ := limits t ht ht2
    filter_upwards [hL.eventually (eventually_gt_nhds hz'),he] with N hLt hn
    exact hLt.trans_le hn.1
  · intro z hz
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
        t⁻¹ • ((fun u : ℝ => c*(1+u)^(j+1)) (0+t) - (fun u : ℝ => c*(1+u)^(j+1)) 0) < z :=
      hdlim.eventually (eventually_lt_nhds hz)
    have ex : ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ (c*(1+t)^(j+1)-c)/t < z := by
      have hh := hnear.filter_mono (nhdsWithin_mono _ (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ by
        intro u hu; simpa using (Set.mem_Ioi.mp hu).ne'))
      have hmem : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), u < 1/2 ∧ 0 < u :=
        ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds).and
          self_mem_nhdsWithin
      obtain ⟨u,hu',hu₁,hu₂⟩ := (hh.and hmem).exists
      refine ⟨u,hu₂,hu₁.le,?_⟩
      simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hu'
    obtain ⟨t,ht,ht2,hz'⟩ := ex
    obtain ⟨L,U,hL,hU,he⟩ := limits t ht ht2
    filter_upwards [hU.eventually (eventually_lt_nhds hz'),he] with N hUt hn
    exact hn.2.trans_lt hUt

end LinearFitAsymptotics

namespace LinearFitAsymptotics

open Filter Finset
open scoped Topology BigOperators

/-- For nonnegative, nondecreasing data, convergence of the fitted slope forces
the corresponding pointwise linear growth of the ordinates. -/
theorem tendsto_of_fit (y : ℕ → ℝ) (c : ℝ)
    (hy : Monotone y) (hpos : ∀ n, 0 ≤ y n)
    (h : Tendsto (fit y) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => y n / ((n : ℝ)+1)) atTop (𝓝 c) := by
  have hp : Monotone (sumPrefix y) := monotone_nat_of_le_succ fun n => by
    change (∑ i ∈ range n, y i) ≤ ∑ i ∈ range (n+1), y i
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (hpos n)
  have hM : Monotone (fun n => sumPrefix y (n+1)) :=
    fun i j hij => hp (Nat.add_le_add_right hij 1)
  have hD := double_asymptotic y c h
  have hDiff : Tendsto (fun n : ℕ => sumPrefix y (n+1) / (n : ℝ)^2) atTop (𝓝 (c/2)) := by
    convert density_extract (j := 2) hM hD using 1 <;> norm_num <;> ring
  have hr : Tendsto (fun n : ℕ => (n : ℝ)/((n : ℝ)+1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hP : Tendsto (fun n : ℕ => sumPrefix y n / (n : ℝ)^2) atTop (𝓝 (c/2)) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    have h' := hDiff.mul (hr.pow 2)
    simp only [one_pow,mul_one] at h'
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    push_cast
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hz : (N : ℝ)+1 ≠ 0 := by positivity
    rw [div_pow]
    field_simp
  have hY : Tendsto (fun n : ℕ => y n / (n : ℝ)) atTop (𝓝 c) := by
    convert density_extract (j := 1) hy hP using 1 <;> norm_num <;> ring
  have h' := hY.mul hr
  simp only [mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hs : (N : ℝ)+1 ≠ 0 := by positivity
  field_simp

end LinearFitAsymptotics

namespace OMA.R_oeis_a004061_R1

open Filter OMA.S_oeis_a004061 LinearFitAsymptotics
open scoped Topology BigOperators

private lemma log_repunit_bounds (k : ℕ) (hk : 2 ≤ k) :
    Real.logb 5 (k : ℝ) - Real.logb 5 2 ≤
        Real.logb 5 (Real.logb 5 (((5^k-1)/4 : ℕ) : ℝ)) ∧
      Real.logb 5 (Real.logb 5 (((5^k-1)/4 : ℕ) : ℝ)) ≤ Real.logb 5 (k : ℝ) := by
  have hk1 : k = (k-1)+1 := by omega
  have hnatl : (5 : ℕ)^(k-1) ≤ (5^k-1)/4 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    conv_rhs => rw [hk1, pow_succ]
    have hpow : 0 < (5 : ℕ)^(k-1) := by positivity
    omega
  have hnatU : (5^k-1)/4 ≤ (5 : ℕ)^k := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have hl : (5 : ℝ)^(k-1) ≤ (((5^k-1)/4 : ℕ) : ℝ) := by exact_mod_cast hnatl
  have hU : (((5^k-1)/4 : ℕ) : ℝ) ≤ (5 : ℝ)^k := by exact_mod_cast hnatU
  have hb : (1 : ℝ) < 5 := by norm_num
  have hlR := Real.logb_le_logb_of_le hb (by positivity) hl
  have hUR := Real.logb_le_logb_of_le hb (lt_of_lt_of_le (by positivity) hl) hU
  rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] at hlR hUR
  have hkpos : (0 : ℝ) < ((k-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-1 by omega)
  have hLL := Real.logb_le_logb_of_le hb hkpos hlR
  have hUU := Real.logb_le_logb_of_le hb (hkpos.trans_le hlR) hUR
  refine ⟨?_,hUU⟩
  have hle : (k : ℝ) ≤ 2 * ((k-1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2*(k-1) by omega)
  have hlog := Real.logb_le_logb_of_le hb (by positivity : (0:ℝ) < k) hle
  rw [Real.logb_mul (by norm_num) hkpos.ne'] at hlog
  linarith

private lemma exponent_ge_two
    (hinf : {k : ℕ | ((5^k-1)/4).Prime}.Infinite) (n : ℕ) : 2 ≤ A004061 n := by
  have hP : ((5^(A004061 n)-1)/4).Prime := Nat.nth_mem_of_infinite hinf n
  by_contra! h
  have hchoice : A004061 n = 0 ∨ A004061 n = 1 := by omega
  rcases hchoice with hh | hh <;> norm_num [hh] at hP

private lemma ordinate_close
    (hinf : {k : ℕ | ((5^k-1)/4).Prime}.Infinite) (n : ℕ) :
    Real.logb 5 (A004061 n : ℝ) - Real.logb 5 2 ≤ Y n ∧
      Y n ≤ Real.logb 5 (A004061 n : ℝ) :=
  log_repunit_bounds _ (exponent_ge_two hinf n)

private lemma ordinate_limit (c : ℝ)
    (hinf : {k : ℕ | ((5^k-1)/4).Prime}.Infinite)
    (hlog : Tendsto (fun n : ℕ => Real.logb 5 (A004061 n : ℝ) / ((n : ℝ)+1))
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Y n / ((n : ℝ)+1)) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => Real.logb 5 2 / ((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add] using (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 5 2)).comp (tendsto_add_atTop_nat 1)
  have hlow : Tendsto (fun n : ℕ => (Real.logb 5 (A004061 n : ℝ) - Real.logb 5 2) / ((n : ℝ)+1))
      atTop (𝓝 c) := by simpa [sub_div] using hlog.sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlog ?_ ?_
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (ordinate_close hinf n).1 (by positivity)
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (ordinate_close hinf n).2 (by positivity)

private lemma inner_ge_one {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ Real.logb 5 (((5^k-1)/4 : ℕ) : ℝ) := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 5) hk
  have hnat : 5 ≤ (5^k-1 : ℕ)/4 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    norm_num at hpow ⊢
    omega
  have hreal : (5 : ℝ) ≤ (((5^k-1)/4 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hg := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 5) (by norm_num) hreal
  rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 5)] at hg

private lemma ordinate_mono
    (hinf : {k : ℕ | ((5^k-1)/4).Prime}.Infinite) : Monotone Y := by
  intro i j hij
  have hik : A004061 i ≤ A004061 j := (Nat.nth_strictMono hinf).monotone hij
  have hp := Nat.pow_le_pow_right (by decide : 0 < 5) hik
  have hd := Nat.div_le_div_right (c := 4) (Nat.sub_le_sub_right hp 1)
  have hreal : ((((5^A004061 i-1)/4 : ℕ) : ℝ)) ≤ (((5^A004061 j-1)/4 : ℕ) : ℝ) := by exact_mod_cast hd
  have hi : (0 : ℝ) < (((5^A004061 i-1)/4 : ℕ) : ℝ) := by
    have hP : ((5^A004061 i-1)/4).Prime := Nat.nth_mem_of_infinite hinf i
    exact_mod_cast hP.pos
  have hinner := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 5) hi hreal
  have hiinner := inner_ge_one (exponent_ge_two hinf i)
  exact Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 5) (by linarith) hinner

/-- The fitted slope and the logarithmic growth of the enumerated exponents
are equivalent when the base-five repunit primes are infinite. -/
theorem regression_iff_exponent_growth (c : ℝ)
    (hinf : {k : ℕ | ((5^k-1)/4).Prime}.Infinite) :
    Tendsto G atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ => Real.logb 5 (A004061 n : ℝ) / ((n : ℝ)+1)) atTop (𝓝 c) := by
  constructor
  · intro h
    have hnonneg (n : ℕ) : 0 ≤ Y n :=
      Real.logb_nonneg (by norm_num) (inner_ge_one (exponent_ge_two hinf n))
    have hY := tendsto_of_fit Y c (ordinate_mono hinf) hnonneg h
    have ht : Tendsto (fun n : ℕ => Real.logb 5 2 / ((n : ℝ)+1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add] using
        (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 5 2)).comp (tendsto_add_atTop_nat 1)
    have hhi : Tendsto (fun n : ℕ => (Y n + Real.logb 5 2) / ((n : ℝ)+1)) atTop (𝓝 c) := by
      simpa [add_div] using hY.add ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hY hhi ?_ ?_
    · filter_upwards with n
      exact div_le_div_of_nonneg_right (ordinate_close hinf n).2 (by positivity)
    · filter_upwards with n
      have hf := (ordinate_close hinf n).1
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro h
    exact fit_tendsto Y c (ordinate_limit c hinf h)

/-- Infinitude of the base-five repunit primes. -/
def H1 : Prop :=
  {k : ℕ | ((5^k-1)/4).Prime}.Infinite

/-- Conditional on infinitude, the exponent sequence has the stated logarithmic growth. -/
def H2 : Prop :=
  {k : ℕ | ((5^k-1)/4).Prime}.Infinite →
    Tendsto (fun n : ℕ => Real.logb 5 (A004061 n : ℝ) / ((n : ℝ)+1))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004061.main := by
  intro h1 h2
  exact ⟨h1, (regression_iff_exponent_growth _ h1).2 (h2 h1)⟩

end OMA.R_oeis_a004061_R1
