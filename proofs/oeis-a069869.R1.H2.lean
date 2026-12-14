import OMAReductions.R_oeis_a069869_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a069869.lean (author @AndrewG179)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a069869), followed by this step's proof.
/-! A069869: constructive decimal interval certificates and prime-density tail. Finite DAG algorithm: ra-2, ra-4, ra-5, ra-7 and ra-9. Base and joint prime certificates: ra-3, ra-7 and ra-8. The negative direction below follows reductions/oeis-a069869.R1.lean. Further contributor credits appear in the component docstrings. -/
/-! Shared tail, from contributions by ax-ar-2/5 (Dirichlet character bounds), ra-1 (primes, moments and payloads), ra-lead (hit cardinality/scalars), ra-7 (packing/filtering), lg-3 (run bounds/encoding), ra-2/4/9 (decimal construction), ax-ar-3 (repunit budget), rs-8 (cost transport), ra-5 (selection). -/

namespace A069869Principal
open MeasureTheory Set

noncomputable def w (u : ℝ) (n : ℕ) := ((n+1 : ℕ) : ℝ) ^ (-1-u)
noncomputable def z (u : ℝ) := ∑' n, w u n
noncomputable def moment (u : ℝ) := ∑' n, Real.log ((n+1 : ℕ):ℝ) * w u n

private lemma ws {u:ℝ} (hu:0<u) : Summable (w u) := by
  exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -1-u < -1))

lemma z_bounds {u:ℝ} (hu:0<u) : 1/u ≤ z u ∧ z u ≤ 1 + 1/u := by
  let f : ℝ → ℝ := fun x => x^(-1-u)
  have ha : AntitoneOn f (Ici (1:ℝ)) := fun _ hx _ _ hxy =>
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) hxy (by linarith)
  have hn : ∀ x ∈ Ioi (1:ℝ), 0 ≤ f x := fun x hx => Real.rpow_nonneg (le_trans zero_le_one hx.le) _
  have hi : ∫ x in Ioi (1:ℝ), f x = 1/u := by
    rw [show f = (fun x : ℝ => x^(-1-u)) by rfl, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    rw [Real.one_rpow, show (-1-u)+1 = -u by ring]; ring
  have hlo := AntitoneOn.integral_le_tsum_comp_add 1 (f:=f) (by simpa using ha)
    (Real.summable_nat_rpow.mpr (by linarith : -1-u < -1)) (by simpa using hn)
  have hup := AntitoneOn.tsum_comp_add_le_integral 1 (f:=f) (by simpa using ha)
    (by simpa [f] using (integrableOn_Ioi_rpow_of_lt (by linarith : -1-u < -1) (zero_lt_one : (0:ℝ)<1))) (by simpa using hn)
  simp only [Nat.cast_one, hi] at hlo hup
  constructor
  · exact hlo
  · rw [z, (ws hu).tsum_eq_zero_add]
    change w u 0 + _ ≤ _
    simpa [w, f] using add_le_add_left hup 1

private lemma ms {u:ℝ} (hu:0<u) : Summable (fun n : ℕ => Real.log ((n+1 : ℕ):ℝ) * w u n) := by
  have hh : 0 < u/2 := by linarith
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.log_natCast_nonneg _) (by unfold w; positivity)) _ ((ws hh).div_const (u/2))
  intro n
  let x : ℝ := ((n+1:ℕ):ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  change Real.log x * x^(-1-u) ≤ x^(-1-u/2) / (u/2)
  calc
    _ ≤ (x^(u/2) / (u/2)) * x^(-1-u) :=
      mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hx.le hh) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [div_mul_eq_mul_div, ← Real.rpow_add hx]; congr 2; ring

lemma difference {u v : ℝ} (hu:0<u) (hv:0<v) : z u - z (u+v) ≤ v * moment u := by
  have hh : 0<u+v := add_pos hu hv
  have pt (n : ℕ) : w u n - w (u+v) n ≤ v * (Real.log ((n+1:ℕ):ℝ) * w u n) := by
    let x : ℝ := ((n+1:ℕ):ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have he := Real.add_one_le_exp (Real.log x * (-v))
    rw [← Real.rpow_def_of_pos hx] at he
    change x^(-1-u) - x^(-1-(u+v)) ≤ v * (Real.log x * x^(-1-u))
    rw [show -1-(u+v)=(-1-u)+(-v) by ring, Real.rpow_add hx]
    nlinarith only [mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx.le (-1-u))]
  have h := Summable.tsum_le_tsum pt ((ws hu).sub (ws hh)) ((ms hu).mul_left v)
  simpa only [Summable.tsum_sub (ws hu) (ws hh), tsum_mul_left, z, moment] using h

/-- Explicit principal-character log-moment estimate, before removal of the Euler factor at 3. -/
theorem normalized_moment {u:ℝ} (hu:0<u) : 20/21 - 20*u ≤ u * moment u / z u := by
  have h1 := (z_bounds hu).1
  have h2 := (z_bounds (show 0<u+u/20 by linarith)).2
  have hd := difference hu (show 0<u/20 by linarith)
  have hpos : 0 < z u := lt_of_lt_of_le (one_div_pos.mpr hu) h1
  have h3 : 1 ≤ u * z u := (div_le_iff₀ hu).mp h1 |> fun h => by linarith
  have he : 1/(u+u/20) = (20/21) / u := by field_simp <;> ring
  rw [he] at h2
  have h4 : u * z (u+u/20) ≤ u + 20/21 := by
    calc _ ≤ u*(1 + (20/21)/u) := mul_le_mul_of_nonneg_left h2 hu.le
         _ = _ := by field_simp <;> ring
  have hab : z (u+u/20) ≤ (u+20/21) * z u := by
    apply (mul_le_mul_iff_right₀ hu).mp
    nlinarith only [h4, mul_le_mul_of_nonneg_left h3 (show 0 ≤ u+20/21 by positivity)]
  apply (le_div_iff₀ hpos).mpr
  linarith only [hab,hd]

open LSeries Complex Filter Topology

private lemma term_cast (n : ℕ) (u : ℝ) :
    term 1 ((1+u : ℝ):ℂ) (n+1) = (w u n : ℂ) := by
  rw [term_of_ne_zero (Nat.succ_ne_zero n), w, Complex.ofReal_cpow (by positivity),
    show -1-u = -(1+u) by ring, Complex.ofReal_neg, Complex.cpow_neg]
  simp

lemma zeta_adapters {u : ℝ} (hu : 0<u) :
    riemannZeta ((1+u:ℝ):ℂ) = (z u:ℂ) ∧
    deriv riemannZeta ((1+u:ℝ):ℂ) = -(moment u:ℂ) := by
  let s : ℂ := ((1+u:ℝ):ℂ)
  have hs : 1<s.re := by change 1 < 1+u; linarith
  have hc : abscissaOfAbsConv (1:ℕ→ℂ) < s.re := by rw [abscissaOfAbsConv_one]; exact_mod_cast hs
  have e : deriv (LSeries 1) s = deriv riemannZeta s := by
    apply EventuallyEq.deriv_eq
    exact eventuallyEq_iff_exists_mem.mpr ⟨{x:ℂ|1<x.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hs, fun _ => LSeries_one_eq_riemannZeta⟩
  change riemannZeta s = _ ∧ deriv riemannZeta s = _
  constructor
  · rw [← LSeries_one_eq_riemannZeta hs, LSeries, (LSeriesSummable_one_iff.mpr hs).tsum_eq_zero_add, z, Complex.ofReal_tsum, term_zero, zero_add]
    exact tsum_congr fun n => term_cast n u
  · rw [← e, LSeries_deriv hc, LSeries, (LSeriesSummable_logMul_of_lt_re hc).tsum_eq_zero_add, moment, Complex.ofReal_tsum, term_zero, zero_add]
    congr 1; apply tsum_congr; intro n
    rw [Complex.ofReal_mul, Complex.natCast_log, ←term_cast, term_of_ne_zero (Nat.succ_ne_zero n), term_of_ne_zero (Nat.succ_ne_zero n)]
    simp [s, logMul, div_eq_mul_inv]

open DirichletCharacter

private lemma euler9 {s : ℂ} (h : s ≠ 1) :
    LFunctionTrivChar 9 s = (1-(3:ℂ)^(-s))*riemannZeta s := by
  rw [LFunctionTrivChar_eq_mul_riemannZeta h, show (9:ℕ).primeFactors = {3} from Nat.primeFactors_prime_pow (by decide : (2:ℕ)≠0) Nat.prime_three]
  simp

private lemma deriv9 {s : ℂ} (hs : s ≠ 1) :
    deriv (LFunctionTrivChar 9) s = (3:ℂ)^(-s)*Complex.log 3 * riemannZeta s +
      (1-(3:ℂ)^(-s))*deriv riemannZeta s := by
  have he : LFunctionTrivChar 9 =ᶠ[𝓝 s] (fun x : ℂ => (1-(3:ℂ)^(-x))*riemannZeta x) :=
    (eventually_ne_nhds hs).mono fun _ => euler9
  have hp := ((hasDerivAt_id s).neg).const_cpow (c:=(3:ℂ)) (Or.inl (by norm_num))
  have hz := (differentiableAt_riemannZeta hs).hasDerivAt
  rw [he.deriv_eq]
  change deriv ((fun x : ℂ => 1-(3:ℂ)^(-x)) * riemannZeta) s = _
  exact (((hp.const_sub 1).mul hz).deriv).trans (by simp)

/-- Positive real right of the pole: the principal Dirichlet character modulo nine loses at most u in comparison with the normalized zeta logarithmic derivative. -/
theorem principal_lower {u : ℝ} (hu : 0<u) :
    20/21-21*u ≤ u * (-deriv (LFunctionTrivChar 9) ((1+u:ℝ):ℂ) / LFunctionTrivChar 9 ((1+u:ℝ):ℂ)).re := by
  let s : ℂ := ((1+u:ℝ):ℂ)
  let q : ℝ := 3^(-(1+u))
  have hs : s ≠ 1 := by intro h; apply_fun Complex.re at h; change 1+u=1 at h; linarith
  have hq : (3:ℂ)^(-s) = (q:ℂ) := by simpa [q,s,Complex.ofReal_cpow (by norm_num : (0:ℝ)≤3)]
  have hl : Complex.log 3 = (Real.log 3 : ℂ) := by norm_cast
  have q0 : 0≤q := Real.rpow_nonneg (by norm_num) _
  have q1 : q≤1/3 := by
    calc _ ≤ (3:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = _ := by rw [Real.rpow_neg (by norm_num),Real.rpow_one]; ring
  have z0 : 0<z u := (one_div_pos.mpr hu).trans_le (z_bounds hu).1
  have den : 0 < 1-q := by linarith
  have loss : q*Real.log 3 / (1-q) ≤ 1 := by
    apply (div_le_iff₀ den).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)) q0,q1]
  change _ ≤ u * (-deriv (LFunctionTrivChar 9) s / LFunctionTrivChar 9 s).re
  rw [deriv9 hs, euler9 hs, hq, hl, (zeta_adapters hu).1, (zeta_adapters hu).2]
  have hcalc : -(q*Real.log 3 * z u + (1-q)*(-moment u)) / ((1-q)*z u) =
      moment u / z u - q*Real.log 3/(1-q) := by field_simp [ne_of_gt den, ne_of_gt z0]; ring
  have hcx : -((q:ℂ)*(Real.log 3:ℝ)*(z u:ℂ) + (1-(q:ℂ))*(-(moment u:ℂ))) / ((1-(q:ℂ))*(z u:ℂ)) = ((moment u / z u - q*Real.log 3/(1-q):ℝ):ℂ) := by exact_mod_cast hcalc
  rw [hcx, Complex.ofReal_re, mul_sub, ← mul_div_assoc u (moment u)]
  have hloss := mul_le_mul_of_nonneg_left loss hu.le
  rw [mul_one] at hloss
  linarith only [normalized_moment hu,hloss]

end A069869Principal


/-! A lower bound for nonprincipal mod-9 L-series by partial summation, requiring only zero mean, sparse support, and unit-ball bounds. -/
namespace A069869L9
open Finset

private def floorCoeff (n : ℕ) : ℝ :=
  (if n=1 then 1 else 0) - (if n=2 then 1 else 0) - (if n=4 then 1 else 0) - (if n=5 then 1 else 0)

private theorem floorSum (N : ℕ) (h : 6 ≤ N) :
    ∑ n ∈ range N, floorCoeff n = -2 := by
  simp [floorCoeff, sum_sub_distrib, show 1<N by omega, show 2<N by omega,
    show 4<N by omega, show 5<N by omega]
  <;> norm_num

private theorem abel (g w : ℕ → ℝ) (hw : Antitone w)
    (hg : ∀ n, 0 ≤ ∑ k ∈ range n, g k) (n : ℕ) :
    w n * (∑ k ∈ range n, g k) ≤ ∑ k ∈ range n, g k * w k := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc w (n+1) * _ ≤ w n * (∑ k ∈ range (n+1), g k) :=
          mul_le_mul_of_nonneg_right (hw (by omega)) (hg _)
      _ ≤ _ := by simp only [sum_range_succ, mul_add]; linarith [ih, mul_comm (w n) (g n)]

/-- Quantitative finite Abel bound, uniform in all real zero-mean coefficient sequences of mod-9 Dirichlet-character shape. -/
theorem mod9_weight_lower (f w : ℕ → ℝ) (hper : ∀ n, f (9+n)=f n)
    (hmean : ∑ n ∈ range 9, f n = 0)
    (h0 : f 0=0) (h1 : f 1=1) (h3 : f 3=0) (h6 : f 6=0)
    (lo : ∀ n, -1 ≤ f n) (hi : ∀ n, f n ≤ 1)
    (hw : Antitone w) (wpos : ∀ n, 0 ≤ w n) (N : ℕ) (hN : 6 ≤ N) :
    w 1 - w 2 - w 4 - w 5 ≤ ∑ n ∈ range N, f n * w n := by
  have hperiod (m : ℕ) : ∑ n ∈ range m, f n = ∑ n ∈ range (m%9), f n := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h : m < 9
      · rw [Nat.mod_eq_of_lt h]
      · let t := m-9
        have eq : m=9+t := by dsimp [t]; omega
        have step := ih t (by dsimp [t]; omega)
        calc ∑ n ∈ range m, f n = ∑ n ∈ range t, f n := by
                conv_lhs => rw [eq, sum_range_add]; simp only [hmean, zero_add, hper]
          _ = _ := by rw [step]; have : t%9=m%9 := by dsimp [t]; omega
                      rw [this]
  have total : f 1+f 2+f 4+f 5+f 7+f 8=0 := by
    simpa [sum_range_succ, h0,h3,h6] using hmean
  have partialS (m : ℕ) : 0 ≤ ∑ n ∈ range m, (f n-floorCoeff n) := by
    rw [sum_sub_distrib]
    by_cases h : 6 ≤ m
    · rw [floorSum m h, hperiod]
      generalize he : m%9 = j
      have hj : j<9 := he ▸ Nat.mod_lt m (by decide)
      interval_cases j <;> simp [sum_range_succ,h0,h1,h3,h6] <;>
        linarith [lo 2,lo 4,hi 7,hi 8]
    · have hm : m ≤ 5 := by omega
      interval_cases m <;> norm_num [floorCoeff,sum_range_succ,h0,h1,h3,h6] <;>
        linarith [lo 2,lo 4]
  have a := abel (fun n => f n-floorCoeff n) w hw partialS N
  have aa := (mul_nonneg (wpos N) (partialS N)).trans a
  simp only [sub_mul,sum_sub_distrib,sub_nonneg] at aa
  have hval : (∑ n ∈ range N, floorCoeff n * w n) = w 1 - w 2 - w 4 - w 5 := by
    simp [floorCoeff,sub_mul,sum_sub_distrib,ite_mul,show 1<N by omega,show 2<N by omega,
      show 4<N by omega,show 5<N by omega]
  rw [← hval]
  exact aa
open Filter Topology

/-- Absolute denominator bound for the log-derivative estimates in the A069869 tail: no restrictions on σ beyond absolute convergence. -/
theorem nonprincipal_real_lower (χ : DirichletCharacter ℂ 9) (hχ : χ ≠ 1)
    (s : ℝ) (hs : 1 < s) : (1/20 : ℝ) ≤ (χ.LFunction s).re := by
  let f := fun n : ℕ => (χ (n : ZMod 9)).re
  let w := fun n : ℕ => ((max 1 n : ℕ) : ℝ) ^ (-s)
  have hz : χ 0 = 0 := χ.map_nonunit (by decide)
  have h3 : χ 3 = 0 := χ.map_nonunit (by decide)
  have h6 : χ 6 = 0 := χ.map_nonunit (by decide)
  have hper (n : ℕ) : f (9+n)=f n := by simp [f, Nat.cast_add, show (9:ZMod 9)=0 by decide]
  have hmean : ∑ n ∈ range 9, f n = 0 := by
    have h := congrArg Complex.re (MulChar.sum_eq_zero_of_ne_one hχ)
    rw [← Fin.sum_univ_eq_sum_range]
    have hc (i : Fin 9) : ((i.val : ℕ) : ZMod 9) = (show ZMod 9 from i) := by fin_cases i <;> decide
    change (∑ i : Fin 9, (χ ((i.val : ℕ) : ZMod 9)).re) = 0
    simp only [hc]
    calc (∑ i : Fin 9, (χ (show ZMod 9 from i)).re) = ∑ x : ZMod 9, (χ x).re :=
          (ZMod.finEquiv 9).toEquiv.sum_comp (fun x => (χ x).re)
      _ = 0 := by simpa only [Complex.re_sum, Complex.zero_re] using h
  have hlo (n : ℕ) : -1 ≤ f n := (abs_le.mp ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))).1
  have hhi (n : ℕ) : f n ≤ 1 := (Complex.re_le_norm _).trans (χ.norm_le_one _)
  have hwo : Antitone w := by
    intro a b hab
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith : -s ≤ 0)
    exact_mod_cast max_le_max_left 1 hab
  have hbound (n : ℕ) (hn : 1 ≤ n) : w n ≤ (n : ℝ)⁻¹ := by
    dsimp [w]; rw [max_eq_right hn]
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) (show -s ≤ -1 by linarith)
  have w1 : w 1 = 1 := by simp [w]
  have g (n : ℕ) : (LSeries.term (fun j : ℕ => χ j) (s:ℂ) n).re = f n * w n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f, hz]
    · rw [LSeries.term_of_ne_zero hn, show (n:ℂ) ^ (s:ℂ) = (((n:ℝ)^s:ℝ):ℂ) by
            simpa using (Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ n) s).symm]
      rw [Complex.div_ofReal_re]
      change _ / _ = _ * (↑(max 1 n) : ℝ) ^ (-s)
      rw [max_eq_right (by omega : 1 ≤ n), Real.rpow_neg (by positivity : (0:ℝ)≤n), div_eq_mul_inv]
  rw [χ.LFunction_eq_LSeries (by exact hs)]
  have ht := (χ.LSeriesSummable_of_one_lt_re (s := (s:ℂ)) hs).hasSum.tendsto_sum_nat
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
  filter_upwards [eventually_ge_atTop 6] with N hN
  change _ ≤ (∑ n ∈ range N, LSeries.term (fun j : ℕ => χ j) (s:ℂ) n).re
  rw [Complex.re_sum]; simp_rw [g]
  have h := mod9_weight_lower f w hper hmean (by simp [f,hz]) (by simp [f])
    (by simpa [f] using congrArg Complex.re h3) (by simpa [f] using congrArg Complex.re h6)
    hlo hhi hwo (fun n => by dsimp [w]; positivity) N hN
  have h2 := hbound 2 (by decide); have h4 := hbound 4 (by decide); have h5 := hbound 5 (by decide)
  norm_num at h2 h4 h5; linarith
end A069869L9


namespace A069869D9
open Finset Filter Topology

private theorem periodic_weight (f : ℕ → ℂ) (w : ℕ → ℝ)
    (hper : ∀ k i, f (9*k+i) = f i) (hmean : ∑ i ∈ range 9, f i=0)
    (hf : ∀ n, ‖f n‖≤1) (hw : ∀ n, 0≤w n ∧ w n≤1)
    (ha : ∀ i j : ℕ, 9 ≤ i → i ≤ j → w j ≤ w i) (k : ℕ) :
    ‖∑ i ∈ range (9*(k+1)), f i * (w i : ℂ)‖ ≤ 18-9*w (9*(k+1)) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_one]
    have h : ‖∑ i ∈ range 9, f i * (w i : ℂ)‖ ≤ ∑ _i ∈ range 9, (1:ℝ) := by
      apply norm_sum_le_of_le
      intro i _; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i).1]
      exact (mul_le_mul_of_nonneg_right (hf _) (hw i).1).trans (by simpa using (hw i).2)
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h
    linarith [(hw 9).2]
  | succ k ih =>
    let a := 9*(k+1)
    have ha9 : 9 ≤ a := by dsimp [a]; omega
    have e : 9*(k+1+1) = a+9 := by dsimp [a]; omega
    rw [e, sum_range_add]
    have zero : ∑ i ∈ range 9, f (a+i)*(w (a+9):ℂ) = 0 := by
      simp only [a,hper,←sum_mul,hmean,zero_mul]
    have changeSum : ∑ i ∈ range 9, f (a+i) * (w (a+i):ℂ) =
        ∑ i ∈ range 9, f (a+i) * (((w (a+i)-w (a+9):ℝ)):ℂ) := by
      simp only [Complex.ofReal_sub, mul_sub, sum_sub_distrib, zero, sub_zero]
    rw [changeSum]
    have bnd : ‖∑ i ∈ range 9, f (a+i) * ((w (a+i)-w (a+9):ℝ):ℂ)‖ ≤
        ∑ _i ∈ range 9, (w a-w (a+9)) := by
      apply norm_sum_le_of_le
      intro i hi; have hi' := mem_range.mp hi
      have h1 := ha (a+i) (a+9) (by omega) (by omega)
      have h2 := ha a (a+i) ha9 (by omega)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
      exact (mul_le_mul_of_nonneg_right (hf _) (sub_nonneg.mpr h1)).trans (by linarith)
    apply (norm_add_le _ _).trans
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at bnd
    change ‖∑ i ∈ range a, f i * (w i : ℂ)‖ ≤ 18-9*w a at ih
    linarith

open Complex LSeries

theorem nonprincipal_deriv_upper (χ : DirichletCharacter ℂ 9) (hχ : χ ≠ 1)
    (s : ℝ) (hs : 1 < s) : ‖deriv χ.LFunction (s:ℂ)‖ ≤ 18 := by
  let f : ℕ → ℂ := fun n => χ n
  let w : ℕ → ℝ := fun n => Real.log n / (n : ℝ)^s
  have hper (k i : ℕ) : f (9*k+i)=f i := by simp [f,show (9:ZMod 9)=0 by decide]
  have hmean : ∑ i ∈ range 9, f i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hc (i : Fin 9) : ((i.val : ℕ) : ZMod 9) = (show ZMod 9 from i) := by fin_cases i <;> decide
    change (∑ i : Fin 9, χ ((i.val : ℕ) : ZMod 9))=0
    simp only [hc]
    exact ((ZMod.finEquiv 9).toEquiv.sum_comp (fun x => χ x)).trans (MulChar.sum_eq_zero_of_ne_one hχ)
  have hw (n : ℕ) : 0 ≤ w n ∧ w n ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | h
    · simp [w]
    · have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hp : 0 < (n : ℝ) := by linarith
      have hn' := Real.rpow_le_rpow_of_exponent_le hn hs.le
      constructor
      · exact div_nonneg (Real.log_nonneg hn) (Real.rpow_nonneg hp.le _)
      · apply (div_le_one (Real.rpow_pos_of_pos hp _)).mpr
        have hl := Real.log_le_sub_one_of_pos hp
        rw [Real.rpow_one] at hn'; linarith
  have ha (i j : ℕ) (hi : 9 ≤ i) (hij : i ≤ j) : w j ≤ w i := by
    have hE : Real.exp s⁻¹ ≤ (9:ℝ) := by
      have h := Real.exp_le_exp.mpr (inv_le_one_of_one_le₀ hs.le)
      linarith [Real.exp_one_lt_d9]
    apply Real.log_div_self_rpow_antitoneOn (by linarith : 0<s)
    · exact hE.trans (by exact_mod_cast hi)
    · exact hE.trans (by exact_mod_cast hi.trans hij)
    · exact_mod_cast hij
  have hterm (n : ℕ) : term (logMul f) (s:ℂ) n = f n * (w n : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [w]
    · rw [term_of_ne_zero hn,show (n:ℂ)^(s:ℂ)=(((n:ℝ)^s:ℝ):ℂ) by simpa using (ofReal_cpow (by positivity : (0:ℝ)≤n) s).symm]
      simp [w,logMul,Complex.ofReal_log (by positivity : (0:ℝ)≤n),div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have hconv : abscissaOfAbsConv f < ((s:ℂ).re : EReal) := by
    let t : ℝ := (1+s)/2
    have ht : 1<t := by dsimp [t]; linarith
    have hle := (χ.LSeriesSummable_of_one_lt_re (s := (t:ℂ)) ht).abscissaOfAbsConv_le
    exact hle.trans_lt (by exact_mod_cast (by dsimp [t]; linarith : t<s))
  rw [χ.deriv_LFunction_eq_deriv_LSeries (by exact hs), LSeries_deriv hconv, norm_neg]
  have ht := (LSeriesSummable_logMul_of_lt_re hconv).hasSum.tendsto_sum_nat
  have seq : Tendsto (fun k : ℕ => 9*(k+1)) atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop b] with k hk; omega
  apply le_of_tendsto' (ht.comp seq).norm
  intro k
  change ‖∑ i ∈ range (9*(k+1)), term (logMul f) s i‖ ≤ 18
  simp_rw [hterm]
  have H := periodic_weight f w hper hmean (fun i => χ.norm_le_one _) hw ha k
  linarith [(hw (9*(k+1))).1]

end A069869D9


namespace A069869AP
open Finset Complex DirichletCharacter ArithmeticFunction.vonMangoldt

/-- Combine the principal estimate and the five bounded nonprincipal errors via Mathlib's character orthogonality identity. Nonprincipal estimates are due to ax-ar-5. -/
theorem ap_mass (a : ZMod 9) (ha : IsUnit a) {u : ℝ} (hu : 0<u) :
    (20/21-1821*u)/6 ≤ u*(LSeries (fun n => (residueClass a n : ℂ)) ((1+u:ℝ):ℂ)).re := by
  classical
  let s : ℂ := ((1+u:ℝ):ℂ)
  have hs : 1 < 1+u := by linarith
  let f (χ : DirichletCharacter ℂ 9) := χ a⁻¹ * (deriv χ.LFunction s / χ.LFunction s)
  have ht : (9:ℕ).totient = 6 := by decide
  have hc : Fintype.card (DirichletCharacter ℂ 9) = 6 := by
    rw [←Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity, ht]
  have hcard : (univ.erase (1:DirichletCharacter ℂ 9)).card = 5 := by simp [hc]
  have bnd (χ : DirichletCharacter ℂ 9) (h : χ ≠ 1) : (f χ).re ≤ 360 := by
    have hl := A069869L9.nonprincipal_real_lower χ h (1+u) hs
    have hd := A069869D9.nonprincipal_deriv_upper χ h (1+u) hs
    have hr : (1/20:ℝ) ≤ ‖χ.LFunction s‖ := hl.trans (Complex.re_le_norm _)
    have hp : 0 < ‖χ.LFunction s‖ := by linarith
    calc _ ≤ ‖f χ‖ := Complex.re_le_norm _
         _ = ‖χ a⁻¹‖ * (‖deriv χ.LFunction s‖ / ‖χ.LFunction s‖) := by simp [f,norm_mul,norm_div]
         _ ≤ 1 * (‖deriv χ.LFunction s‖ / ‖χ.LFunction s‖) := by gcongr; exact χ.norm_le_one _
         _ ≤ 360 := by rw [one_mul]; apply (div_le_iff₀ hp).mpr; change ‖deriv χ.LFunction s‖ ≤ _ at hd; linarith
  have hsum : (∑ χ ∈ univ.erase (1:DirichletCharacter ℂ 9), f χ).re ≤ 1800 := by
    rw [Complex.re_sum]
    have h := sum_le_sum (fun χ (h : χ ∈ univ.erase (1:DirichletCharacter ℂ 9)) => bnd χ (ne_of_mem_erase h))
    norm_num [hcard] at h ⊢
    exact h
  have hprincipal := A069869Principal.principal_lower hu
  have hp1 : f 1 = deriv (LFunctionTrivChar 9) s / LFunctionTrivChar 9 s := by
    have hai : IsUnit (a⁻¹) := by
      obtain ⟨w, rfl⟩ := ha
      rw [ZMod.inv_coe_unit]; exact (w⁻¹).isUnit
    simp only [f, MulChar.one_apply hai, one_mul, LFunctionTrivChar]
  change _ ≤ u * (LSeries (fun n => (residueClass a n : ℂ)) s).re
  rw [LSeries_residueClass_eq ha (show 1<s.re from hs), ht]
  change _ ≤ u * (-(6:ℂ)⁻¹ * ∑ χ, f χ).re
  rw [← sum_erase_add _ f (mem_univ (1:DirichletCharacter ℂ 9)), hp1]
  have he (x : ℂ) : (-(6:ℂ)⁻¹*x).re = -x.re / 6 := by rw [← Complex.ofReal_ofNat, ←Complex.ofReal_inv, ←Complex.ofReal_neg,Complex.re_ofReal_mul]; ring
  rw [he,Complex.add_re]
  rw [neg_div,Complex.neg_re] at hprincipal
  nlinarith only [hprincipal,mul_le_mul_of_nonneg_left hsum hu.le]

end A069869AP


namespace A069869Powers
open Real Finset

noncomputable def W (n : ℕ) := log ((n:ℝ)+2) / (((n:ℝ)+2)*((n:ℝ)+1))
noncomputable def F (x : ℝ) := (2+log x)/x

private lemma telescope {x : ℝ} (hx : 1 ≤ x) :
    log (x+1) / ((x+1)*x) ≤ F x - F (x+1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
  rw [Real.log_div hx1.ne' hx0.ne'] at h
  have hh : x * (log (x+1)-log x) ≤ 1 := by
    have hh := (mul_le_mul_of_nonneg_left h hx0.le)
    field_simp [hx0.ne'] at hh
    nlinarith
  have hl : log (x+1)-log x ≤ 1 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ log (x+1)-log x)]
  unfold F
  field_simp [hx0.ne', hx1.ne']
  nlinarith

private lemma range_le (N : ℕ) : ∑ n ∈ range N, W n ≤ 2 - F ((N:ℝ)+1) := by
  induction N with
  | zero => simp [F]
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    have h := telescope (x := (N:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hs : (N:ℝ)+1+1 = (N:ℝ)+2 := by ring
    rw [hs] at h ⊢
    change _ + log ((N:ℝ)+2) / (((N:ℝ)+2)*((N:ℝ)+1)) ≤ _
    linarith

private lemma posW (n : ℕ) : 0 ≤ W n := by
  unfold W
  exact div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)

theorem power_error : Summable W ∧ (∑' n, W n) ≤ 2 := by
  have h (N : ℕ) : ∑ n ∈ range N, W n ≤ 2 := by
    have hh : 0 ≤ F ((N:ℝ)+1) := div_nonneg (by linarith [log_nonneg (show (1:ℝ) ≤ N+1 by linarith [Nat.cast_nonneg (α := ℝ) N])]) (by positivity)
    linarith [range_le N]
  exact ⟨summable_of_sum_range_le posW h, Real.tsum_le_of_sum_range_le posW h⟩

private lemma geom {x : ℝ} (hx : 1 < x) :
    (∑' k : ℕ, log x / x^(k+2)) = log x / (x*(x-1)) := by
  have hx0 : 0 < x := by linarith
  have hr : x⁻¹ < 1 := (inv_lt_one₀ hx0).mpr hx
  calc
    _ = ∑' k : ℕ, (log x / x^2) * (x⁻¹)^k := by
      congr 1; funext k; rw [pow_add, inv_pow]; ring
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hx0.le) hr]
      have h1 : 1-x⁻¹ ≠ 0 := by linarith
      field_simp [hx0.ne', h1, sub_ne_zero.mpr hx.ne']

/-- A prime-indexed and geometrically expanded version of the discard estimate. -/
theorem prime_power_mass :
    (∑' p : Nat.Primes, ∑' k : ℕ, log (p.val : ℝ) / (p.val : ℝ)^(k+2)) ≤ 2 := by
  let i (p : Nat.Primes) := p.val - 2
  have hinj : Function.Injective i := by
    intro p q h
    apply Subtype.ext
    dsimp [i] at h
    have hp := p.property.two_le
    have hq := q.property.two_le
    omega
  have heq (p : Nat.Primes) : (∑' k : ℕ, log (p.val : ℝ) / (p.val : ℝ)^(k+2)) = W (i p) := by
    have hp := p.property.two_le
    have hp' : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
    rw [geom hp']; unfold W i
    rw [Nat.cast_sub hp]; push_cast; ring_nf
  simp_rw [heq]
  exact (tsum_comp_le_tsum_of_inj power_error.1 posW hinj).trans power_error.2

end A069869Powers

namespace A069869Powers
open ArithmeticFunction ArithmeticFunction.vonMangoldt Real

private theorem power_outer_sum : Summable (fun p : Nat.Primes => ∑' k : ℕ, log (p.val:ℝ)/(p.val:ℝ)^(k+2)) := by
  let i (p : Nat.Primes) := p.val-2
  have hi : Function.Injective i := by
    intro p q h
    apply Subtype.ext
    dsimp [i] at h
    have hp := p.prop.two_le
    have hq := q.prop.two_le
    omega
  refine (power_error.1.comp_injective hi).congr (fun p => ?_)
  have hh : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  change W (i p) = _
  rw [geom hh]; unfold W i
  rw [Nat.cast_sub p.prop.two_le]; push_cast; ring_nf

private theorem power_inner_sum (p : Nat.Primes) : Summable fun k : ℕ => log (p.val:ℝ)/(p.val:ℝ)^(k+2) := by
  have hh : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  have h0 : 0 < (p.val:ℝ) := by linarith
  refine ((summable_geometric_of_lt_one (inv_nonneg.mpr h0.le) ((inv_lt_one₀ h0).mpr hh)).mul_left (log (p.val:ℝ)/(p.val:ℝ)^2)).congr ?_
  intro k; rw [pow_add,inv_pow]; ring

theorem prime_transport (a : ZMod 9) {u : ℝ} (hu : 0<u) :
    (LSeries (fun n => (residueClass a n : ℂ)) ((1+u:ℝ):ℂ)).re ≤
      (∑' p : Nat.Primes, if (p.val : ZMod 9) = a then log (p.val:ℝ)/(p.val:ℝ)^(1+u) else 0) + 2 := by
  classical
  let f (n : ℕ) := residueClass a n / (n:ℝ)^(1+u)
  have hf : Summable f := LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast (show (1:ℝ)<1+u by linarith))
  have hpos (n) : 0 ≤ f n := div_nonneg (residueClass_nonneg a n) (rpow_nonneg (Nat.cast_nonneg _) _)
  have hsup : Function.support f ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    apply hn
    have h0 := vonMangoldt_eq_zero_iff.mpr h
    have hr := residueClass_le a n
    have hp := residueClass_nonneg a n
    simp [f, show residueClass a n = 0 by linarith]
  have hs := tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers hf hsup
  have hc : ((∑' n, f n : ℝ) : ℂ) = LSeries (fun n => (residueClass a n : ℂ)) ((1+u:ℝ):ℂ) := by
    rw [Complex.ofReal_tsum]; unfold LSeries
    refine tsum_congr (fun n => ?_)
    by_cases hn : n=0
    · subst n; simp [f, LSeries.term]
    · simp [f, LSeries.term, hn, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [← hc, Complex.ofReal_re, hs]
  have hlin (p : Nat.Primes) : f p.val = (if (p.val:ZMod 9)=a then log (p.val:ℝ)/(p.val:ℝ)^(1+u) else 0) := by
    by_cases h : (p.val:ZMod 9)=a <;> simp [f, residueClass, Set.indicator, h, vonMangoldt_apply_prime p.prop]
  simp_rw [hlin]
  apply add_le_add_right
  let G (p : Nat.Primes) (k : ℕ) := log (p.val:ℝ)/(p.val:ℝ)^(k+2)
  have hle (p : Nat.Primes) (k : ℕ) : f (p.val^(k+2)) ≤ G p k := by
    have hn : 1 ≤ ((p.val^(k+2):ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow _ _ p.prop.pos
    calc
      _ ≤ vonMangoldt (p.val^(k+2)) / ((p.val^(k+2):ℕ):ℝ)^(1+u) := div_le_div_of_nonneg_right (residueClass_le _ _) (rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ vonMangoldt (p.val^(k+2)) / ((p.val^(k+2):ℕ):ℝ) := by
        apply div_le_div_of_nonneg_left vonMangoldt_nonneg (by linarith)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (show (1:ℝ) ≤ 1+u by linarith)
      _ = _ := by simp [G,vonMangoldt_apply_pow (show k+2≠0 by omega),vonMangoldt_apply_prime p.prop]
  have hi (p : Nat.Primes) : (∑' k : ℕ, f (p.val^(k+2))) ≤ ∑' k : ℕ, G p k := by
    exact ((power_inner_sum p).of_nonneg_of_le (fun k => hpos _) (hle p)).tsum_le_tsum (hle p) (power_inner_sum p)
  exact ((power_outer_sum.of_nonneg_of_le (fun p => tsum_nonneg (fun k => hpos _)) hi).tsum_le_tsum hi power_outer_sum).trans prime_power_mass

end A069869Powers


namespace A069869Second
open A069869Principal ArithmeticFunction Real

private theorem moment_bound {v : ℝ} (hv : 0<v) : moment v ≤ z (v/2) / (v/2) := by
  have hh : 0 < v/2 := by linarith
  have H : Summable (w (v/2)) := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -1-v/2 < -1))
  have H' : ∀ n : ℕ, log ((n+1:ℕ):ℝ) * w v n ≤ w (v/2) n / (v/2) := by
    intro n
    let x : ℝ := ((n+1:ℕ):ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    change log x * x^(-1-v) ≤ x^(-1-v/2)/(v/2)
    calc
      _ ≤ (x^(v/2)/(v/2)) * x^(-1-v) := mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hx.le hh) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [div_mul_eq_mul_div, ← Real.rpow_add hx]; congr 2; ring
  have hs := (H.div_const (v/2)).of_nonneg_of_le (fun n => mul_nonneg (Real.log_natCast_nonneg (n+1)) (show 0 ≤ w v n by unfold w; positivity)) H'
  simpa only [moment, z, tsum_div_const] using hs.tsum_le_tsum H' (H.div_const (v/2))

private theorem prime_le_moment {v : ℝ} (hv : 0<v) :
    (∑' p : Nat.Primes, log (p.val:ℝ) / (p.val:ℝ)^(1+v)) ≤ moment v / z v := by
  let f (n : ℕ) := vonMangoldt n / (n:ℝ)^(1+v)
  have hs : 1 < ((1+v:ℝ):ℂ).re := by change 1 < 1+v; linarith
  have hab : LSeries.abscissaOfAbsConv (fun n => (vonMangoldt n:ℂ)) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => LSeriesSummable_vonMangoldt (by simpa using hy)
  have hf : Summable f := LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    hab.trans_lt (by exact_mod_cast hs)
  have hn (n : ℕ) : 0 ≤ f n := div_nonneg vonMangoldt_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)
  have eqp (p : Nat.Primes) : log (p.val:ℝ)/(p.val:ℝ)^(1+v) = f p.val := by simp [f, vonMangoldt_apply_prime p.prop]
  simp_rw [eqp]
  refine (tsum_comp_le_tsum_of_inj hf hn Subtype.val_injective).trans_eq ?_
  have hc : ((∑' n, f n:ℝ):ℂ) = LSeries (fun n => (vonMangoldt n:ℂ)) ((1+v:ℝ):ℂ) := by
    rw [Complex.ofReal_tsum]; unfold LSeries
    refine tsum_congr (fun n => ?_)
    by_cases hn : n=0
    · subst n; simp [f, LSeries.term]
    · simp [f, LSeries.term, hn, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, (zeta_adapters hv).1, (zeta_adapters hv).2, neg_neg] at hc
  exact_mod_cast hc

/-- Uniform second-scale bound for the decimal upper length cutoff. -/
theorem upper {u : ℝ} (hu : 0<u) (hu1 : u≤1) :
    u*(∑' p : Nat.Primes, log (p.val:ℝ)/(p.val:ℝ)^(1+u/2)) ≤ 20 := by
  let v := u/2
  have hv : 0 < v := by dsimp [v]; linarith
  have hv2 : 0 < v/2 := by linarith
  have hz : 0 < z v := (one_div_pos.mpr hv).trans_le (z_bounds hv).1
  have h1 : 1 ≤ v*z v := by linarith [(div_le_iff₀ hv).mp (z_bounds hv).1]
  have h2 := (z_bounds hv2).2
  have h3 := (le_div_iff₀ hv2).mp (moment_bound hv)
  have h4 : v*z (v/2) ≤ v+2 := by
    calc _ ≤ v*(1+1/(v/2)) := mul_le_mul_of_nonneg_left h2 hv.le
         _ = _ := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 hv.le
  have hvu : u=2*v := by dsimp [v]; ring
  have h6 : v*(v*moment v) ≤ 10 := by nlinarith only [h4,h5,hvu,hu1]
  have h7 : u * moment v ≤ 20 * z v := by
    apply (mul_le_mul_iff_right₀ hv).mp
    rw [hvu]
    nlinarith only [h6,h1]
  calc
    _ ≤ u*(moment v / z v) := mul_le_mul_of_nonneg_left (prime_le_moment hv) hu.le
    _ ≤ _ := by rw [← mul_div_assoc]; exact (div_le_iff₀ hz).mpr h7
end A069869Second


namespace A069869PrimeWeight

open Finset

private lemma div_le_factorial_factorization (N p : ℕ) (hp : p.Prime) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
  simpa only [pow_one] using (Finset.single_le_sum (f := fun i : ℕ => N / p ^ i)
    (fun _ _ => Nat.zero_le _) (show 1 ∈ Finset.Ico 1 (Nat.log p N + 2) by simp))

private lemma doubled_floor (N p : ℕ) (hp : 0 < p) (h : p ≤ N) :
    N ≤ 2 * (N / p) * p := by
  have hd : 1 ≤ N / p := Nat.div_pos h hp
  have hb : p ≤ p * (N / p) := by simpa using (Nat.mul_le_mul_left p hd)
  have hr := Nat.mod_lt N hp
  have he := Nat.mod_add_div N p
  calc N ≤ p * (N / p) + p * (N / p) := by omega
       _ = 2 * (N / p) * p := by ring

/-- Elementary uniform prime-weight bound used in both truncations of the single-point tail. -/
theorem log_prime_sum_le (N : ℕ) (hN : 0 < N) :
    (∑ p ∈ (range (N+1)).filter Nat.Prime, Real.log p / p) ≤ 2 * Real.log N := by
  let S := (range (N+1)).filter Nat.Prime
  have prime_le {p : ℕ} (hp : p ∈ S) : p.Prime ∧ p ≤ N := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨h2, Nat.lt_succ_iff.mp (mem_range.mp h1)⟩
  have hsub : S ⊆ N.factorial.factorization.support := by
    intro p hp
    obtain ⟨hpp,hpN⟩ := prime_le hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_factorial hpp.pos hpN, Nat.factorial_ne_zero N⟩
  have hsum : (∑ p ∈ S, (N.factorial.factorization p : ℝ) * Real.log p) ≤ Real.log N.factorial := by
    rw [Real.log_nat_eq_sum_factorization N.factorial, Finsupp.sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
  have hterm (p : ℕ) (hp : p ∈ S) :
      N * (Real.log p / p) ≤ 2 * ((N.factorial.factorization p : ℝ) * Real.log p) := by
    obtain ⟨hpp,hpN⟩ := prime_le hp
    have hp' : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hn : N ≤ 2 * (N.factorial.factorization p) * p :=
      (doubled_floor N p hpp.pos hpN).trans (Nat.mul_le_mul_right p
        (Nat.mul_le_mul_left 2 (div_le_factorial_factorization N p hpp)))
    have hn' : (N:ℝ) ≤ 2 * (N.factorial.factorization p : ℝ) * p := by exact_mod_cast hn
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp').mpr
    nlinarith only [mul_le_mul_of_nonneg_right hn' (Real.log_natCast_nonneg p)]
  have hlog : Real.log N.factorial ≤ (N:ℝ) * Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
    exact_mod_cast Nat.factorial_le_pow N
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < N by exact_mod_cast hN)).mp
  calc
    (N:ℝ) * (∑ p ∈ S, Real.log p / p) ≤ 2 * ∑ p ∈ S, (N.factorial.factorization p : ℝ) * Real.log p := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    _ ≤ (N:ℝ) * (2 * Real.log N) := by linarith only [hsum, hlog]

end A069869PrimeWeight


namespace A069869HitCount
open Finset
abbrev Triple := Fin 10 × Fin 10 × Fin 10

def lower : Finset Triple := ({1} : Finset (Fin 10)) ×ˢ ((univ.erase 0) ×ˢ (univ.erase 0))
def upper : Finset Triple := ({1} : Finset (Fin 10)) ×ˢ (({1,2,3,4} : Finset (Fin 10)) ×ˢ (univ.erase 0))

def hits {m : ℕ} (T : Finset Triple) (v : Fin m → Triple) : ℕ :=
  (univ.filter (fun i => v i ∈ T)).card

private theorem bound {m : ℕ} (T : Finset Triple) (k : ℕ) :
    2^m * (univ.filter (fun v : Fin m → Triple => hits T v ≤ k)).card ≤
       2^k * (∑ t : Triple, if t ∈ T then 1 else 2)^m := by
  classical
  let f := fun (t : Triple) => if t ∈ T then 1 else (2 : ℕ)
  have wt (v : Fin m → Triple) : (∏ i, f (v i)) = 2^(m - hits T v) := by
    change (∏ i, if v i ∈ T then 1 else (2 : ℕ)) = _
    rw [Finset.prod_ite]
    have hp := (univ : Finset (Fin m)).card_filter_add_card_filter_not (fun i => v i ∈ T)
    simp [hits] at hp ⊢
    omega
  have avg : (∑ v : Fin m → Triple, ∏ i, f (v i)) = (∑ t : Triple, f t)^m := by
    simpa only [Fintype.piFinset_univ, prod_const, card_univ, Fintype.card_fin] using
      (Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset Triple)) (fun _ t => f t)).symm
  let S := univ.filter (fun v : Fin m → Triple => hits T v ≤ k)
  calc
    2^m * S.card = ∑ _v ∈ S, 2^m := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ S, 2^k * ∏ i, f (v i) := by
      apply sum_le_sum
      intro v hv
      have h : hits T v ≤ k := (mem_filter.mp hv).2
      have h' : hits T v ≤ m := by simpa [hits] using card_filter_le (univ : Finset (Fin m)) (fun i => v i ∈ T)
      rw [wt, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ v : Fin m → Triple, 2^k * ∏ i, f (v i) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact subset_univ S
      · intro v hv _
        positivity
    _ = _ := by rw [← mul_sum, avg]

/-- Exact cardinality bounds for the two types of lower-tail deficiency, on an
array of independent uniform triples (first, second, and guard digits). -/
theorem deficiency (m k : ℕ) :
    2^m * (univ.filter (fun v : Fin m → Triple => hits lower v ≤ k)).card ≤ 2^k * 1919^m ∧
    2^m * (univ.filter (fun v : Fin m → Triple => hits upper v ≤ k)).card ≤ 2^k * 1964^m := by
  classical
  have hcard (S : Finset Triple) : (∑ t : Triple, if t ∈ S then 1 else (2:ℕ)) = S.card + 2*(1000-S.card) := by
    rw [sum_ite]
    simp [filter_not, Finset.card_sdiff_of_subset, Nat.mul_comm]
  have h₁ : (∑ t : Triple, if t ∈ lower then 1 else (2:ℕ)) = 1919 := by rw [hcard]; norm_num [lower, Finset.card_product]
  have h₂ : (∑ t : Triple, if t ∈ upper then 1 else (2:ℕ)) = 1964 := by rw [hcard]; norm_num [upper, Finset.card_product]; decide
  exact ⟨h₁ ▸ bound lower k, h₂ ▸ bound upper k⟩

end A069869HitCount

-- Disjoint word transport by ra-7; HitCount above by ra-lead.

namespace A069869Position
open Finset A069869HitCount

/-- Offset of the first digit, the next digit, or the guard digit in the block. -/
def delta (j : ℕ) (r : Fin 3) : ℕ := if r=0 then 0 else if r=1 then 1 else j+1

private theorem dlt (j : ℕ) (r : Fin 3) : delta j r < j+2 := by
  fin_cases r <;> simp [delta]

/-- m consecutive windows of j+2 digits starting at offset off. -/
def pos {m l : ℕ} (off j : ℕ) (hj : 1 ≤ j) (h : off+m*(j+2) ≤ l) :
    (Fin m × Fin 3) ↪ Fin l where
  toFun x := ⟨off+x.1.val*(j+2)+delta j x.2, by
    have h₁ := Nat.mul_le_mul_right (j+2) x.1.isLt
    have h₂ := dlt j x.2
    simp only [Nat.succ_mul] at h₁
    omega⟩
  inj' := by
    rintro ⟨i,r⟩ ⟨i',r'⟩ hv
    have he : off+i.val*(j+2)+delta j r = off+i'.val*(j+2)+delta j r' := congrArg Fin.val hv
    have h₁ := dlt j r
    have h₂ := dlt j r'
    have hi : i=i' := by
      apply Fin.ext
      rcases lt_trichotomy i.val i'.val with hlt|heq|hgt
      · have hh := Nat.mul_le_mul_right (j+2) hlt
        simp only [Nat.succ_mul] at hh
        omega
      · exact heq
      · have hh := Nat.mul_le_mul_right (j+2) hgt
        simp only [Nat.succ_mul] at hh
        omega
    subst i'
    have hd : delta j r = delta j r' := by omega
    have hr : r=r' := by fin_cases r <;> fin_cases r' <;> simp_all [delta] <;> omega
    subst r'; rfl

def sample {m l : ℕ} (e : (Fin m × Fin 3) ↪ Fin l) (w : Fin l → Fin 10) (i : Fin m) : Triple :=
  (w (e (i,0)),w (e (i,1)),w (e (i,2)))

/-- Unobserved coordinates can be chosen in at most 10^(l-3*m) ways. -/
theorem card_sample {l m : ℕ} (e : (Fin m × Fin 3) ↪ Fin l) (S : Finset (Fin m → Triple)) :
    (univ.filter (fun w : Fin l → Fin 10 => sample e w ∈ S)).card ≤ S.card * 10^(l-m*3) := by
  classical
  let W := univ.filter (fun w : Fin l → Fin 10 => sample e w ∈ S)
  let R := (Set.range e)ᶜ
  let f (w : W) : S × (R → Fin 10) := (⟨sample e w.val,(mem_filter.mp w.property).2⟩,fun z => w.val z.val)
  have hf : Function.Injective f := by
    intro w v hv
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ Set.range e
    · obtain ⟨⟨i,r⟩, rfl⟩ := hz
      have hp := congrArg (fun a : S × (R → Fin 10) => a.1.val i) hv
      change sample e w.val i = sample e v.val i at hp
      fin_cases r
      · exact congrArg Prod.fst hp
      · exact congrArg (fun t : Triple => t.2.1) hp
      · exact congrArg (fun t : Triple => t.2.2) hp
    · exact congrArg (fun a : S × (R → Fin 10) => a.2 ⟨z,hz⟩) hv
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,R,
    Fintype.card_compl_set,Fintype.card_range] using hc

/-- Deficiency bound for actual padded word digits in a block window family. -/
theorem window_bound (l m off j k : ℕ) (hj : 1 ≤ j) (h : off+m*(j+2) ≤ l) :
    let e := pos off j hj h
    2^m * (univ.filter (fun w : Fin l → Fin 10 => hits lower (sample e w) ≤ k)).card ≤
      2^k * 1919^m * 10^(l-m*3) ∧
    2^m * (univ.filter (fun w : Fin l → Fin 10 => hits upper (sample e w) ≤ k)).card ≤
      2^k * 1964^m * 10^(l-m*3) := by
  classical
  dsimp only
  let e := pos off j hj h
  have step (T : Finset Triple) (n : ℕ) (ht : 2^m * (univ.filter (fun v : Fin m → Triple => hits T v ≤ k)).card ≤ 2^k*n^m) :
      2^m * (univ.filter (fun w : Fin l → Fin 10 => hits T (sample e w) ≤ k)).card ≤ 2^k*n^m*10^(l-m*3) := by
    have hc := card_sample e (univ.filter (fun v : Fin m → Triple => hits T v ≤ k))
    simp only [mem_filter,mem_univ,true_and] at hc
    exact (Nat.mul_le_mul_left (2^m) hc).trans (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ht)
  exact ⟨step lower 1919 (deficiency m k).1,step upper 1964 (deficiency m k).2⟩
end A069869Position

namespace A069869Packing
open Finset A069869HitCount A069869Position

def nLow (h : ℕ) := 1000+40*h
def nTop (h : ℕ) := 11000+100*h
def start (h t : ℕ) := 1+(500+20*h)*t*(t+5)
def len (h : ℕ) := 20*h^3+660*h^2+12620*h+20001

theorem start_step (h t : ℕ) : start h t+nLow h*(t+1+2) = start h (t+1) := by unfold start nLow; ring

theorem start_mono (h : ℕ) : Monotone (start h) := by intro a b h'; unfold start; gcongr

theorem top_end (h : ℕ) (hh : 1 ≤ h) : start h (h-1)+nTop h*(h+2) = len h := by
  cases h with
  | zero => omega
  | succ h => simp only [Nat.succ_sub_one]; unfold start nTop len; ring

theorem low_end {h t l : ℕ} (ht : t<h-1) (hl : len h ≤ l) : start h t+nLow h*(t+1+2) ≤ l := by
  rw [start_step]
  have := start_mono h (show t+1 ≤ h-1 by omega)
  have := top_end h (by omega)
  omega

private theorem normalize (m k l c a : ℕ) (hh : m*3 ≤ l)
    (ha : 2^m*a ≤ 2^k*c^m*10^(l-m*3)) : (a:ℝ)/10^l ≤ 2^k*((c:ℝ)/2000)^m := by
  have H : (2:ℝ)^m*a ≤ (2:ℝ)^k*(c:ℝ)^m*10^(l-m*3) := by exact_mod_cast ha
  have he : (10:ℝ)^l = 10^(l-m*3)*(1000:ℝ)^m := by
    calc
      (10:ℝ)^l = 10^((l-m*3)+3*m) := by congr 1; omega
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  apply (div_le_iff₀ (by positivity)).2
  rw [he,div_pow]
  have hz : (2000:ℝ)^m = 2^m*(1000:ℝ)^m := by rw [←mul_pow]; norm_num
  rw [hz]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right H (show (0:ℝ) ≤ 1000^m by positivity)]

noncomputable def badLow (h l : ℕ) (hl : len h ≤ l) (i : Fin (h-1)) : Finset (Fin l → Fin 10) :=
  univ.filter fun w => hits lower (sample (pos (start h i.val) (i.val+1) (by omega) (low_end i.isLt hl)) w) ≤ 10

noncomputable def badTop (h l : ℕ) (hh : 1 ≤ h) (hl : len h ≤ l) : Finset (Fin l → Fin 10) :=
  univ.filter fun w => hits upper (sample (pos (start h (h-1)) h hh ((top_end h hh).le.trans hl)) w) ≤ 201

/-- Union of all deficient levels for one common word; no independence between levels needed. -/
theorem per_length (h l : ℕ) (hh : 1 ≤ h) (hl : len h ≤ l) :
    (((univ.biUnion (badLow h l hl) ∪ badTop h l hh hl).card : ℝ)/10^l) ≤
      h*2^10*(1919/2000:ℝ)^(nLow h)+2^201*(491/500:ℝ)^(nTop h) := by
  classical
  have lo (i : Fin (h-1)) : ((badLow h l hl i).card:ℝ)/10^l ≤ 2^10*(1919/2000:ℝ)^(nLow h) := by
    have he := low_end i.isLt hl
    have hm := Nat.mul_le_mul_left (nLow h) (show 3 ≤ i.val+1+2 by omega)
    apply normalize (nLow h) 10 l 1919 _ (by omega)
    exact (window_bound l (nLow h) (start h i.val) (i.val+1) 10 (by omega) he).1
  have hi : ((badTop h l hh hl).card:ℝ)/10^l ≤ 2^201*(491/500:ℝ)^(nTop h) := by
    have he := (top_end h hh).le.trans hl
    have hm := Nat.mul_le_mul_left (nTop h) (show 3 ≤ h+2 by omega)
    rw [show (491/500:ℝ) = 1964/2000 by norm_num]
    apply normalize (nTop h) 201 l 1964 _ (by omega)
    exact (window_bound l (nTop h) (start h (h-1)) h 201 hh he).2
  have hc := card_union_le (univ.biUnion (badLow h l hl)) (badTop h l hh hl)
  have hc' := card_biUnion_le (s := (univ : Finset (Fin (h-1)))) (t := badLow h l hl)
  have hn := hc.trans (Nat.add_le_add_right hc' _)
  push_cast at *
  calc
    _ ≤ ((∑ i, ((badLow h l hl i).card : ℝ))+((badTop h l hh hl).card:ℝ))/10^l := by gcongr; exact_mod_cast hn
    _ = (∑ i, ((badLow h l hl i).card : ℝ)/10^l)+((badTop h l hh hl).card:ℝ)/10^l := by rw [add_div,sum_div]
    _ ≤ (∑ _i : Fin (h-1), 2^10*(1919/2000:ℝ)^(nLow h))+2^201*(491/500:ℝ)^(nTop h) := add_le_add (sum_le_sum fun i _ => lo i) hi
    _ ≤ _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; rw [mul_assoc]; gcongr; exact_mod_cast Nat.sub_le h 1
end A069869Packing

-- Hit budget by ra-lead and encoding/count bound by lg-3.


/-! Scalar inequalities in ra-6's elementary weighted tail for A069869. -/
namespace A069869TailScalar

def B (h : ℕ) : ℕ := 10000 * (20*h^3 + 660*h^2 + 12620*h + 20001)

private theorem stepB (h : ℕ) (hh : 24 ≤ h) : B (h+1) ≤ 2 * B h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  unfold B
  ring_nf
  omega

private theorem costAux (h : ℕ) (hh : 25 ≤ h) :
    13500 * B h ^ 2 * (2*h+1) < 20*10^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have hB := stepB h (by omega)
    have hsq := Nat.pow_le_pow_left hB 2
    have hlin : 2*(h+1)+1 ≤ 2*(2*h+1) := by omega
    calc
      13500 * B (h+1)^2 * (2*(h+1)+1) ≤
          (13500 * (2*B h)^2) * (2*(2*h+1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) hlin
      _ = 8 * (13500 * B h^2 * (2*h+1)) := by ring
      _ < 8*(20*10^h) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 20*10^(h+1) := by rw [pow_succ]; omega

private theorem runsAux (h : ℕ) (hh : 24 ≤ h) : 10000 * B h ^ 2 < 10 ^ (2*h) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have hsq := Nat.pow_le_pow_left (stepB h hh) 2
    calc
      10000 * B (h+1)^2 ≤ 10000*(2*B h)^2 := Nat.mul_le_mul_left _ hsq
      _ = 4*(10000*B h^2) := by ring
      _ < 4*10^(2*h) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 10^(2*(h+1)) := by rw [Nat.mul_add, Nat.mul_one, pow_add]; omega

/-- Denominator-cleared bounds for outside splitting cost (< 1/50) and long
zero runs (< 1/1000), where the total bad mass bounds before comparison are
`270*B²*(2h+1)/n` and `10*B²/10^(2h)`, respectively. -/
theorem cost_and_run_budget (n h : ℕ) (hh : 24 ≤ h) (hn : 10^26 ≤ n)
    (hl : 20*10^h ≤ n) :
    13500 * B h ^ 2 * (2*h+1) < n ∧ 10000 * B h ^ 2 < 10 ^ (2*h) := by
  refine ⟨?_, runsAux h hh⟩
  rcases Nat.eq_or_lt_of_le hh with rfl | hlt
  · exact lt_of_lt_of_le (by decide : 13500 * B 24 ^ 2 * (2*24+1) < 10^26) hn
  · exact (costAux h (by omega)).trans_le hl

private theorem hitAux (h : ℕ) (hh : 24 ≤ h) :
    20000 * B h * h * 2^10 < 2^(50+2*h) ∧
    20000 * B h * 2^201 < 2^(275+2*h) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have hB := stepB h hh
    have hh' : h + 1 ≤ 2*h := by omega
    constructor
    · calc
        20000 * B (h+1) * (h+1) * 2^10 ≤ 20000 * (2 * B h) * (2*h) * 2^10 := by gcongr
        _ = 4*(20000 * B h * h * 2^10) := by ring
        _ < 4*2^(50+2*h) := Nat.mul_lt_mul_of_pos_left ih.1 (by decide)
        _ = 2^(50+2*(h+1)) := by rw [show 50+2*(h+1)=50+2*h+2 by omega,pow_add]; ring
    · calc
        20000 * B (h+1) * 2^201 ≤ 20000 * (2*B h) * 2^201 := by gcongr
        _ = 2*(20000 * B h * 2^201) := by ring
        _ < 2*2^(275+2*h) := Nat.mul_lt_mul_of_pos_left ih.2 (by decide)
        _ ≤ 2^(275+2*(h+1)) := by rw [show 275+2*(h+1)=275+2*h+2 by omega,pow_add 2 (275+2*h) 2]; omega

private theorem damp (q : ℝ) (d k m : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hk : d*k ≤ m) (hd : q^d ≤ 1/2) : q^m ≤ 1/(2^k) := by
  calc
    q^m ≤ q^(d*k) := pow_le_pow_of_le_one hq hq' hk
    _ = (q^d)^k := pow_mul _ _ _
    _ ≤ (1/2:ℝ)^k := by gcongr
    _ = _ := by rw [div_pow,one_pow]

/-- The aggregate hit-deficiency upper bound, summing the lower and top
windows over all admissible lengths, is strictly less than 1/1000. -/
theorem hit_budget (h : ℕ) (hh : 24 ≤ h) :
    10 * (B h : ℝ) * (h * 2^10 * (1919/2000 : ℝ)^(1000+40*h)
      + 2^201 * (491/500 : ℝ)^(11000+100*h)) < 1/1000 := by
  have h₁ := damp (1919/2000) 20 (50+2*h) (1000+40*h) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h₂ := damp (491/500) 40 (275+2*h) (11000+100*h) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have l : 20000*(B h : ℝ)*h*2^10 < 2^(50+2*h) := by exact_mod_cast (hitAux h hh).1
  have t : 20000*(B h : ℝ)*2^201 < 2^(275+2*h) := by exact_mod_cast (hitAux h hh).2
  have low : 20000*(B h : ℝ)*h*2^10 * (1919/2000 : ℝ)^(1000+40*h) < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (by positivity))
    rw [mul_one_div]; exact (div_lt_one (by positivity)).2 l
  have top : 20000*(B h : ℝ)*2^201 * (491/500 : ℝ)^(11000+100*h) < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (by positivity))
    rw [mul_one_div]; exact (div_lt_one (by positivity)).2 t
  linarith only [low, top]

end A069869TailScalar


namespace A069869PrimeWord

abbrev Word (l : ℕ) := Fin l → Fin 10

def ds (p : ℕ) := (Nat.digits 10 p).reverse

def encode (l p : ℕ) : Word l := fun i => ⟨(ds p)[i.val]! % 10, Nat.mod_lt _ (by decide)⟩

theorem encode_digits (l p : ℕ) (hl : (ds p).length=l) :
    List.ofFn (fun i : Fin l => (encode l p i).val) = ds p := by
  apply List.ext_getElem
  · simp [hl]
  · intro i ha hb
    simp only [List.getElem_ofFn, encode]
    rw [getElem!_pos (ds p) i hb]
    apply Nat.mod_eq_of_lt
    apply Nat.digits_lt_base (by decide : 1<10)
    exact List.mem_reverse.mp (show (ds p)[i] ∈ (Nat.digits 10 p).reverse from List.getElem_mem hb)

theorem inj_same {l p q : ℕ} (hp : (ds p).length=l) (hq : (ds q).length=l)
    (he : encode l p = encode l q) : p=q := by
  have h : ds p=ds q := by rw [← encode_digits l p hp, ← encode_digits l q hq, he]
  calc
    p = Nat.ofDigits 10 (Nat.digits 10 p) := (Nat.ofDigits_digits 10 p).symm
    _ = Nat.ofDigits 10 (Nat.digits 10 q) := by
      simpa only [ds, List.reverse_reverse] using congrArg (fun z : List ℕ => Nat.ofDigits 10 z.reverse) h
    _ = q := Nat.ofDigits_digits 10 q

/-- A set of positive integers of the same digit length, with no multiplicity and
with encodings in B. This stronger form specializes to any filtered prime set. -/
theorem mass (l : ℕ) (S : Finset ℕ) (B : Finset (Word l)) (W : ℕ → ℝ)
    (hL : ∀ p ∈ S, (ds p).length=l) (hp : ∀ p ∈ S, 0<p)
    (hB : ∀ p ∈ S, encode l p ∈ B) (hW : ∀ p ∈ S, W p ≤ 1/(p:ℝ)) :
    (∑ p ∈ S, W p) ≤ 10 * (B.card:ℝ)/(10:ℝ)^l := by
  classical
  have hCard : S.card ≤ B.card := Finset.card_le_card_of_injOn (encode l) hB (fun p hp q hq he => inj_same (hL p hp) (hL q hq) he)
  have each (p : ℕ) (hm : p ∈ S) : W p ≤ 10/(10:ℝ)^l := by
    apply (hW p hm).trans
    have hz : 0<p := hp p hm
    have h := Nat.base_pow_length_digits_le 10 p (by decide) hz.ne'
    have he : (Nat.digits 10 p).length=l := by simpa [ds] using hL p hm
    rw [he] at h
    rw [div_le_div_iff₀ (by exact_mod_cast hz) (by positivity)]
    simpa only [one_mul] using (show (10:ℝ)^l ≤ 10*p by exact_mod_cast h)
  calc
    _ ≤ ∑ _p ∈ S, 10/(10:ℝ)^l := Finset.sum_le_sum each
    _ = 10*(S.card:ℝ)/10^l := by simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 10 hCard) (by positivity)

end A069869PrimeWord

namespace A069869BadHit
open Finset A069869Packing A069869PrimeWord

/-- Detect a deficient family of actual windows in the canonical encoding of p. -/
def Bad (h : ℕ) (p : ℕ) : Prop :=
    ∃ hh : 1 ≤ h, ∃ hl : len h ≤ (ds p).length,
      encode (ds p).length p ∈ univ.biUnion (badLow h (ds p).length hl) ∪ badTop h (ds p).length hh hl

open Classical in
/-- Aggregate the bad-hit mass on a genuine finite set of positive integers (in particular, primes). -/
theorem bad_mass (h : ℕ) (hh : 24 ≤ h) (P : Finset ℕ) (W : ℕ → ℝ)
    (hp : ∀ p ∈ P, 0 < p) (hW : ∀ p ∈ P, W p ≤ 1/(p:ℝ))
    (hLen : ∀ p ∈ P, (ds p).length ≤ A069869TailScalar.B h) :
    ∑ p ∈ P with Bad h p, W p < 1/1000 := by
  classical
  let S := P.filter (Bad h)
  let I := Icc (len h) (A069869TailScalar.B h)
  let U : ℝ := h*2^10*(1919/2000:ℝ)^(nLow h)+2^201*(491/500:ℝ)^(nTop h)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hf : ∀ p ∈ S, (ds p).length ∈ I := by
    intro p hm
    have hm' := mem_filter.mp hm
    obtain ⟨_,hl,_⟩ := hm'.2
    exact mem_Icc.mpr ⟨hl,hLen p hm'.1⟩
  have each (l : ℕ) (hl : l ∈ I) :
      (∑ p ∈ S.filter (fun p => (ds p).length = l), W p) ≤ 10*U := by
    let bs := univ.biUnion (badLow h l (mem_Icc.mp hl).1) ∪ badTop h l (by omega) (mem_Icc.mp hl).1
    let F := S.filter (fun p => (ds p).length=l)
    have X (p : ℕ) (hm : p ∈ F) : p ∈ P ∧ Bad h p ∧ (ds p).length=l := by simpa [F,S,and_assoc] using hm
    have hb (p : ℕ) (hm : p ∈ F) : encode l p ∈ bs := by
      obtain ⟨_,⟨_,_,hw⟩,he⟩ := X p hm
      subst l
      exact hw
    have hx := mass l F bs W (fun p hm => (X p hm).2.2) (fun p hm => hp p (X p hm).1) hb (fun p hm => hW p (X p hm).1)
    have hw := per_length h l (by omega) (mem_Icc.mp hl).1
    change (bs.card : ℝ)/10^l ≤ U at hw
    change (∑ p ∈ F, W p) ≤ _
    exact hx.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hw (by norm_num))
  have hc : I.card ≤ A069869TailScalar.B h := by
    change (Icc (len h) (A069869TailScalar.B h)).card ≤ _
    rw [Nat.card_Icc]
    have hpos : 0 < len h := by unfold len; positivity
    omega
  calc
    ∑ p ∈ S, W p = ∑ l ∈ I, ∑ p ∈ S.filter (fun p => (ds p).length=l), W p := (sum_fiberwise_of_maps_to hf W).symm
    _ ≤ ∑ _l ∈ I, 10*U := sum_le_sum each
    _ = (I.card:ℝ)*(10*U) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A069869TailScalar.B h:ℝ)*(10*U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = 10*(A069869TailScalar.B h:ℝ)*U := by ring
    _ < _ := A069869TailScalar.hit_budget h hh
end A069869BadHit


namespace A069869ZeroRun
abbrev Word (l : ℕ) := Fin l → Fin 10
/-- After skipping `s` positions, count leading zeros, looking at most `j` digits. -/
def run : (l s j : ℕ) → Word l → ℕ
  | 0, _, _, _ => 0
  | l+1, s+1, j, w => run l s j (Fin.tail w)
  | _+1, 0, 0, _ => 0
  | l+1, 0, j+1, w => if w 0 = 0 then run l 0 j (Fin.tail w) + 1 else 0

private theorem split {l : ℕ} (f : Word (l+1) → ℕ) :
    (∑ w, f w) = ∑ v : Word l, ∑ d : Fin 10, f (Fin.cons d v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (l+1) => Fin 10)).sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Pointwise-in-position first moment, with all denominators cleared. -/
theorem firstMoment (l s j : ℕ) :
    10 * (∑ w : Word l, 10 ^ run l s j w) ≤ (10 + 9*j) * 10^l := by
  induction l generalizing s j with
  | zero => simp [run, Word]
  | succ l ih =>
    rw [split]
    cases s with
    | succ s =>
      simp only [run, Fin.tail_cons, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have h := ih s j
      rw [pow_succ]
      nlinarith
    | zero =>
      cases j with
      | zero => simp [run, Word, pow_succ, Nat.mul_comm]
      | succ j =>
        have head (v : Word l) : (∑ d : Fin 10, 10 ^ run (l+1) 0 (j+1) (Fin.cons d v)) = 9 + 10*(10^run l 0 j v) := by
          simp [run, Fin.sum_univ_succ, pow_succ] <;> ring
        simp_rw [head]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Word, Fintype.card_fun, Fintype.card_fin]
        have h := ih 0 j
        rw [pow_succ]
        nlinarith

def total (l j : ℕ) (w : Word l) : ℕ :=
  ∑ i : Fin l, 10 ^ run l (i.val + 1) j w

/-- Markov bound, cleared denominators; `9*total > n/3` is the discarded cost event. -/
theorem costMarkov (l j n : ℕ) :
    10 * ((Finset.univ : Finset (Word l)).filter (fun w => n < 27 * total l j w)).card * n ≤
      27 * l * (10+9*j) * 10^l := by
  classical
  let S := (Finset.univ : Finset (Word l)).filter (fun w => n < 27 * total l j w)
  change 10 * S.card * n ≤ _
  have hs : S.card * n ≤ 27 * (∑ w : Word l, total l j w) := by
    calc
      S.card * n = ∑ _w ∈ S, n := by simp
      _ ≤ ∑ w ∈ S, 27 * total l j w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2.le
      _ ≤ ∑ w : Word l, 27 * total l j w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (by simp)
      _ = _ := by rw [Finset.mul_sum]
  have ht : 10 * (∑ w : Word l, total l j w) ≤ l * ((10+9*j)*10^l) := by
    unfold total
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin l, ((10+9*j)*10^l) := Finset.sum_le_sum fun i _ => firstMoment l (i.val+1) j
      _ = _ := by simp
  calc
    10*S.card*n = 10*(S.card*n) := by ring
    _ ≤ 10*(27*(∑ w : Word l, total l j w)) := Nat.mul_le_mul_left _ hs
    _ = 27*(10*(∑ w : Word l, total l j w)) := by ring
    _ ≤ 27*(l*((10+9*j)*10^l)) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

private theorem oneStart (l s j : ℕ) :
    10^j * (∑ w : Word l, if j ≤ run l s j w then (1:ℕ) else 0) ≤ 10^l := by
  induction l generalizing s j with
  | zero => cases j <;> simp [run, Word]
  | succ l ih =>
    rw [split]
    cases s with
    | succ s =>
      simp only [run, Fin.tail_cons, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      change 10^j * (10 * (∑ w : Word l, if j ≤ run l s j w then (1:ℕ) else 0)) ≤ 10^(l+1)
      simpa only [pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using Nat.mul_le_mul_left 10 (ih s j)
    | zero =>
      cases j with
      | zero => simp [run, Word, pow_succ, Nat.mul_comm]
      | succ j =>
        have head (v : Word l) : (∑ d : Fin 10, if j+1 ≤ run (l+1) 0 (j+1) (Fin.cons d v) then (1:ℕ) else 0) = if j ≤ run l 0 j v then 1 else 0 := by
          by_cases h : j ≤ run l 0 j v
          · have row (d : Fin 10) : (if j+1 ≤ run (l+1) 0 (j+1) (Fin.cons d v) then (1:ℕ) else 0) = if d=0 then 1 else 0 := by
              by_cases hd : d=0 <;> simp [run, h, hd]
            simp_rw [row]
            simp [h]
          · have row (d : Fin 10) : (if j+1 ≤ run (l+1) 0 (j+1) (Fin.cons d v) then (1:ℕ) else 0) = 0 := by
              by_cases hd : d=0 <;> simp [run,h,hd]
            simp_rw [row]
            simp [h]
        simp_rw [head]
        simpa only [pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using Nat.mul_le_mul_left 10 (ih 0 j)

/-- At most a fraction `l/10^j` of all padded words contain a run of `j` zeros. -/
theorem longRunCard (l j : ℕ) :
    10^j * ((Finset.univ : Finset (Word l)).filter (fun w => ∃ i : Fin l, j ≤ run l i.val j w)).card ≤
      l * 10^l := by
  classical
  let row (i : Fin l) := (Finset.univ : Finset (Word l)).filter (fun w => j ≤ run l i.val j w)
  have part (i : Fin l) : 10^j * (row i).card ≤ 10^l := by
    simpa [row, Finset.sum_boole] using oneStart l i.val j
  have hu : ((Finset.univ : Finset (Word l)).filter (fun w => ∃ i : Fin l, j ≤ run l i.val j w)) = Finset.univ.biUnion row := by
    ext w
    simp [row]
  rw [hu]
  calc
    _ ≤ 10^j * (∑ i : Fin l, (row i).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i : Fin l, 10^j*(row i).card := Finset.mul_sum ..
    _ ≤ ∑ _i : Fin l, 10^l := Finset.sum_le_sum fun i _ => part i
    _ = _ := by simp

end A069869ZeroRun


namespace A069869ZeroMass
open A069869ZeroRun A069869TailScalar

noncomputable def costMass (l j n : ℕ) : ℝ :=
  10 * (((Finset.univ : Finset (Word l)).filter (fun w => n < 27*total l j w)).card : ℝ) / 10^l
noncomputable def runMass (l j : ℕ) : ℝ :=
  10 * (((Finset.univ : Finset (Word l)).filter (fun w => ∃ i : Fin l, j ≤ run l i.val j w)).card : ℝ) / 10^l

private theorem aggregate (b : ℕ) (f : ℕ → ℝ) (d c : ℝ) (hc : 0 ≤ c)
    (hp : ∀ l : ℕ, f l * d ≤ c * l) :
    (∑ l ∈ Finset.Icc 1 b, f l) * d ≤ c * (b:ℝ)^2 := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _l ∈ Finset.Icc 1 b, c*b := Finset.sum_le_sum fun l hl => (hp l).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hl).2) hc)
    _ = _ := by simp [Nat.card_Icc] <;> ring

/-- Both bounds hold over *all* positive lengths up to B; no use of prime distribution. -/
theorem budget (n h : ℕ) (hh : 24 ≤ h) (hn : 10^26 ≤ n) (hl : 20*10^h ≤ n) :
    (∑ l ∈ Finset.Icc 1 (B h), costMass l (2*h) n) < 1/50 ∧
    (∑ l ∈ Finset.Icc 1 (B h), runMass l (2*h)) < 1/1000 := by
  classical
  obtain ⟨bc, br⟩ := cost_and_run_budget n h hh hn hl
  have cn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cr : (13500:ℝ) * (B h:ℝ)^2 * ((2:ℝ)*h+1) < n := by exact_mod_cast bc
  have rr : (10000:ℝ) * (B h:ℝ)^2 < (10:ℝ)^(2*h) := by exact_mod_cast br
  constructor
  · have ho := aggregate (B h) (fun l => costMass l (2*h) n) (n:ℝ) (270*(2*(h:ℝ)+1)) (by positivity) (by
      intro l
      unfold costMass
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hc : 10 * (((Finset.univ : Finset (Word l)).filter (fun w => n < 27*total l (2*h) w)).card : ℝ) * n ≤ 27*l*(10+9*(2*(h:ℝ)))*(10:ℝ)^l := by exact_mod_cast costMarkov l (2*h) n
      refine hc.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith only [mul_nonneg (Nat.cast_nonneg l : 0 ≤ (l:ℝ)) (Nat.cast_nonneg h : 0 ≤ (h:ℝ))])
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<50)).2
    by_contra! H
    have hh' := mul_le_mul_of_nonneg_right H cn.le
    nlinarith only [ho, cr, hh']
  · have ho := aggregate (B h) (fun l => runMass l (2*h)) ((10:ℝ)^(2*h)) 10 (by norm_num) (by
      intro l
      unfold runMass
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hc : (10:ℝ)^(2*h)*(((Finset.univ : Finset (Word l)).filter (fun w => ∃ i : Fin l, 2*h ≤ run l i.val (2*h) w)).card : ℝ) ≤ l*(10:ℝ)^l := by exact_mod_cast longRunCard l (2*h)
      nlinarith only [hc])
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<1000)).2
    by_contra! H
    have hh' := mul_le_mul_of_nonneg_right H (show 0 ≤ (10:ℝ)^(2*h) by positivity)
    nlinarith only [ho,rr,hh']

end A069869ZeroMass


namespace A069869Bridge

/-- Zero-based indexing: `repunit j` is the (j+1)-digit repunit. -/
def repunit : ℕ → ℕ
  | 0 => 1
  | j+1 => 10 * repunit j + 1

/-- Eleven copies of each of the first h repunits (largest denomination first). -/
def lowerCoins : ℕ → List ℕ
  | 0 => []
  | h+1 => List.replicate 11 (repunit h) ++ lowerCoins h

def covers (coins : List ℕ) : Prop :=
  ∀ n ≤ coins.sum, ∃ chosen : List ℕ, chosen.Sublist coins ∧ chosen.sum = n

private theorem addCoin {xs : List ℕ} (hc : covers xs) {v : ℕ} (hv : v ≤ xs.sum + 1) :
    covers (v :: xs) := by
  intro n hn
  simp only [List.sum_cons] at hn
  by_cases hs : n ≤ xs.sum
  · obtain ⟨ys, hys, hy⟩ := hc n hs
    exact ⟨ys, hys.cons v, hy⟩
  · obtain ⟨ys, hys, hy⟩ := hc (n-v) (by omega)
    exact ⟨v::ys, hys.cons₂ v, by simp only [List.sum_cons, hy]; omega⟩

private theorem addCopies {xs : List ℕ} (hc : covers xs) {v : ℕ} (hv : v ≤ xs.sum + 1)
    (k : ℕ) : covers (List.replicate k v ++ xs) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    apply addCoin ih
    rw [List.sum_append]
    omega

private theorem lower_bound (h : ℕ) : repunit h ≤ (lowerCoins h).sum + 1 := by
  cases h with
  | zero => decide
  | succ h =>
    change 10 * repunit h + 1 ≤ (List.replicate 11 (repunit h) ++ lowerCoins h).sum + 1
    rw [List.sum_append, List.sum_replicate, nsmul_eq_mul]
    omega

private theorem lower_covers (h : ℕ) : covers (lowerCoins h) := by
  induction h with
  | zero =>
    intro n hn
    have hn' : n = 0 := by simpa [lowerCoins] using hn
    exact ⟨[], List.Sublist.refl [], hn'.symm⟩
  | succ h ih => exact addCopies ih (lower_bound h) 11

/-- All sums through the total are realizable by a sublist. `h=H-1` in
one-based notation: eleven copies of R₁,…,R_{H−1}, and k copies of R_H.
There is no lower bound needed on k. A sublist never spends the same coin twice. -/
theorem repunit_subset_interval (h k : ℕ) :
    ∀ n ≤ (List.replicate k (repunit h) ++ lowerCoins h).sum,
      ∃ chosen : List ℕ, chosen.Sublist (List.replicate k (repunit h) ++ lowerCoins h) ∧
        chosen.sum = n := addCopies (lower_covers h) (lower_bound h) k

end A069869Bridge

namespace A069869Merge

abbrev Block := ℕ+ ⊕ ℕ+

def word (ps : List ℕ) : List ℕ := ps.flatMap fun p => (Nat.digits 10 p).reverse

def base : List Block → List ℕ
  | [] => []
  | .inl x :: t => x.val :: base t
  | .inr y :: t => 1 :: y.val :: base t

def coupons : List Block → List ℕ
  | [] => []
  | .inl _ :: t => coupons t
  | .inr y :: t => (10^(Nat.digits 10 y.val).length - 1) :: coupons t

private theorem prependMerged (y : ℕ) (ps qs : List ℕ) (h : word ps = word qs) :
    word ((y + 10^(Nat.digits 10 y).length) :: ps) = word (1 :: y :: qs) := by
  have h' := (Nat.digits_append_digits (b:=10) (n:=y) (m:=1) (by decide)).symm
  rw [mul_one] at h'
  simp only [word, List.flatMap_cons] at h ⊢
  rw [h', List.reverse_append, List.append_assoc, h]

/-- Keeping or merging each optional block [1,Y] realizes precisely the selected gains,
while retaining the actual decimal digit word and positivity of every part. -/
theorem realize (bs : List Block) {s : List ℕ} (hs : s.Sublist (coupons bs)) :
    ∃ ps : List ℕ, (∀ x ∈ ps, 0 < x) ∧ ps.sum = (base bs).sum + s.sum ∧ word ps = word (base bs) := by
  induction bs generalizing s with
  | nil => cases hs; exact ⟨[], by simp, by simp [base], rfl⟩
  | cons b bs ih =>
    cases b with
    | inl x =>
      obtain ⟨ps,hp,he,hw⟩ := ih hs
      refine ⟨x.val :: ps, ?_, ?_, ?_⟩
      · simpa using hp
      · simp only [base, List.sum_cons, he]; omega
      · simpa only [base, word, List.flatMap_cons] using congrArg ((Nat.digits 10 x.val).reverse ++ ·) hw
    | inr y =>
      change s.Sublist ((10^(Nat.digits 10 y.val).length - 1) :: coupons bs) at hs
      cases hs with
      | cons _ ht =>
        obtain ⟨ps,hp,he,hw⟩ := ih ht
        refine ⟨1 :: y.val :: ps, ?_, ?_, ?_⟩
        · simpa using hp
        · simp only [base, List.sum_cons, he]; omega
        · simp only [base, word, List.flatMap_cons] at hw ⊢; rw [hw]
      | cons_cons _ ht =>
        obtain ⟨ps,hp,he,hw⟩ := ih ht
        let D := 10^(Nat.digits 10 y.val).length
        have hD : 0 < D := by dsimp [D]; positivity
        refine ⟨(y.val+D) :: ps, ?_, ?_, prependMerged _ _ _ hw⟩
        · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨by omega,hp⟩
        · simp only [base, List.sum_cons, he]; dsimp [D] at *; omega

end A069869Merge

namespace A069869Coupon
open A069869Merge A069869Bridge

/-- Grouped integer denominations, highest to lowest. Windows arrive in the opposite order. -/
def coins (h k : ℕ) := List.replicate k (repunit h) ++ lowerCoins h

private lemma sum9 (xs : List ℕ) : (xs.map (9 * ·)).sum = 9 * xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.mul_add]

private lemma toConcat (L : List ℕ) : Nat.ofDigits 10 (word L).reverse % 9 = L.sum % 9 := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    change Nat.ofDigits 10 (((Nat.digits 10 x).reverse ++ word t).reverse) % 9 = _
    rw [List.reverse_append, List.reverse_reverse, Nat.ofDigits_append, Nat.ofDigits_digits]
    have h10 : 10 ^ (word t).reverse.length % 9 = 1 := by rw [Nat.pow_mod]; simp
    rw [Nat.add_mod, Nat.mul_mod, h10, one_mul, ih, List.sum_cons, Nat.add_comm, Nat.add_mod x]
    omega

/-- Turn fairly grouped hit counts into an actual prime partition; no user-supplied residue
of the base cost and no user-supplied chosen subset. One-based top length = h+1. -/
theorem from_inventory (bs : List Block) (n p h k : ℕ)
    (hp : p.Prime) (hword : word (base bs) = (Nat.digits 10 p).reverse)
    (hmod : p % 9 = n % 9) (hs : (base bs).sum ≤ n)
    (hb : n ≤ (base bs).sum + 9 * (coins h k).sum)
    (hinv : (((coins h k).map (9 * ·)).reverse).Sublist (coupons bs)) :
    ∃ ps : List ℕ, (∀ x ∈ ps, 0 < x) ∧ ps.sum = n ∧
      Nat.Prime (Nat.ofDigits 10 ((ps.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse)) := by
  have hm := toConcat (base bs)
  rw [hword,List.reverse_reverse,Nat.ofDigits_digits,hmod] at hm
  have he : n = (base bs).sum + 9 * ((n-(base bs).sum)/9) := by omega
  obtain ⟨ss,hsub,hsum⟩ := repunit_subset_interval h k ((n-(base bs).sum)/9) (by change _ ≤ (coins h k).sum; omega)
  have ht := (hsub.map (9 * ·)).reverse
  obtain ⟨ps,hpos,hns,hw⟩ := realize bs (ht.trans hinv)
  rw [List.sum_reverse, sum9, hsum, ← he] at hns
  refine ⟨ps,hpos,hns,?_⟩
  change Nat.Prime (Nat.ofDigits 10 (word ps).reverse)
  simpa only [hw,hword,List.reverse_reverse,Nat.ofDigits_digits] using hp
end A069869Coupon


namespace A069869Gap

def digitWord (L : List ℕ) : List ℕ := L.flatMap (fun m => (Nat.digits 10 m).reverse)
def runAfter (ds : List ℕ) (i : Fin ds.length) : ℕ := ((ds.drop (i.val+1)).takeWhile (· = 0)).length
def cost (ds : List ℕ) : ℕ := 9 * ∑ i : Fin ds.length, 10 ^ runAfter ds i
private def zeros (ds : List ℕ) := (ds.takeWhile (· = 0)).length

private lemma cost_cons (d : ℕ) (ds : List ℕ) : cost (d::ds) = 9 * 10 ^ zeros ds + cost ds := by
  unfold cost
  change 9 * (∑ i : Fin (ds.length + 1), 10 ^ runAfter (d::ds) i) = _
  rw [Fin.sum_univ_succ (fun i : Fin (ds.length + 1) => (10 : ℕ)^runAfter (d::ds) i), Nat.mul_add]
  rfl

private lemma extend {c : ℕ} (hc : 0 < c) : (Nat.digits 10 (c*10)).reverse = (Nat.digits 10 c).reverse ++ [0] := by
  rw [Nat.digits_def' (b := 10) (by decide) (Nat.mul_pos hc (by decide))]
  simp

private theorem go (ds : List ℕ) (bound : ∀ d ∈ ds, d < 10) (c : ℕ) (hc : 0 < c) :
    ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ digitWord L = (Nat.digits 10 c).reverse ++ ds ∧ L.sum ≤ c * 10^zeros ds + cost ds := by
  induction ds generalizing c with
  | nil => exact ⟨[c], by simpa using hc, by simp [digitWord], by simp [zeros,cost]⟩
  | cons d ds ih =>
    have hd := bound d (by simp)
    have bound' : ∀ x ∈ ds, x < 10 := fun x hx => bound x (by simp [hx])
    by_cases h : d=0
    · subst d
      obtain ⟨L,hL,hw,hs⟩ := ih bound' (c*10) (by positivity)
      refine ⟨L,hL,?_,?_⟩
      · simpa [extend hc,List.append_assoc] using hw
      · have hz : zeros (0::ds) = zeros ds + 1 := by simp [zeros]
        rw [hz, pow_succ, cost_cons]
        rw [show c * (10 ^ zeros ds * 10) = c * 10 * 10 ^ zeros ds by ring]
        omega
    · obtain ⟨L,hL,hw,hs⟩ := ih bound' d (Nat.pos_of_ne_zero h)
      refine ⟨c::L, by simpa using And.intro hc hL, ?_, ?_⟩
      · have hdig := Nat.digits_of_lt 10 d h hd
        change (Nat.digits 10 c).reverse ++ digitWord L = _
        simp [hw,hdig]
      · have hz : zeros (d::ds) = 0 := by simp [zeros,h]
        rw [hz,pow_zero,mul_one,cost_cons,List.sum_cons]
        have := Nat.mul_le_mul_right (10^zeros ds) (show d ≤ 9 by omega)
        omega

theorem segment : ∀ ds : List ℕ, ds ≠ [] → (∀ d ∈ ds, d < 10) → ds.head? ≠ some 0 →
    ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ digitWord L = ds ∧ L.sum ≤ cost ds := by
  rintro (_ | ⟨d,ds⟩) hn bound hhead
  · contradiction
  · have hd : d ≠ 0 := by simpa using hhead
    have hd9 := bound d (by simp)
    obtain ⟨L,hL,hw,hs⟩ := go ds (fun x hx => bound x (by simp [hx])) d (Nat.pos_of_ne_zero hd)
    refine ⟨L,hL,by simpa [Nat.digits_of_lt 10 d hd hd9] using hw,?_⟩
    rw [cost_cons]
    have := Nat.mul_le_mul_right (10^zeros ds) (show d ≤ 9 by omega)
    omega
end A069869Gap


namespace A069869OrderedStarts

def start (off j : ℕ) {m : ℕ} (i : Fin m) : ℕ := off + i.val * (j+2)

lemma geometry {off j m l : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m)
    (hl : off + m*(j+2) ≤ l) :
    (∀ i : Fin m, start off j i + (j+1) < l) ∧
    StrictMono (fun i : Fin m => start off j i) := by
  constructor
  · intro i
    unfold start
    have hi : i.val + 1 ≤ m := by omega
    have hmul := Nat.mul_le_mul_right (j+2) hi
    nlinarith [hmul]
  · intro i i' hii
    unfold start
    have hmul := Nat.mul_lt_mul_of_pos_right hii (by omega : 0 < j+2)
    nlinarith [hmul]
end A069869OrderedStarts


namespace A069869Capacity
open A069869Bridge A069869Coupon
lemma repunit_formula (h : ℕ) : 9 * repunit h + 1 = 10^(h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ _ (h+1), ← ih]
    change 9 * (10 * repunit h + 1) + 1 = _
    ring

lemma capacity {h k n : ℕ} (hn : n ≤ k * (10^(h+1) - 1)) : n ≤ 9 * (coins h k).sum := by
  rw [← repunit_formula h, Nat.add_sub_cancel] at hn
  rw [coins, List.sum_append, List.sum_replicate]
  simp only [nsmul_eq_mul, Nat.cast_id]
  calc n ≤ k * (9 * repunit h) := hn
    _ = 9 * (k * repunit h) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 9 (Nat.le_add_right _ _)

lemma lower_cost (h : ℕ) : (∑ i ∈ Finset.range h, 11*(1+10^(i+1))) ≤ 2*10^(h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hpos : 10 ≤ (10:ℕ)^(h+1) := by rw [pow_succ]; have := Nat.one_le_pow h 10 (by decide); omega
    rw [Finset.sum_range_succ, pow_succ _ (h+1)]
    omega

/-- Choose exactly the ceiling of n/(10^(h+1)-1). Even counting each lower
optional block at 1+10^j, the base costs consume at most two thirds of n. -/
theorem budget (h n : ℕ) (hmin : 20*10^(h+1) ≤ n) (hmax : n < 200*10^(h+1))
    (hT : 1000 ≤ (10:ℕ)^(h+1)) :
    let T := 10^(h+1)
    let k := (n-1)/(T-1)+1
    k ≤ 201 ∧ n ≤ 9*(coins h k).sum ∧
      3*((∑ i ∈ Finset.range h, 11*(1+10^(i+1))) + k*(1+T/2)) ≤ 2*n := by
  let T := (10:ℕ)^(h+1)
  let D := T-1
  let q := (n-1)/D
  let k := q+1
  change k ≤ 201 ∧ n ≤ 9*(coins h k).sum ∧ _
  have hm : 20*T ≤ n := hmin
  have hM : n < 200*T := hmax
  have hbig : 1000 ≤ T := hT
  have hD : D+1=T := by dsimp [D]; omega
  have hq : q*D ≤ n-1 := by simpa only [q,Nat.mul_comm] using Nat.div_mul_le_self (n-1) D
  have hdiv := Nat.mod_add_div (n-1) D
  have hrem := Nat.mod_lt (n-1) (show 0<D by omega)
  have hkD : k*D=q*D+D := by dsimp [k]; ring
  have hkT : k*T=k*D+k := by rw [←hD]; ring
  have hcap : n ≤ k*D := by change (n-1)%D+D*q = n-1 at hdiv; rw [Nat.mul_comm D q] at hdiv; omega
  have hqsmall : q ≤ 200 := by
    by_contra! hc
    have hz := Nat.mul_le_mul_right D hc
    omega
  have hks : k ≤ 201 := by dsimp [k]; omega
  have hkDupper : k*D ≤ n + D := by omega
  refine ⟨hks,capacity hcap,?_⟩
  change 3*(_ + k*(1+T/2)) ≤ 2*n
  have hlow : (∑ i ∈ Finset.range h, 11*(1+10^(i+1))) ≤ 2*T := lower_cost h
  have hev : 2*(T/2) ≤ T := by omega
  have hz := Nat.mul_le_mul_left k hev
  rw [show k*(2*(T/2)) = 2*(k*(T/2)) by ring] at hz
  rw [Nat.mul_add k 1 (T/2), Nat.mul_one]
  omega
end A069869Capacity


namespace A069869Payload

/-- Decode a positive big-endian payload with its exact canonical length, and the strict
half-scale bound needed to budget the special top group (leading digit 1 through 4). -/
theorem decode (d : ℕ) (ds : List ℕ) (hd : 0<d) (hbound : ∀ x ∈ d::ds, x<10) :
    ∃ y : ℕ+, (Nat.digits 10 y.val).reverse = d::ds ∧
      (Nat.digits 10 y.val).length = ds.length+1 ∧ y.val < 10^(ds.length+1) ∧
      (d≤4 → 2*y.val < 10^(ds.length+1)) := by
  let y : ℕ := Nat.ofDigits 10 (d::ds).reverse
  have he : y = Nat.ofDigits 10 ds.reverse + 10^ds.length*d := Nat.ofDigits_reverse_cons ds d
  have hy : 0 < y := by rw [he]; positivity
  have hb : ∀ x ∈ (d::ds).reverse, x<10 := fun x hx => hbound x (List.mem_reverse.mp hx)
  have hw : Nat.digits 10 y = (d::ds).reverse := Nat.digits_ofDigits 10 (by decide) _ hb (by simp [Nat.ne_of_gt hd])
  refine ⟨⟨y,hy⟩,by simp [hw],by simp [hw],?_,?_⟩
  · simpa [y] using Nat.ofDigits_lt_base_pow_length (by decide : 1<10) hb
  · change d≤4 → 2*y < _
    intro ht
    have htail : Nat.ofDigits 10 ds.reverse < 10^ds.length := by
      simpa using Nat.ofDigits_lt_base_pow_length (by decide : 1<10) (fun x (hx : x∈ds.reverse) => hbound x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx)))
    rw [he, pow_succ]
    nlinarith only [htail, Nat.mul_le_mul_left (10^ds.length) ht]
end A069869Payload


namespace A069869GapCost
open A069869Gap
private def zlen (xs : List ℕ) := (xs.takeWhile (· = 0)).length

private lemma split_cost (a : ℕ) (xs : List ℕ) : cost (a::xs) = 9 * 10 ^ zlen xs + cost xs := by
  unfold cost
  change 9 * (∑ i : Fin (xs.length+1), 10 ^ runAfter (a::xs) i) = _
  rw [Fin.sum_univ_succ (fun i : Fin (xs.length+1) => (10 : ℕ)^runAfter (a::xs) i), Nat.mul_add]
  rfl

private lemma zlen_append (xs ys : List ℕ) : zlen xs ≤ zlen (xs++ys) := by
  induction xs with
  | nil => simp [zlen]
  | cons a xs ih => by_cases hz : a = 0 <;> simp_all [zlen]

theorem append_bound (xs ys : List ℕ) : cost xs + cost ys ≤ cost (xs++ys) := by
  induction xs with
  | nil => simp [cost]
  | cons a xs ih =>
    rw [List.cons_append,split_cost,split_cost]
    have hg := Nat.pow_le_pow_right (by decide : 0 < 10) (zlen_append xs ys)
    omega

theorem chunks (xs : List (List ℕ)) : (xs.map cost).sum ≤ cost xs.flatten := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.sum_cons,List.flatten_cons] using
      (Nat.add_le_add_left ih (cost x)).trans (append_bound x xs.flatten)

theorem chosen_chunks {selected pieces : List (List ℕ)} (h : selected.Sublist pieces) :
    (selected.map cost).sum ≤ cost pieces.flatten := by
  apply le_trans _ (chunks pieces)
  induction h with
  | slnil => simp
  | cons x h ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons x h ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add_left ih (cost x)

/-- From a digit stream, take the leading gap and skip the following selected word
at each step. Cut lengths may be zero and need no side conditions. The tail is retained. -/
def gaps (xs : List ℕ) : List (ℕ × ℕ) → List (List ℕ)
  | [] => [xs]
  | (a,b)::cuts => xs.take a :: gaps ((xs.drop a).drop b) cuts

theorem cuts_bound (xs : List ℕ) (cuts : List (ℕ × ℕ)) : ((gaps xs cuts).map cost).sum ≤ cost xs := by
  induction cuts generalizing xs with
  | nil => simp [gaps]
  | cons p cuts ih =>
    rcases p with ⟨a,b⟩
    have h₁ := append_bound (xs.take a) (xs.drop a)
    rw [List.take_append_drop] at h₁
    have h₂ := append_bound ((xs.drop a).take b) ((xs.drop a).drop b)
    rw [List.take_append_drop] at h₂
    have h₃ := ih ((xs.drop a).drop b)
    simp only [gaps,List.map_cons,List.sum_cons]
    omega

end A069869GapCost


namespace A069869CostTransport
open A069869ZeroRun A069869Gap
abbrev ds {l : ℕ} (w : Word l) : List ℕ := List.ofFn fun i => (w i).val

theorem run_min (l s j : ℕ) (w : Word l) :
    run l s j w = min j ((((ds w).drop s).takeWhile (· = 0)).length) := by
  induction l generalizing s j with
  | zero => simp [run, ds]
  | succ l ih =>
    have cons_eq : ds w = (w 0).val :: ds (Fin.tail w) := List.ofFn_succ
    rw [cons_eq]
    cases s with
    | succ s => simpa only [run, List.drop_succ_cons] using ih s j (Fin.tail w)
    | zero =>
      cases j with
      | zero => simp [run]
      | succ j =>
        by_cases h : w 0 = 0
        · rw [run, if_pos h, ih]
          simp [h, Nat.succ_min_succ]
        · have h' : (w 0).val ≠ 0 := fun e => h (Fin.ext e)
          simp [run, h, h']

theorem total_eq (l j : ℕ) (w : Word l) (hn : ∀ i : Fin l, run l i.val j w < j) :
    total l j w = ∑ i : Fin (ds w).length, 10 ^ runAfter (ds w) i := by
  unfold total
  let e := finCongr (List.length_ofFn (f := fun i : Fin l => (w i).val)).symm
  refine Fintype.sum_equiv e _ _ fun i => congrArg ((10 : ℕ) ^ ·) ?_
  change run l (i.val+1) j w = (((ds w).drop (i.val+1)).takeWhile (· = 0)).length
  rw [run_min]
  by_cases hs : i.val + 1 < l
  · have h := hn ⟨i.val+1,hs⟩
    change run l (i.val+1) j w < j at h
    rw [run_min] at h
    omega
  · have hlen : (ds w).length ≤ i.val+1 := by simpa [ds] using Nat.le_of_not_gt hs
    simp [List.drop_eq_nil_of_le hlen]

theorem cost_eq (l j : ℕ) (w : Word l) (hn : ∀ i : Fin l, run l i.val j w < j) :
    cost (ds w) = 9 * total l j w := by rw [total_eq l j w hn]; rfl
end A069869CostTransport


namespace A069869Selection
open Finset

/-- Scale for a positive integer in the analytic tail. -/
theorem chooseScale (n : ℕ) (hn : 10^26 ≤ n) :
    ∃ h : ℕ, 24 ≤ h ∧ 20*10^h ≤ n ∧ n < 200*10^h := by
  let m := n/20
  have hm : m ≠ 0 := by dsimp [m]; omega
  have ha : 10^24 ≤ m := by dsimp [m]; omega
  have hb := Nat.pow_log_le_self 10 hm
  have hc := Nat.lt_pow_succ_log_self (b:=10) (by decide) m
  have hd : 24 ≤ Nat.log 10 m := (Nat.le_log_iff_pow_le (by decide : 1<10) hm).2 ha
  rw [pow_succ] at hc
  exact ⟨Nat.log 10 m, hd, by dsimp [m] at hb ⊢; omega, by dsimp [m] at hc ⊢; omega⟩

noncomputable def weight (u : ℝ) (p : ℕ) := u * Real.log p / (p:ℝ)^(1+u)

theorem weight_nonneg {u : ℝ} (hu : 0 ≤ u) {p : ℕ} (hp : 1 ≤ p) : 0 ≤ weight u p := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  exact div_nonneg (mul_nonneg hu (Real.log_nonneg h)) (Real.rpow_nonneg (by positivity) _)

theorem weight_le {u : ℝ} {p : ℕ} (hp : 0 < p) : weight u p ≤ 1/(p:ℝ) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold weight
  rw [Real.rpow_add h, Real.rpow_one, div_le_div_iff₀ (mul_pos h (Real.rpow_pos_of_pos h u)) h, one_mul, mul_comm (p:ℝ)]
  apply mul_le_mul_of_nonneg_right _ h.le
  rw [Real.rpow_def_of_pos h]
  linarith [Real.add_one_le_exp (Real.log (p:ℝ)*u), mul_comm (Real.log (p:ℝ)) u]

/-- Inclusion-exclusion only needs the three marginal upper bounds, not independence. -/
theorem select (P : Finset ℕ) (W : ℕ → ℝ) (cost run hits : ℕ → Prop)
    [DecidablePred cost] [DecidablePred run] [DecidablePred hits]
    (h0 : ∀ p ∈ P, 0 ≤ W p) (total : 1/40 ≤ ∑ p ∈ P, W p)
    (hc : (∑ p ∈ P with cost p, W p) ≤ 1/50)
    (hr : (∑ p ∈ P with run p, W p) ≤ 1/1000)
    (hh : (∑ p ∈ P with hits p, W p) ≤ 1/1000) :
    ∃ p ∈ P, ¬cost p ∧ ¬run p ∧ ¬hits p := by
  by_contra! h
  simp only [sum_filter] at hc hr hh
  have cover : (∑ p ∈ P, W p) ≤ ∑ p ∈ P, ((if cost p then W p else 0) + (if run p then W p else 0) + (if hits p then W p else 0)) := by
    apply sum_le_sum; intro p hp
    have hn := h0 p hp
    have hi := h p hp
    split_ifs <;> first | positivity | linarith | aesop
  simp only [sum_add_distrib] at cover
  linarith

end A069869Selection


namespace A069869Good
open Finset A069869PrimeWord A069869Packing
abbrev l (p : ℕ) := (ds p).length
abbrev w (p : ℕ) := encode (l p) p
abbrev badCost (n h p : ℕ) := n < 27*A069869ZeroRun.total (l p) (2*h) (w p)
abbrev badRun (h p : ℕ) := ∃ i : Fin (l p), 2*h ≤ A069869ZeroRun.run (l p) i.val (2*h) (w p)

theorem unit9 {n : ℕ} (hn : n%3 ≠ 0) : IsUnit (n:ZMod 9) := by
  rw [ZMod.isUnit_iff_coprime, show 9 = 3^2 by decide, Nat.coprime_pow_right_iff (by decide), Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega

/-- On each chosen finite AP witness set, discard the cost, run and window exceptions simultaneously. -/
theorem chooseFromFinite (n h : ℕ) (hh : 24 ≤ h) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ZMod 9)=(n:ZMod 9) ∧ len h ≤ l p ∧ l p ≤ A069869TailScalar.B h)
    (hm : 1/40 ≤ ∑ p ∈ P, 1/(p:ℝ))
    (hc : (∑ p ∈ P with badCost n h p, 1/(p:ℝ)) ≤ 1/50)
    (hr : (∑ p ∈ P with badRun h p, 1/(p:ℝ)) ≤ 1/1000) :
    ∃ p : ℕ, p.Prime ∧ p%9=n%9 ∧ len h ≤ l p ∧ ¬ A069869BadHit.Bad h p ∧
      3 * A069869Gap.cost (ds p) ≤ n := by
  classical
  have hb := A069869BadHit.bad_mass h hh P (fun p => 1/(p:ℝ)) (fun p hm => (hp p hm).1.pos) (fun _ _ => le_rfl) (fun p hm => (hp p hm).2.2.2)
  obtain ⟨p,hpP,hCost,hRun,hHit⟩ := A069869Selection.select P (fun p => 1/(p:ℝ)) (badCost n h) (badRun h) (A069869BadHit.Bad h) (fun _ _ => by positivity) hm hc hr hb.le
  obtain ⟨hpp,hmod,hl,_⟩ := hp p hpP
  refine ⟨p,hpp,(ZMod.natCast_eq_natCast_iff' _ _ _).mp hmod,hl,hHit,?_⟩
  have hnrun (i : Fin (l p)) : A069869ZeroRun.run (l p) i.val (2*h) (w p) < 2*h := by
    exact lt_of_not_ge (fun he => hRun ⟨i,he⟩)
  have he := A069869CostTransport.cost_eq (l p) (2*h) (w p) hnrun
  change A069869Gap.cost (List.ofFn (fun i => ((w p) i).val)) = _ at he
  rw [A069869PrimeWord.encode_digits (l p) p rfl] at he
  change ¬ n < 27 * A069869ZeroRun.total (l p) (2*h) (w p) at hCost
  omega
end A069869Good

namespace A069869ActualBad
open Finset A069869PrimeWord A069869ZeroRun A069869ZeroMass A069869TailScalar

/-- A prime is cost-bad when its canonical padded word has excessive splitting cost. -/
def BadCost (h n p : ℕ) : Prop :=
  n < 27 * total (ds p).length (2*h) (encode (ds p).length p)

/-- A prime is run-bad when its canonical padded word has a run of 2h zeroes. -/
def BadRun (h p : ℕ) : Prop :=
  ∃ i : Fin (ds p).length,
    2*h ≤ run (ds p).length i.val (2*h) (encode (ds p).length p)

private theorem pos_len {p : ℕ} (hp : 0 < p) : 1 ≤ (ds p).length := by
  have hp' : Nat.digits 10 p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hpos : 0 < (Nat.digits 10 p).length := List.length_pos_iff_ne_nil.mpr hp'
  simpa [ds] using (show 1 ≤ (Nat.digits 10 p).length by omega)

open Classical in
private theorem cost_mass
    (n h : ℕ) (P : Finset ℕ) (W : ℕ → ℝ)
    (hp : ∀ p ∈ P, 0 < p) (hW : ∀ p ∈ P, W p ≤ 1/(p:ℝ))
    (hLen : ∀ p ∈ P, (ds p).length ≤ B h)
    (hh : 24 ≤ h) (hn : 10^26 ≤ n) (hl : 20*10^h ≤ n) :
    ∑ p ∈ P with BadCost h n p, W p < 1/50 := by
  classical
  let S := P.filter (BadCost h n)
  let I := Icc 1 (B h)
  let U := fun l : ℕ => costMass l (2*h) n
  have hf : ∀ p ∈ S, (ds p).length ∈ I := by
    intro p hm
    have hm' := mem_filter.mp hm
    exact mem_Icc.mpr ⟨pos_len (hp p hm'.1), hLen p hm'.1⟩
  have each (l : ℕ) (hlI : l ∈ I) :
      (∑ p ∈ S.filter (fun p => (ds p).length = l), W p) ≤ U l := by
    let F := S.filter (fun p => (ds p).length = l)
    let Q := (univ : Finset (A069869PrimeWord.Word l)).filter
      (fun w => n < 27 * total l (2*h) w)
    have hX (p : ℕ) (hm : p ∈ F) : p ∈ P ∧ BadCost h n p ∧ (ds p).length = l := by
      simpa [F, S, and_assoc] using hm
    have hL' (p : ℕ) (hm : p ∈ F) : (ds p).length = l := (hX p hm).2.2
    have hQ (p : ℕ) (hm : p ∈ F) : encode l p ∈ Q := by
      obtain ⟨_,hc,he⟩ := hX p hm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      subst l
      exact hc
    have hx := mass l F Q W (fun p hm => hL' p hm)
      (fun p hm => hp p (hX p hm).1) hQ
      (fun p hm => hW p (hX p hm).1)
    exact hx
  have hbudget := budget n h hh hn hl
  calc
    ∑ p ∈ S, W p = ∑ l ∈ I, ∑ p ∈ S.filter (fun p => (ds p).length=l), W p :=
      (sum_fiberwise_of_maps_to hf W).symm
    _ ≤ ∑ l ∈ I, U l := sum_le_sum each
    _ ≤ ∑ l ∈ Icc 1 (B h), U l := by rfl
    _ < 1/50 := hbudget.1

open Classical in
private theorem run_mass
    (n h : ℕ) (P : Finset ℕ) (W : ℕ → ℝ)
    (hp : ∀ p ∈ P, 0 < p) (hW : ∀ p ∈ P, W p ≤ 1/(p:ℝ))
    (hLen : ∀ p ∈ P, (ds p).length ≤ B h)
    (hh : 24 ≤ h) (hn : 10^26 ≤ n) (hl : 20*10^h ≤ n) :
    ∑ p ∈ P with BadRun h p, W p < 1/1000 := by
  classical
  let S := P.filter (BadRun h)
  let I := Icc 1 (B h)
  let U := fun l : ℕ => runMass l (2*h)
  have hf : ∀ p ∈ S, (ds p).length ∈ I := by
    intro p hm
    have hm' := mem_filter.mp hm
    exact mem_Icc.mpr ⟨pos_len (hp p hm'.1), hLen p hm'.1⟩
  have each (l : ℕ) (hlI : l ∈ I) :
      (∑ p ∈ S.filter (fun p => (ds p).length = l), W p) ≤ U l := by
    let F := S.filter (fun p => (ds p).length = l)
    let Q := (univ : Finset (A069869PrimeWord.Word l)).filter
      (fun w => ∃ i : Fin l, 2*h ≤ run l i.val (2*h) w)
    have hX (p : ℕ) (hm : p ∈ F) : p ∈ P ∧ BadRun h p ∧ (ds p).length = l := by
      simpa [F, S, and_assoc] using hm
    have hL' (p : ℕ) (hm : p ∈ F) : (ds p).length = l := (hX p hm).2.2
    have hQ (p : ℕ) (hm : p ∈ F) : encode l p ∈ Q := by
      obtain ⟨_,hc,he⟩ := hX p hm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      subst l
      exact hc
    have hx := mass l F Q W (fun p hm => hL' p hm)
      (fun p hm => hp p (hX p hm).1) hQ
      (fun p hm => hW p (hX p hm).1)
    exact hx
  have hbudget := budget n h hh hn hl
  calc
    ∑ p ∈ S, W p = ∑ l ∈ I, ∑ p ∈ S.filter (fun p => (ds p).length=l), W p :=
      (sum_fiberwise_of_maps_to hf W).symm
    _ ≤ ∑ l ∈ I, U l := sum_le_sum each
    _ ≤ ∑ l ∈ Icc 1 (B h), U l := by rfl
    _ < 1/1000 := hbudget.2

open Classical in
/-- Actual-prime bad cost and long-run masses, with no prime-distribution input. -/
theorem bad_cost_run_mass
    (n h : ℕ) (P : Finset ℕ) (W : ℕ → ℝ)
    (hp : ∀ p ∈ P, 0 < p) (hW : ∀ p ∈ P, W p ≤ 1/(p:ℝ))
    (hLen : ∀ p ∈ P, (ds p).length ≤ B h)
    (hh : 24 ≤ h) (hn : 10^26 ≤ n) (hl : 20*10^h ≤ n) :
    (∑ p ∈ P with BadCost h n p, W p < 1/50) ∧
    (∑ p ∈ P with BadRun h p, W p < 1/1000) := by
  exact ⟨cost_mass n h P W hp hW hLen hh hn hl,
    run_mass n h P W hp hW hLen hh hn hl⟩

end A069869ActualBad

namespace A069869Length
open Finset Real ArithmeticFunction
noncomputable def wt (v : ℝ) (p : ℕ) := log (p:ℝ)/(p:ℝ)^(1+v)
private lemma posW (v : ℝ) (p : ℕ) : 0 ≤ wt v p := div_nonneg (log_natCast_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
private lemma sumW {v : ℝ} (hv : 0<v) : Summable fun p : Nat.Primes => wt v p.val := by
  let f (n : ℕ) := vonMangoldt n / (n:ℝ)^(1+v)
  have hab : LSeries.abscissaOfAbsConv (fun n => (vonMangoldt n:ℂ)) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => LSeriesSummable_vonMangoldt (by simpa using hy)
  have hf : Summable f := LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    hab.trans_lt (by exact_mod_cast (show (1:ℝ)<1+v by linarith))
  exact (hf.comp_injective (Subtype.val_injective (p:=Nat.Prime))).congr (fun p => by simp [wt,f,vonMangoldt_apply_prime p.prop])

theorem finite_mass (A : ℕ) (hA : 20000 ≤ A) (a : ZMod 9) (ha : IsUnit a) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p:ZMod 9)=a ∧ A ≤ (Nat.digits 10 p).length ∧ (Nat.digits 10 p).length ≤ 10000*A) ∧
      1/40 < ∑ p ∈ S, (1:ℝ)/p := by
  classical
  let u : ℝ := 1/(100*(A:ℝ))
  have hA' : (20000:ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0:ℝ)<A := by linarith
  have hu : 0<u := by dsimp [u]; positivity
  have he : u*(A:ℝ)=1/100 := by dsimp [u]; field_simp
  have hu1 : u ≤ 1/1000000 := by nlinarith only [he,mul_le_mul_of_nonneg_left hA' hu.le]
  have hl := A069869AP.ap_mass a ha hu
  have ht := mul_le_mul_of_nonneg_left (A069869Powers.prime_transport a hu) hu.le
  let f (p : Nat.Primes) := if (p.val:ZMod 9)=a then wt u p.val else 0
  have hh : (1:ℝ)/7 < u*(∑' p, f p) := by dsimp [f,wt]; linarith
  have hp (p : Nat.Primes) : 0 ≤ f p := by dsimp [f]; split <;> simp [posW]
  obtain ⟨s,hs⟩ : ∃ s : Finset Nat.Primes, 1/7 < ∑ p ∈ s, u*f p := by
    by_contra! hn
    have H := Real.tsum_le_of_sum_le (f:=fun p => u*f p) (fun p => mul_nonneg hu.le (hp p)) hn
    rw [tsum_mul_left] at H
    linarith
  let t := s.filter (fun p => A ≤ (Nat.digits 10 p.val).length ∧ (Nat.digits 10 p.val).length ≤ 10000*A ∧ (p.val:ZMod 9)=a)
  refine ⟨t.image (fun q : Nat.Primes => q.val), ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨_,h1,h2,h3⟩ := mem_filter.mp hq
    exact ⟨q.prop,h3,h1,h2⟩
  have hinj : Function.Injective (fun p : Nat.Primes => p.val) := fun _ _ h => Subtype.ext h
  rw [sum_image (s := t) (g := fun p : Nat.Primes => p.val) (fun _ _ _ _ h => hinj h)]
  let small := s.filter (fun p => (Nat.digits 10 p.val).length < A)
  have small_bound : (∑ p ∈ small, u*(Real.log (p.val:ℝ)/p.val)) ≤ 8/100 := by
    let N : ℕ := 10^A
    have hi : small.image (fun q : Nat.Primes => q.val) ⊆ (range (N+1)).filter Nat.Prime := by
      intro n hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
      have hh := (Nat.digits_length_le_iff (b:=10) (by decide) p.val).mp (Nat.le_of_lt (mem_filter.mp hp).2)
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [N]; omega),p.prop⟩
    have hq := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log (p:ℝ)/p) hi (fun p _ _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
    rw [sum_image (s := small) (g := fun p : Nat.Primes => p.val) (fun _ _ _ _ h => hinj h)] at hq
    have hlog : log (10:ℝ) ≤ 4 := by
      calc _ ≤ log ((2:ℝ)^4) := log_le_log (by norm_num) (by norm_num)
           _ ≤ 4 := by rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hH := hq.trans (A069869PrimeWeight.log_prime_sum_le N (by dsimp [N]; positivity))
    simp only [N,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hH
    rw [← Finset.mul_sum]
    calc _ ≤ u*(2*((A:ℝ)*Real.log 10)) := mul_le_mul_of_nonneg_left hH hu.le
         _ = 2*(u*(A:ℝ))*Real.log 10 := by ring
         _ ≤ _ := by rw [he]; linarith
  let b (p : Nat.Primes) := u * wt (u/2) p.val / 1000
  have large_bound : ∑ p ∈ s, b p ≤ 20/1000 := by
    have hglobal := A069869Second.upper hu (by linarith)
    have hpart := (sumW (show 0<u/2 by linarith)).sum_le_tsum s (fun p _ => posW _ _)
    dsimp [b]; rw [← Finset.sum_div,← Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpart hu.le).trans hglobal
  have mass (p : Nat.Primes) (hs : p ∈ s) : u*f p ≤
      (if p∈small then u*(log (p.val:ℝ)/p.val) else 0) + b p + (if p∈t then 1/(p.val:ℝ) else 0) := by
    have hx : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.one_lt.le
    have hx0 : 0 < (p.val:ℝ) := by linarith
    have hb : 0 ≤ b p := by dsimp [b]; positivity [posW (u/2) p.val]
    have hlog := Real.log_natCast_nonneg p.val
    by_cases hc : (p.val:ZMod 9)=a
    · simp only [f, hc, if_true]
      by_cases hl : (Nat.digits 10 p.val).length < A
      · have hj : p∈small := mem_filter.mpr ⟨hs,hl⟩
        rw [if_pos hj]
        have hd : (p.val:ℝ) ≤ (p.val:ℝ)^(1+u) := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx (show (1:ℝ)≤1+u by linarith)
        have hi := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hlog hx0 hd) hu.le
        unfold wt; split <;> linarith [one_div_nonneg.mpr hx0.le]
      · by_cases hr : (Nat.digits 10 p.val).length ≤ 10000*A
        · have ht' : p∈t := mem_filter.mpr ⟨hs,by omega,hr,hc⟩
          have hj : p∉small := fun h => hl (mem_filter.mp h).2
          rw [if_pos ht',if_neg hj,zero_add]
          have hd := Real.log_le_rpow_div hx0.le hu
          have hpos := Real.rpow_pos_of_pos hx0 u
          dsimp [wt]; rw [Real.rpow_add hx0, Real.rpow_one]
          have hi : u*(log (p.val:ℝ)/(p.val*(p.val:ℝ)^u)) ≤ 1/p.val := by
            rw [← mul_div_assoc]; apply (div_le_div_iff₀ (mul_pos hx0 hpos) hx0).mpr
            nlinarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hu).mp hd) hx0.le]
          linarith
        · have hj : p∉small := fun h => hl (mem_filter.mp h).2
          have hk : p∉t := fun h => hr (mem_filter.mp h).2.2.1
          rw [if_neg hj,if_neg hk,zero_add,add_zero]
          have hpow := (Nat.lt_digits_length_iff (b:=10) (by decide) p.val).mp (Nat.lt_of_not_ge hr)
          have hpow' : (10:ℝ)^(10000*A) ≤ p.val := by exact_mod_cast hpow
          have hge := Real.rpow_le_rpow (by positivity : 0 ≤ (10:ℝ)^(10000*A)) hpow' (show 0≤u/2 by linarith)
          rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤10)] at hge
          have heq : ((10000*A:ℕ):ℝ)*(u/2)=50 := by push_cast; nlinarith only [he]
          rw [heq] at hge
          have hp3 : (1000:ℝ) ≤ (p.val:ℝ)^(u/2) := by norm_num at hge ⊢; linarith
          dsimp [b,wt]; rw [show 1+u=(1+u/2)+u/2 by ring, Real.rpow_add hx0]
          have hd : (p.val:ℝ)^(1+u/2)*1000 ≤ (p.val:ℝ)^(1+u/2)*(p.val:ℝ)^(u/2) := mul_le_mul_of_nonneg_left hp3 (rpow_nonneg hx0.le _)
          have ih := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hlog (by positivity) hd) hu.le
          exact ih.trans_eq (by rw [← div_div, ← mul_div_assoc])
    · simp only [f,hc,if_false,mul_zero]
      split <;> split <;> positivity
  have hc := Finset.sum_le_sum mass
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hc
  have hst : s.filter (·∈small) = small := Finset.filter_mem_eq_inter |>.trans (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
  have htt : s.filter (·∈t) = t := Finset.filter_mem_eq_inter |>.trans (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
  rw [hst,htt] at hc
  linarith
end A069869Length

namespace A069869Good
open Finset A069869Packing A069869PrimeWord
/-- For every target in the tail and for its actual scale, a prime decimal word satisfying the hard conditions exists. -/
theorem existsPrime (n h : ℕ) (hh : 24 ≤ h) (hn : 10^26 ≤ n) (hlo : 20*10^h ≤ n) (hr : n%3≠0) :
    ∃ p : ℕ, p.Prime ∧ p%9=n%9 ∧ len h ≤ l p ∧ ¬ A069869BadHit.Bad h p ∧ 3*A069869Gap.cost (ds p) ≤ n := by
  classical
  obtain ⟨S,hS,hMass⟩ := A069869Length.finite_mass (len h) (by unfold len; omega) (n:ZMod 9) (unit9 hr)
  have hSP (p : ℕ) (hp : p∈S) : p.Prime ∧ (p:ZMod 9)=(n:ZMod 9) ∧ len h ≤ l p ∧ l p ≤ A069869TailScalar.B h := by
    simpa only [l,ds,List.length_reverse,A069869TailScalar.B,len] using hS p hp
  obtain ⟨hc,hrun⟩ := A069869ActualBad.bad_cost_run_mass n h S (fun p => 1/(p:ℝ))
    (fun p hp => (hSP p hp).1.pos) (fun _ _ => le_rfl) (fun p hp => (hSP p hp).2.2.2) hh hn hlo
  apply chooseFromFinite n h hh S hSP hMass.le
  · refine le_trans ?_ hc.le
    apply le_of_eq; apply Finset.sum_congr _ (by intros; rfl)
    ext p; constructor <;> intro hmem <;> exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1,(Finset.mem_filter.mp hmem).2⟩
  · refine le_trans ?_ hrun.le
    apply le_of_eq; apply Finset.sum_congr _ (by intros; rfl)
    ext p; constructor <;> intro hmem <;> exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1,(Finset.mem_filter.mp hmem).2⟩
end A069869Good

namespace A069869Wins
open Finset A069869HitCount A069869Position A069869Packing A069869PrimeWord A069869BadHit
abbrev Win := ℕ × ℕ
def Sep (a b : Win) := a.1+1+a.2 < b.1
def Good (D : List ℕ) (h : ℕ) (a : Win) :=
  0 < a.2 ∧ a.1+1+a.2 < D.length ∧ D[a.1]! = 1 ∧
  0 < D[a.1+1]! ∧ 0 < D[a.1+1+a.2]! ∧ (a.2=h → D[a.1+1]! ≤ 4)

private theorem group {m j off k : ℕ} (v : Fin m → Triple) (T : Finset Triple) (hk : k ≤ hits T v)
    (P : Win → Prop) (valid : ∀ i : Fin m, v i ∈ T → P (off+i.val*(j+2),j)) :
    ∃ g : List Win, g.map Prod.snd = List.replicate k j ∧ g.Pairwise Sep ∧
      ∀ a ∈ g, P a ∧ off ≤ a.1 ∧ a.1+1+a.2 < off+m*(j+2) := by
  classical
  let S := univ.filter (fun i => v i ∈ T)
  let f (i : Fin k) := S.orderEmbOfFin rfl (i.castLE hk)
  let g := List.ofFn (fun i : Fin k => (off+(f i).val*(j+2),j))
  refine ⟨g,?_,?_,?_⟩
  · simp [g,List.map_ofFn,List.ofFn_const,Function.comp_def]
  · apply List.pairwise_ofFn.mpr
    intro i t h
    have h' : (f i).val < (f t).val := (S.orderEmbOfFin rfl).strictMono (show i.castLE hk < t.castLE hk from h)
    have hh := Nat.mul_le_mul_right (j+2) h'
    simp only [Nat.succ_mul] at hh
    change off+(f i).val*(j+2)+1+j < off+(f t).val*(j+2)
    omega
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hm : f i ∈ S := S.orderEmbOfFin_mem rfl _
    have hh := Nat.mul_le_mul_right (j+2) (f i).isLt
    simp only [Nat.succ_mul] at hh
    exact ⟨valid _ (mem_filter.mp hm).2, Nat.le_add_right _ _, by dsimp; omega⟩

private theorem shape {t : Triple} {j h : ℕ} (ht : t ∈ (if j=h then upper else lower)) :
    t.1.val=1 ∧ 0<t.2.1.val ∧ 0<t.2.2.val ∧ (j=h → t.2.1.val≤4) := by
  by_cases he : j=h
  · simp only [he, if_true, upper, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true] at ht
    obtain ⟨ha,hb,hc⟩ := ht
    have hc' : t.2.2.val ≠ 0 := fun hz => hc (Fin.ext hz)
    rcases hb with hb | hb | hb | hb <;> simp [ha,hb] <;> omega
  · simp only [he, if_false, lower, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true] at ht
    obtain ⟨ha,hb,hc⟩ := ht
    have hb' : t.2.1.val ≠ 0 := fun hz => hb (Fin.ext hz)
    have hc' : t.2.2.val ≠ 0 := fun hz => hc (Fin.ext hz)
    simp [ha,he]; omega

private theorem valid {h l m j off : ℕ} (w : Word l) (hj : 1≤j) (hh : off+m*(j+2)≤l)
    (i : Fin m) (ht : sample (pos off j hj hh) w i ∈ (if j=h then upper else lower)) :
    Good (List.ofFn (fun i => (w i).val)) h (off+i.val*(j+2),j) := by
  let s := off+i.val*(j+2)
  have hi := Nat.mul_le_mul_right (j+2) i.isLt
  simp only [Nat.succ_mul] at hi
  have ha : s<l := by dsimp [s]; omega
  have hb : s+1<l := by dsimp [s]; omega
  have hc : s+1+j<l := by dsimp [s]; omega
  have hpos (t : ℕ) (hh' : t<l) : (List.ofFn (fun i => (w i).val))[t]! = (w ⟨t,hh'⟩).val := by
    rw [getElem!_pos _ _ (by simpa using hh'), List.getElem_ofFn]
  obtain ⟨u1,u2,u3,u4⟩ := shape ht
  simp only [sample,pos,Function.Embedding.coeFn_mk,delta] at u1 u2 u3 u4
  change 0<j ∧ s+1+j < _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [List.length_ofFn,hpos _ ha,hpos _ hb,hpos _ hc]
  refine ⟨hj,hc,?_,?_,?_,?_⟩
  · simpa [s,Nat.add_assoc] using u1
  · simpa [s,Nat.add_assoc] using u2
  · simpa [s,Nat.add_assoc,Nat.add_comm j 1] using u3
  · simpa [s,Nat.add_assoc] using u4
end A069869Wins

namespace A069869Wins
open Finset A069869HitCount A069869Position A069869Packing A069869PrimeWord A069869BadHit

theorem selectWins {h p k : ℕ} (hh : 1≤h) (hLen : len h ≤ (ds p).length) (hk : k≤201) (hn : ¬Bad h p) :
    ∃ wins : List Win, wins.map Prod.snd = (List.range (h-1)).flatMap (fun i => List.replicate 11 (i+1)) ++ List.replicate k h ∧ wins.Pairwise Sep ∧ ∀ a ∈ wins, Good (ds p) h a := by
  classical
  let l := (ds p).length
  let w := encode l p
  have hw : List.ofFn (fun i => (w i).val) = ds p := encode_digits l p rfl
  have H : w ∉ univ.biUnion (badLow h l hLen) ∪ badTop h l hh hLen := fun hm => hn ⟨hh,hLen,hm⟩
  have lo (i : ℕ) (hi : i < h-1) : ∃ g : List Win, g.map Prod.snd=List.replicate 11 (i+1) ∧ g.Pairwise Sep ∧ ∀ a∈g, Good (ds p) h a ∧ start h i ≤ a.1 ∧ a.1+1+a.2 < start h (i+1) := by
    let e := pos (start h i) (i+1) (by omega) (low_end hi hLen)
    have ht : 11 ≤ hits lower (sample e w) := by
      by_contra! ha
      apply H; apply mem_union_left; apply mem_biUnion.mpr
      exact ⟨⟨i,hi⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _, by change hits lower (sample e w) ≤ 10; omega⟩⟩
    rw [←start_step]
    apply group (sample e w) lower ht
    intro t ht'
    rw [←hw]
    apply valid w (by omega) (low_end hi hLen) t
    simpa [show i+1≠h by omega] using ht'
  have top : ∃ g : List Win, g.map Prod.snd=List.replicate k h ∧ g.Pairwise Sep ∧ ∀ a∈g, Good (ds p) h a ∧ start h (h-1) ≤ a.1 ∧ a.1+1+a.2 < start h (h-1)+nTop h*(h+2) := by
    let e := pos (start h (h-1)) h hh ((top_end h hh).le.trans hLen)
    have ht : k ≤ hits upper (sample e w) := by
      by_contra! ha
      apply H; apply mem_union_right; exact mem_filter.mpr ⟨mem_univ _,by change hits upper (sample e w) ≤201; omega⟩
    apply group (sample e w) upper ht
    intro t ht'
    rw [←hw]; apply valid w hh ((top_end h hh).le.trans hLen) t
    simpa using ht'
  have lowers (i : ℕ) (hi : i≤h-1) : ∃ g : List Win, g.map Prod.snd=(List.range i).flatMap (fun t => List.replicate 11 (t+1)) ∧ g.Pairwise Sep ∧ ∀ a∈g, Good (ds p) h a ∧ a.1+1+a.2 < start h i := by
    induction i with
    | zero => exact ⟨[],by simp,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨g,gm,gp,gq⟩ := ih (by omega)
      obtain ⟨t,tm,tp,tq⟩ := lo i (by omega)
      refine ⟨g++t,?_,List.pairwise_append.mpr ⟨gp,tp,?_⟩,?_⟩
      · simp [List.range_succ,gm,tm]
      · intro a ha b hb; exact (gq a ha).2.trans_le (tq b hb).2.1
      · intro a ha; rcases List.mem_append.mp ha with ha|ha
        · exact ⟨(gq _ ha).1, (gq _ ha).2.trans_le (start_mono h (Nat.le_succ i))⟩
        · exact ⟨(tq _ ha).1,(tq _ ha).2.2⟩
  obtain ⟨g,gm,gp,gq⟩ := lowers (h-1) le_rfl
  obtain ⟨t,tm,tp,tq⟩ := top
  refine ⟨g++t,by simp [gm,tm], List.pairwise_append.mpr ⟨gp,tp,?_⟩,?_⟩
  · intro a ha b hb; exact (gq a ha).2.trans_le (tq b hb).2.1
  · intro a ha; rcases List.mem_append.mp ha with ha|ha
    · exact (gq _ ha).1
    · exact (tq _ ha).1
end A069869Wins

namespace A069869Pieces
structure Piece (ds : List ℕ) where
  start : ℕ
  len : ℕ
  gap : List ℕ
  payload : List ℕ
  hlen : 0 < len
  hstart : start < ds.length
  hone : ds.get ⟨start,hstart⟩ = 1
  hpayload : payload = (ds.drop (start+1)).take len
  hsize : payload.length = len
  hpayload_ne : payload ≠ []
  hpayload_head : payload.head? ≠ some 0
  hguard : start+len+1 < ds.length
  hguard_ne : ds.get ⟨start+len+1,hguard⟩ ≠ 0
  hdigits : ∀ x ∈ gap ++ payload, x < 10
  gap_head : gap.head? ≠ some 0

structure Decomp (ds : List ℕ) where
  pieces : List (Piece ds)
  tail : List ℕ
  hconcat : pieces.flatMap (fun q => q.gap ++ [1] ++ q.payload) ++ tail = ds
  hgap : ∀ q ∈ pieces, q.gap = [] ∨ q.gap.head? ≠ some 0
  htail : tail = [] ∨ tail.head? ≠ some 0
  htail_digits : ∀ x ∈ tail, x < 10
  hordered : pieces.Pairwise (fun a b => a.start+a.len+1 < b.start)

abbrev Sep (a b : ℕ × ℕ) := a.1+a.2+1 < b.1

def Good (ds : List ℕ) (w : ℕ × ℕ) : Prop :=
  0 < w.2 ∧ ∃ hg : w.1+w.2+1 < ds.length,
    ds[w.1]'(by omega) = 1 ∧ ds[w.1+1]'(by omega) ≠ 0 ∧ ds[w.1+w.2+1] ≠ 0

private theorem drop_at (ds : List ℕ) (i : ℕ) (hi : i < ds.length) :
    ds.drop i = ds[i] :: ds.drop (i+1) := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih => cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

private theorem split (ds : List ℕ) (a b : ℕ) (h : a ≤ b) :
    (ds.drop a).take (b-a) ++ ds.drop b = ds.drop a := by
  have he : b-a+a=b := by omega
  have he' : a+(b-a)=b := by omega
  simpa [List.drop_drop,he,he'] using List.take_append_drop (b-a) (ds.drop a)

private theorem take_head (xs : List ℕ) (k : ℕ) (h : xs.head? ≠ some 0) :
    (xs.take k).head? ≠ some 0 := by cases xs <;> cases k <;> simp_all

private theorem go (ds : List ℕ) (hd : ∀ x ∈ ds, x<10) (ws : List (ℕ×ℕ)) (a : ℕ)
    (ha : (ds.drop a).head? ≠ some 0) (hb : ∀ w ∈ ws, a ≤ w.1)
    (hw : ∀ w ∈ ws, Good ds w) (ho : ws.Pairwise Sep) :
    ∃ (ps : List (Piece ds)) (tail : List ℕ),
      ps.map (fun q => (q.start,q.len)) = ws ∧
      ps.flatMap (fun q => q.gap ++ [1] ++ q.payload) ++ tail = ds.drop a ∧
      tail.head? ≠ some 0 ∧ ∀ x ∈ tail, x<10 := by
  induction ws generalizing a with
  | nil => exact ⟨[],ds.drop a,rfl,rfl,ha,fun x hx => hd x (List.mem_of_mem_drop hx)⟩
  | cons w ws ih =>
    obtain ⟨s,j⟩ := w
    obtain ⟨hj,hg,h1,hfirst,hlast⟩ := hw (s,j) (by simp)
    change 0<j at hj
    change s+j+1<ds.length at hg
    have hs : s<ds.length := by omega
    have hsj : s+1<ds.length := by omega
    change ds[s] = 1 at h1
    change ds[s+1] ≠ 0 at hfirst
    change ds[s+j+1] ≠ 0 at hlast
    have ho' := List.pairwise_cons.mp ho
    have has : a ≤ s := hb (s,j) (by simp)
    let gap := (ds.drop a).take (s-a)
    let pay := (ds.drop (s+1)).take j
    have hsize : pay.length = j := by simp [pay]; omega
    have hh : pay.head? ≠ some 0 := by
      apply take_head
      rw [drop_at ds (s+1) hsj]; exact fun he => hfirst (Option.some.inj he)
    have hgp := take_head (ds.drop a) (s-a) ha
    let p : Piece ds := {start := s, len := j, gap := gap, payload := pay,
                         hlen := hj, hstart := hs, hone := h1, hpayload := rfl, hsize := hsize,
                         hpayload_ne := fun h => by rw [h] at hsize; simp at hsize; omega,
                         hpayload_head := hh, hguard := hg, hguard_ne := hlast, gap_head := hgp,
                         hdigits := by
                           intro x hx
                           rcases List.mem_append.mp hx with h|h <;>
                             exact hd x (List.mem_of_mem_drop (List.mem_of_mem_take h)) }
    have hnext : (ds.drop (s+j+1)).head? ≠ some 0 := by
      rw [drop_at ds _ hg]; exact fun he => hlast (Option.some.inj he)
    obtain ⟨ps,t,hm,hcat,ht,hdt⟩ := ih (s+j+1) hnext
      (fun w h => Nat.le_of_lt (ho'.1 w h)) (fun w h => hw w (List.mem_cons_of_mem _ h)) ho'.2
    refine ⟨p::ps,t,by simp [p,hm],?_,ht,hdt⟩
    have hsplit : pay ++ ds.drop (s+j+1) = ds.drop (s+1) := by
      simpa [pay,show s+1+j=s+j+1 by omega,List.drop_drop,Nat.add_comm] using List.take_append_drop j (ds.drop (s+1))
    have hstart : ds.drop s = 1 :: ds.drop (s+1) := (drop_at ds s hs).trans (by rw [h1])
    let R := ps.flatMap (fun q => q.gap ++ [1] ++ q.payload)
    change ((gap ++ [1] ++ pay) ++ R) ++ t = ds.drop a
    change R ++ t = _ at hcat
    rw [List.append_assoc, hcat, List.append_assoc, hsplit, List.append_assoc]
    change gap ++ (1 :: ds.drop (s+1)) = ds.drop a
    rw [← hstart]; exact split ds a s has

/-- Slice the digits at supplied ordered windows; gaps, payloads, tail and
reconstruction equality are outputs, not hypotheses. -/
theorem exists_decomp (ds : List ℕ) (wins : List (ℕ×ℕ)) (hd : ∀ x ∈ ds, x < 10)
    (ha : ds.head? ≠ some 0) (hw : ∀ w ∈ wins, Good ds w) (ho : wins.Pairwise Sep) :
    ∃ d : Decomp ds, d.pieces.map (fun q => (q.start,q.len)) = wins := by
  obtain ⟨ps,t,hm,hcat,ht,hdt⟩ := go ds hd wins 0 (by simpa using ha) (fun _ _ => Nat.zero_le _) hw ho
  have horder : ps.Pairwise (fun a b => a.start+a.len+1 < b.start) := by
    rw [← hm,List.pairwise_map] at ho; exact ho
  exact ⟨⟨ps,t,by simpa using hcat,fun q _ => Or.inr q.gap_head,Or.inr ht,hdt,horder⟩,hm⟩
end A069869Pieces

namespace A069869PieceBuilder
abbrev Block := ℕ+ ⊕ ℕ+
def word (ps : List ℕ) : List ℕ := ps.flatMap fun p => (Nat.digits 10 p).reverse
def base : List Block → List ℕ
  | [] => []
  | .inl x :: t => x.val :: base t
  | .inr y :: t => 1 :: y.val :: base t
def coupons : List Block → List ℕ
  | [] => []
  | .inl _ :: t => coupons t
  | .inr y :: t => (10^(Nat.digits 10 y.val).length - 1) :: coupons t
private theorem prefixFixed (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) (bs : List Block) :
    ∃ cs, base cs = l ++ base bs ∧ coupons cs = coupons bs := by
  induction l with
  | nil => exact ⟨bs,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨cs, hb, hc⟩ := ih (fun d hd => hp d (by simp [hd]))
    exact ⟨.inl ⟨x,hp x (by simp)⟩ :: cs, by simp [base,hb],hc⟩
private theorem gap (g : List ℕ) (hg : g.head? ≠ some 0) (hd : ∀ d ∈ g, d < 10) :
    ∃ ps, (∀ x ∈ ps, 0 < x) ∧ A069869Gap.digitWord ps = g ∧ ps.sum ≤ A069869Gap.cost g := by
  by_cases hn : g = []
  · subst g; exact ⟨[],by simp,rfl,Nat.zero_le _⟩
  · obtain ⟨L,hL,hw,hc⟩ := A069869Gap.segment g hn hd hg
    exact ⟨L,hL,by simpa only [word, A069869Gap.digitWord] using hw,hc⟩
abbrev Chunk := List ℕ × List ℕ
def raw (q : Chunk) := q.1 ++ 1 :: q.2
def charge (d : List ℕ) := if d.headD 0 ≤ 4 then 1 + 10^d.length / 2 else 1 + 10^d.length
def gain (q : Chunk) := 10^q.2.length - 1
def OK (q : Chunk) : Prop := q.1.head? ≠ some 0 ∧ (∀ x ∈ q.1, x < 10) ∧ q.2 ≠ [] ∧ q.2.head? ≠ some 0 ∧ ∀ x ∈ q.2, x < 10

theorem build (ps : List Chunk) (tail : List ℕ) (ht : tail.head? ≠ some 0)
    (hdt : ∀ d ∈ tail, d < 10) (hs : ∀ q ∈ ps, OK q) :
    ∃ bs : List Block, word (base bs) = ps.flatMap raw ++ tail ∧ coupons bs = ps.map gain ∧
      (base bs).sum ≤ (ps.map (fun q => A069869Gap.cost q.1)).sum + A069869Gap.cost tail +
        (ps.map (fun q => charge q.2)).sum := by
  induction ps with
  | nil =>
    obtain ⟨L,hp,hw,hc⟩ := gap tail ht hdt
    obtain ⟨bs,hb,he⟩ := prefixFixed L hp []
    simp only [base, List.append_nil] at hb
    have hw' : word L = tail := by simpa only [word, A069869Gap.digitWord] using hw
    exact ⟨bs, by simpa [hb] using hw', he, by simpa [hb] using hc⟩
  | cons q qs ih =>
    obtain ⟨bs,hb,he,hc⟩ := ih (fun d hd => hs d (by simp [hd]))
    obtain ⟨hg,hd,hne,hpos,hpayload⟩ := hs q (by simp)
    rcases q with ⟨g,p⟩
    cases p with
    | nil => exact (hne rfl).elim
    | cons d ds =>
      have hd0 : d ≠ 0 := by simpa using hpos
      have hdp : 0 < d := by omega
      obtain ⟨y,hy,hl,hyb,hhalf⟩ := A069869Payload.decode d ds hdp hpayload
      have hcharge : 1+y.val ≤ charge (d::ds) := by
        by_cases hd4 : d ≤ 4
        · simp [charge, hd4]
          have hh := hhalf hd4
          omega
        · simp [charge, hd4]
          omega
      obtain ⟨L,hL,hw,hcost⟩ := gap g hg hd
      obtain ⟨cs,hcb,hce⟩ := prefixFixed L hL (.inr y :: bs)
      refine ⟨cs,?_,?_,?_⟩
      · rw [hcb]
        simp only [base]
        have hsplit : word (L ++ (1 :: y.val :: base bs)) =
            word L ++ [1] ++ (Nat.digits 10 y.val).reverse ++ word (base bs) := by
          simp [word, List.append_assoc]
        change word L = g at hw
        rw [hsplit, hw, hy, hb]
        simp [raw, List.append_assoc]
      · rw [hce]
        simp only [coupons]
        rw [hl, he]
        rfl
      · rw [hcb]; simp only [base, List.sum_append,List.sum_cons,List.map_cons]
        omega
end A069869PieceBuilder

namespace A069869Grouped
open A069869Bridge A069869Coupon A069869PieceBuilder

def lowerLengths (h : ℕ) := (List.range h).flatMap (fun i => List.replicate 11 (i+1))

def lengths (h k : ℕ) := lowerLengths h ++ List.replicate k (h+1)

private theorem lo_succ (h : ℕ) : lowerLengths (h+1) = lowerLengths h ++ List.replicate 11 (h+1) := by
  simp [lowerLengths,List.range_succ]

private theorem repunit_spec (h : ℕ) : 9 * repunit h + 1 = 10^(h+1) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [pow_succ _ (h+1), ← ih]; change 9*(10*repunit h+1)+1=_; ring

private theorem gains_lo (h : ℕ) : (lowerLengths h).map (fun j => 10^j-1) =
    ((lowerCoins h).map (9*·)).reverse := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [lo_succ,lowerCoins,List.map_append,List.map_replicate,List.reverse_append,List.reverse_replicate,ih,← repunit_spec h,Nat.add_sub_cancel]

private theorem sum_lo (h : ℕ) (f : ℕ → ℕ) : ((lowerLengths h).map f).sum =
    ∑ i ∈ Finset.range h, 11*f (i+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [lo_succ,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Finset.sum_range_succ,ih]
    rfl

private theorem charge_sum_le (H : ℕ) (ps : List Chunk)
    (ht : ∀ q ∈ ps, q.2.length = H → q.2.headD 0 ≤ 4) :
    (ps.map (fun q => charge q.2)).sum ≤
      (ps.map (fun q => if q.2.length = H then 1+10^H/2 else 1+10^q.2.length)).sum := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    have ht' := ih (fun x hx => ht x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ht'
    unfold charge
    by_cases he : q.2.length = H
    · rw [if_pos (ht q (by simp) he), if_pos he, he]
    · rw [if_neg he]
      split
      · exact Nat.add_le_add_left (Nat.div_le_self _ _) 1
      · exact le_rfl

/-- The actual grouped order supplies BOTH the exact coupon inventory and the
numeric charge estimate. Upper payloads only need the leading-digit cap 4. -/
theorem realized (ps : List Chunk) (h k : ℕ)
    (hs : ps.map (fun q => q.2.length) = lengths h k)
    (ht : ∀ q ∈ ps, q.2.length = h+1 → q.2.headD 0 ≤ 4) :
    ps.map gain = ((coins h k).map (9*·)).reverse ∧
    (ps.map (fun q => charge q.2)).sum ≤
      (∑ i ∈ Finset.range h, 11*(1+10^(i+1))) + k*(1+10^(h+1)/2) := by
  constructor
  · calc
      ps.map gain = (ps.map (fun q => q.2.length)).map (fun j => 10^j-1) := by simp [List.map_map,gain,Function.comp_def]
      _ = _ := by rw [hs]; simp [lengths,coins,gains_lo,←repunit_spec h]
  · let f (j : ℕ) := if j=h+1 then 1+10^(h+1)/2 else 1+10^j
    have hc := charge_sum_le (h+1) ps ht
    have hl : (ps.map (fun q => f q.2.length)).sum = ((lengths h k).map f).sum := by
      rw [←hs,List.map_map]; rfl
    change _ ≤ (ps.map (fun q => f q.2.length)).sum at hc
    rw [hl] at hc
    apply hc.trans
    rw [lengths,List.map_append,List.sum_append,sum_lo,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    apply Nat.add_le_add
    · apply Finset.sum_le_sum
      intro i hi
      have hne : i+1 ≠ h+1 := by have := Finset.mem_range.mp hi; omega
      have hne' : i ≠ h := by omega
      simp [f,hne']
    · simp [f]
end A069869Grouped


namespace A069869Terminal
open A069869PrimeWord A069869PieceBuilder A069869Pieces A069869Good

private theorem basesEq (bs : List Block) : base bs = A069869Merge.base bs := by
  induction bs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [base,A069869Merge.base,ih]
private theorem couponsEq (bs : List Block) : coupons bs = A069869Merge.coupons bs := by
  induction bs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [coupons,A069869Merge.coupons,ih]

private theorem gapBound (ps : List Chunk) (t : List ℕ) :
  (ps.map (fun q => A069869Gap.cost q.1)).sum + A069869Gap.cost t ≤ A069869Gap.cost (ps.flatMap raw ++ t) := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    have h1 := A069869GapCost.append_bound q.1 ((1 :: q.2) ++ (ps.flatMap raw ++ t))
    have h2 := A069869GapCost.append_bound (1 :: q.2) (ps.flatMap raw ++ t)
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,raw,List.append_assoc] at *
    omega

/-- All unbounded construction inputs except the elementary grouped-length charge identity are wired here. -/
theorem tail (n : ℕ) (hn : 10^26 ≤ n) (hr : n%3 ≠ 0)
    (grouped : ∀ (ps : List Chunk) (h k : ℕ), ps.map (fun q => q.2.length) = (List.range h).flatMap (fun i => List.replicate 11 (i+1)) ++ List.replicate k (h+1) →
      (∀ q ∈ ps, q.2.length=h+1 → q.2.headD 0 ≤ 4) →
      ps.map gain = ((A069869Coupon.coins h k).map (9*·)).reverse ∧
      (ps.map (fun q => charge q.2)).sum ≤ (∑ i ∈ Finset.range h, 11*(1+10^(i+1))) + k*(1+10^(h+1)/2)) :
    ∃ ps : List ℕ, (∀ x ∈ ps, 0 < x) ∧ ps.sum=n ∧ Nat.Prime (Nat.ofDigits 10 ((ps.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse)) := by
  obtain ⟨H,hH,hlo,hhi⟩ := A069869Selection.chooseScale n hn
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H≠0 by omega)
  let k := (n-1)/(10^(h+1)-1)+1
  have hT : 1000 ≤ (10:ℕ)^(h+1) := (show 1000 = 10^3 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hk,cap,ch⟩ := A069869Capacity.budget h n hlo hhi hT
  change k ≤ 201 at hk
  change n ≤ 9*(A069869Coupon.coins h k).sum at cap
  obtain ⟨p,pp,pm,pl,nb,pc⟩ := existsPrime n (h+1) hH hn hlo hr
  let D := ds p
  obtain ⟨wins,wl,wo,wg⟩ := A069869Wins.selectWins (h:=h+1) (p:=p) (k:=k) (by omega) pl hk nb
  have hd (d : ℕ) (hm : d∈D) : d<10 := Nat.digits_lt_base (by decide : 1<10) (List.mem_reverse.mp hm)
  have dha : D.head? ≠ some 0 := by
    have ne : Nat.digits 10 p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr pp.ne_zero
    simpa only [D,ds,List.head?_reverse,List.getLast?_eq_getLast ne,ne_eq,Option.some.injEq] using Nat.getLast_digit_ne_zero 10 pp.ne_zero
  have wgood (a : ℕ×ℕ) (hm : a∈wins) : Good D a := by
    obtain ⟨j,b,one,sec,guard,top⟩ := wg a hm
    have hb : a.1+a.2+1 < D.length := by change a.1+1+a.2 < D.length at b; omega
    refine ⟨j,hb,?_,?_,?_⟩
    · simpa only [D,getElem!_pos (ds p) a.1 (by omega)] using one
    · simpa only [D,getElem!_pos (ds p) (a.1+1) (by omega)] using sec.ne'
    · simpa only [D,show a.1+1+a.2=a.1+a.2+1 by omega,getElem!_pos (ds p) (a.1+a.2+1) (show a.1+a.2+1 < (ds p).length from hb)] using guard.ne'
  have sep : wins.Pairwise A069869Pieces.Sep := wo.imp (fun hp => by unfold A069869Pieces.Sep A069869Wins.Sep at *; omega)
  obtain ⟨d,dm⟩ := exists_decomp D wins hd dha wgood sep
  let chunk : Piece D → Chunk := fun q => (q.gap,q.payload)
  let ps := d.pieces.map chunk
  have hlens : ps.map (fun q => q.2.length) = (List.range h).flatMap (fun i => List.replicate 11 (i+1)) ++ List.replicate k (h+1) := by
    calc _ = d.pieces.map (fun q => q.len) := by simp [ps,chunk,List.map_map,Function.comp_def,Piece.hsize]
         _ = wins.map Prod.snd := by simpa [List.map_map,Function.comp_def] using congrArg (List.map Prod.snd) dm
         _ = _ := by simpa using wl
  have htop (q : Chunk) (hq : q∈ps) (he : q.2.length=h+1) : q.2.headD 0 ≤ 4 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    have hm : (x.start,x.len)∈wins := dm ▸ List.mem_map_of_mem (f:=fun q => (q.start,q.len)) hx
    have hxlen : x.len = h+1 := x.hsize.symm.trans he
    have ht := (wg _ hm).2.2.2.2.2 hxlen
    change x.payload.headD 0 ≤ 4
    rw [x.hpayload]
    have hz := x.hguard
    have ha : x.start+1 < D.length := by have := x.hlen; omega
    have heq : (D.drop (x.start+1)).take x.len = D[x.start+1] :: ((D.drop (x.start+1)).tail.take (x.len-1)) := by
      have de : D.drop (x.start+1) ≠ [] := by simp; omega
      cases eq : D.drop (x.start+1) with
      | nil => contradiction
      | cons y ys =>
        have hy : y = D[x.start+1] := by simpa [eq] using (List.getElem_drop (xs:=D) (i:=x.start+1) (j:=0) (h:=by simp; omega))
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero x.hlen.ne'; simp [hj,hy]
    rw [heq]; simpa only [D,List.headD_cons,getElem!_pos (ds p) (x.start+1) (show x.start+1 < (ds p).length from ha)] using ht
  obtain ⟨gains,charges⟩ := grouped ps h k hlens htop
  have valid (q : Chunk) (hq : q∈ps) : OK q := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact ⟨x.gap_head, fun y hy => x.hdigits y (List.mem_append_left _ hy),x.hpayload_ne,x.hpayload_head, fun y hy => x.hdigits y (List.mem_append_right _ hy)⟩
  have ht : d.tail.head? ≠ some 0 := d.htail.elim (fun he => by simp [he]) id
  obtain ⟨bs,bw,bc,bsum⟩ := build ps d.tail ht d.htail_digits valid
  have wordEq : ps.flatMap raw ++ d.tail = D := by simpa [ps,chunk,raw,List.flatMap_map,Function.comp_def,List.append_assoc] using d.hconcat
  rw [wordEq] at bw
  have gc := gapBound ps d.tail; rw [wordEq] at gc
  have hcost : 3*A069869Gap.cost D ≤ n := pc
  change 3*((∑ i ∈ Finset.range h, 11*(1+10^(i+1))) + k*(1+10^(h+1)/2)) ≤ 2*n at ch
  have bsle : (base bs).sum ≤ n := by omega
  rw [basesEq] at bw bsle; rw [couponsEq] at bc
  exact A069869Coupon.from_inventory bs n p h k pp bw pm bsle (by omega) (by rw [bc,gains])
end A069869Terminal

namespace A069869Terminal
theorem actual (n : ℕ) (hn : 10^26 ≤ n) (hr : n%3≠0) : ∃ ps : List ℕ, (∀ x ∈ ps, 0<x) ∧ ps.sum=n ∧ Nat.Prime (Nat.ofDigits 10 ((ps.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse)) := tail n hn hr A069869Grouped.realized
end A069869Terminal

/- Endpoint witnesses: ra-5 (H2), ra-8/rs-4 (H1), lg-3 (Mersenne); consolidated by ra-7. Proth proof and repeated-squaring checker adapted from the merged A078680 finite reduction. -/
namespace A069869EndpointPrime.Criterion

/-- A Proth certificate gives primality using only ordinary modular arithmetic. -/
theorem prime_of_certificate (d e a : ℕ)
    (hd : 0 < d) (hbound : d < 2 ^ (e + 1))
    (hcert : (d * 2 ^ (e + 1) + 1) ∣ (a ^ (d * 2 ^ e) + 1)) :
    Nat.Prime (d * 2 ^ (e + 1) + 1) := by
  let N := d * 2 ^ (e + 1) + 1
  let p := N.minFac
  have ht : 0 < (2 : ℕ) ^ (e + 1) := by positivity
  have hN : 1 < N := Nat.lt_add_one_iff.mpr (Nat.succ_le_of_lt (Nat.mul_pos hd ht))
  have hp : Nat.Prime p := Nat.minFac_prime (ne_of_gt hN)
  have hpd : p ∣ N := Nat.minFac_dvd N
  have hp2 : 2 < p := by
    refine lt_of_le_of_ne hp.two_le ?_
    intro he
    have htwo : 2 ∣ N := he.symm ▸ hpd
    obtain ⟨c, hc⟩ := htwo
    dsimp [N] at hc
    rw [pow_succ, ← mul_assoc] at hc
    omega
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  let b := (a : ZMod p) ^ d
  have hplus : ((a ^ (d * 2 ^ e) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hpd.trans hcert)
  have hpow : b ^ (2 ^ e) = -1 := by
    push_cast at hplus
    rw [pow_mul] at hplus
    exact eq_neg_of_add_eq_zero_left hplus
  have hne : b ^ (2 ^ e) ≠ 1 := hpow ▸ ZMod.neg_one_ne_one
  have hb : b ≠ 0 := by
    intro hb
    exact (neg_ne_zero.mpr one_ne_zero) (hpow.symm.trans (by simp [hb]))
  have hnext : b ^ (2 ^ (e + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow]
    norm_num
  have hord : orderOf b = 2 ^ (e + 1) := by
    obtain ⟨k, hk, heq⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hnext)
    have hnk : ¬ k ≤ e := by
      intro hle
      have hdiv : orderOf b ∣ 2 ^ e := heq ▸ pow_dvd_pow 2 hle
      exact hne (orderOf_dvd_iff_pow_eq_one.mp hdiv)
    have hke : k = e + 1 := by omega
    simpa only [hke] using heq
  have hlarge : 2 ^ (e + 1) ≤ p - 1 :=
    Nat.le_of_dvd (by omega) (hord ▸ ZMod.orderOf_dvd_card_sub_one hb)
  by_contra hnot
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  dsimp [N] at hsq
  have hpp : 2 ^ (e + 1) + 1 ≤ p := by omega
  have hmul : d * 2 ^ (e + 1) < (2 : ℕ) ^ (e + 1) * 2 ^ (e + 1) :=
    Nat.mul_lt_mul_of_pos_right hbound ht
  nlinarith [Nat.mul_self_le_mul_self hpp]

theorem prime_of_mod_certificate (d e a : ℕ)
    (hd : 0 < d) (hbound : d < 2 ^ (e + 1))
    (hcert : (a ^ (d * 2 ^ e)) % (d * 2 ^ (e + 1) + 1) = d * 2 ^ (e + 1)) :
    Nat.Prime (d * 2 ^ (e + 1) + 1) := by
  apply prime_of_certificate d e a hd hbound
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hcert]
  have hmod : 1 % (d * 2 ^ (e + 1) + 1) = 1 :=
    Nat.mod_eq_of_lt (Nat.lt_add_one_iff.mpr (Nat.succ_le_of_lt (by positivity)))
  rw [hmod, Nat.mod_self]

end A069869EndpointPrime.Criterion

namespace A069869EndpointPrime

/-- Compute a modular power by repeated squaring, reducing after each multiplication. -/
private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

theorem cast_modPower (a n m : ℕ) : (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private def squareIter (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => squareIter m j ((x * x) % m)

theorem cast_squareIter (m j x : ℕ) :
    (squareIter m j x : ZMod m) = (x : ZMod m) ^ (2 ^ j) := by
  induction j generalizing x with
  | zero => simp [squareIter]
  | succ j ih =>
    rw [squareIter, ih, ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul, pow_succ']

private def checkWitness (k e a : ℕ) : Bool :=
  let t := k * 2 ^ e
  decide (0 < e ∧ k < 2 ^ e ∧ 65536 ≤ t) &&
    squareIter (t + 1) (e - 1) (modPower a k (t + 1)) == t

theorem witness_semantics {k e a : ℕ} (hc : checkWitness k e a = true) :
    0 < e ∧ k < 2 ^ e ∧ 65536 ≤ k * 2 ^ e ∧
      a ^ (k * 2 ^ (e - 1)) ≡ k * 2 ^ e [MOD k * 2 ^ e + 1] := by
  unfold checkWitness at hc
  let t := k * 2 ^ e
  have ⟨hc₁, hc₂⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨he, hk, ht⟩ := of_decide_eq_true hc₁
  have hmod : squareIter (t + 1) (e - 1) (modPower a k (t + 1)) = t := beq_iff_eq.mp hc₂
  have hcast := cast_squareIter (t + 1) (e - 1) (modPower a k (t + 1))
  rw [hmod, cast_modPower, ← pow_mul, ← Nat.cast_pow] at hcast
  exact ⟨he, hk, ht, (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast.symm⟩


private theorem primeOfCheck (d j a : ℕ) (hd : 0 < d) (hc : checkWitness d (j+1) a = true) :
    Nat.Prime (d * 2^(j+1)+1) := by
  obtain ⟨_, hb, _, hm⟩ := witness_semantics hc
  apply Criterion.prime_of_mod_certificate d j a hd hb
  change _ % _ = _ % _ at hm
  have hcert := hm.trans (Nat.mod_eq_of_lt
    (Nat.lt_succ_self (d * 2 ^ (j + 1))))
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hcert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p49563_1224 : Nat.Prime (49563 * 2^1224 + 1) :=
  primeOfCheck 49563 1223 11 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p50811_300 : Nat.Prime (50811 * 2^300 + 1) :=
  primeOfCheck 50811 299 5 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p64083_498 : Nat.Prime (64083 * 2^498 + 1) :=
  primeOfCheck 64083 497 5 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p3_3168 : Nat.Prime (3 * 2^3168 + 1) :=
  primeOfCheck 3 3167 11 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p3_3189 : Nat.Prime (3 * 2^3189 + 1) :=
  primeOfCheck 3 3188 5 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p301_184 : Nat.Prime (301 * 2^184 + 1) :=
  primeOfCheck 301 183 3 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p54017_2007 : Nat.Prime (54017 * 2^2007 + 1) :=
  primeOfCheck 54017 2006 3 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p257_279 : Nat.Prime (257 * 2^279 + 1) :=
  primeOfCheck 257 278 3 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p39623_1977 : Nat.Prime (39623 * 2^1977 + 1) :=
  primeOfCheck 39623 1976 3 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p469_190 : Nat.Prime (469 * 2^190 + 1) :=
  primeOfCheck 469 189 3 (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem p8929_1966 : Nat.Prime (8929 * 2^1966 + 1) :=
  primeOfCheck 8929 1965 3 (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem m2203 : Nat.Prime (2^2203 - 1) := by
  change Nat.Prime (mersenne 2203)
  apply lucas_lehmer_sufficiency 2203 (by decide)
  norm_num

theorem allTwelve : Nat.Prime (49563 * 2^1224 + 1) ∧
    Nat.Prime (50811 * 2^300 + 1) ∧
    Nat.Prime (64083 * 2^498 + 1) ∧
    Nat.Prime (3 * 2^3168 + 1) ∧
    Nat.Prime (3 * 2^3189 + 1) ∧
    Nat.Prime (301 * 2^184 + 1) ∧
    Nat.Prime (54017 * 2^2007 + 1) ∧
    Nat.Prime (257 * 2^279 + 1) ∧
    Nat.Prime (39623 * 2^1977 + 1) ∧
    Nat.Prime (469 * 2^190 + 1) ∧
    Nat.Prime (8929 * 2^1966 + 1) ∧
    Nat.Prime (2^2203 - 1) :=
  ⟨p49563_1224, p50811_300, p64083_498, p3_3168, p3_3189, p301_184, p54017_2007, p257_279, p39623_1977, p469_190, p8929_1966, m2203⟩
end A069869EndpointPrime
/- A069869: combined finite base checker. Ordered one/two-part witnesses follow the small-base constructions of lg-3, ra-3, ra-4, ax-ar-4, ra-7; new packed witness-byte encoding and tables by ra-8. -/
namespace A069869Tiny
def cat (L : List ℕ) : ℕ := Nat.ofDigits 10 ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse)
def Has (n : ℕ) : Prop := ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ L.sum = n ∧ (cat L).Prime
private def parts (n code : ℕ) : List ℕ :=
  let k := (code+1)/2
  if code=0 then [n] else if code%2=1 then [n-k,k] else [k,n-k]
private abbrev GoodPrime := {m : ℕ // Nat.Prime m}
private def pp (m : ℕ) (hp : m.Prime := by norm_num1) : GoodPrime := ⟨m,hp⟩
private instance : Inhabited GoodPrime := ⟨⟨2,Nat.prime_two⟩⟩
private def one (r s codes : ℕ) (ps : Array GoodPrime) (i : ℕ) : Bool :=
  let n := r+9*(s+i)
  let L := parts n ((codes >>> (8*i)) % 256)
  L.all (fun x => decide (0<x)) && decide (L.sum=n) && decide (cat L = ps[i]!.val)
private theorem readBlock {r s len codes n : ℕ} {ps : Array GoodPrime} (hcheck : (List.range len).all (one r s codes ps) = true)
    (hr : n%9=r) (hl : s≤n/9) (hu : n/9<s+len) : Has n := by
  let i := n/9-s
  have hi : i ∈ List.range len := List.mem_range.mpr (by dsimp [i]; omega)
  have hn : r+9*(s+i)=n := by dsimp [i]; omega
  have h := List.all_eq_true.mp hcheck _ hi
  simp only [one, hn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨_,h.1.1,h.1.2,h.2.symm ▸ ps[i]!.property⟩
private def ab1_1 : Array GoodPrime := #[pp 19,pp 19,pp 127,pp 37,pp 379,pp 487,pp 163,pp 73,pp 181,pp 487,pp 199,pp 109,pp 1117,pp 127,pp 1279,pp 1423,pp 1153,pp 163,pp 1171,pp 181,pp 1873,pp 199,pp 1999,pp 2089,pp 2179,pp 2269,pp 2377,pp 2251,pp 2539,pp 271,pp 1279,pp 2287]
private theorem b1_1 : (List.range 32).all (one 1 1 0x4020011040d11111111000500020002051100020002080200020d1100020002 ab1_1) = true := by decide +kernel
private def ab1_33 : Array GoodPrime := #[pp 1297,pp 307,pp 3079,pp 3169,pp 3259,pp 2341,pp 3457,pp 3529,pp 3637,pp 379,pp 3853,pp 397,pp 4051,pp 14401,pp 1423,pp 433,pp 4339,pp 4447,pp 1459,pp 2467,pp 11467,pp 487,pp 4933,pp 2503,pp 3511,pp 523,pp 1531,pp 541,pp 1549,pp 2557,pp 1567,pp 577]
private theorem b1_33 : (List.range 32).all (one 1 33 0x2040200020006040500160402081100021c010005000d110d041111110002 ab1_33) = true := by decide +kernel
private def ab1_65 : Array GoodPrime := #[pp 3583,pp 2593,pp 11593,pp 613,pp 1621,pp 631,pp 3637,pp 2647,pp 1657,pp 4663,pp 3673,pp 2683,pp 1693,pp 6949,pp 3709,pp 2719,pp 3727,pp 739,pp 1747,pp 757,pp 7759,pp 7669,pp 1783,pp 2791,pp 1801,pp 811,pp 8191,pp 829,pp 8317,pp 6841,pp 3853,pp 4861]
private theorem b1_65 : (List.range 32).all (one 1 65 0x8060c0d000100020402110e0002000604061102040608020406000200160406 ab1_65) = true := by decide +kernel
private def ab1_97 : Array GoodPrime := #[pp 1873,pp 883,pp 3889,pp 8893,pp 3907,pp 919,pp 5923,pp 937,pp 3943,pp 2953,pp 9613,pp 2971,pp 9739,pp 991,pp 1999,pp 1009,pp 10099,pp 10243,pp 10333,pp 10369,pp 10459,pp 1063,pp 10639,pp 10729,pp 10837,pp 10909,pp 11071,pp 1117,pp 11197,pp 11287,pp 1021123,pp 1153]
private theorem b1_97 : (List.range 32).all (one 1 97 0xf50d0d0001110d11110011110505110002001104050406000a000610060002 ab1_97) = true := by decide +kernel
private def ab1_129 : Array GoodPrime := #[pp 11161,pp 1171,pp 11719,pp 11827,pp 11197,pp 12007,pp 12097,pp 12241,pp 12277,pp 12421,pp 11251,pp 12547,pp 12619,pp 1279,pp 11287,pp 1297,pp 12979,pp 21313,pp 13159,pp 13249,pp 13339,pp 81343,pp 13537,pp 13627,pp 91369,pp 13789,pp 13879,pp 130699,pp 131797,pp 1423,pp 14293,pp 14347]
private theorem b1_129 : (List.range 32).all (one 1 129 0xd0500c1c51111120d0d101111110411000200110d02010d010d0d020d110002 ab1_129) = true := by decide +kernel
private def ab1_161 : Array GoodPrime := #[pp 14419,pp 1459,pp 11467,pp 61471,pp 14779,pp 14869,pp 11503,pp 15121,pp 15139,pp 1531,pp 15319,pp 1549,pp 71551,pp 1567,pp 15679,pp 15787,pp 11593,pp 21601,pp 16057,pp 1621,pp 16273,pp 16363,pp 16417,pp 1657,pp 16633,pp 16741,pp 16759,pp 1693,pp 11701,pp 17029,pp 11719,pp 17209]
private theorem b1_161 : (List.range 32).all (one 1 161 0x1102110200110105000d0505000d04020d11000e00110011010211110c020011 ab1_161) = true := by decide +kernel
private def ab1_193 : Array GoodPrime := #[pp 17299,pp 1747,pp 17497,pp 17569,pp 17659,pp 1783,pp 17839,pp 1801,pp 91801,pp 18127,pp 11827,pp 18289,pp 18379,pp 18523,pp 11863,pp 1873,pp 18757,pp 41887,pp 18919,pp 19009,pp 51913,pp 19207,pp 19333,pp 19387,pp 11953,pp 19603,pp 11971,pp 19801,pp 19819,pp 1999,pp 12007,pp 2017]
private theorem b1_193 : (List.range 32).all (one 1 193 0x20011010205020d050d0a1111080d0002051111020d1200110011110d0011 ab1_193) = true := by decide +kernel
private def ab1_225 : Array GoodPrime := #[pp 20233,pp 20269,pp 12043,pp 2053,pp 20593,pp 102061,pp 20719,pp 2089,pp 12097,pp 21061,pp 72109,pp 21169,pp 21277,pp 2143,pp 21493,pp 2161,pp 21673,pp 2179,pp 21799,pp 21943,pp 21997,pp 22123,pp 22159,pp 22303,pp 12241,pp 2251,pp 22573,pp 2269,pp 12277,pp 2287,pp 52291,pp 22303]
private theorem b1_225 : (List.range 32).all (one 1 225 0x40a0002000500020511050d051100050005000d110e01020011140500021105 ab1_225) = true := by decide +kernel
private def ab1_257 : Array GoodPrime := #[pp 23059,pp 23167,pp 23293,pp 2341,pp 23473,pp 23509,pp 23599,pp 2377,pp 23833,pp 23869,pp 23977,pp 24049,pp 12421,pp 24229,pp 24337,pp 22447,pp 12457,pp 2467,pp 24697,pp 22483,pp 24859,pp 2503,pp 12511,pp 2521,pp 25219,pp 2539,pp 12547,pp 2557,pp 25579,pp 22573,pp 12583,pp 2593]
private theorem b1_257 : (List.range 32).all (one 1 257 0x204110002001100020011040d0002040d1102110d11050011110500050d11 ab1_257) = true := by decide +kernel
private def ab1_289 : Array GoodPrime := #[pp 12601,pp 26029,pp 12619,pp 26209,pp 12637,pp 2647,pp 26479,pp 26641,pp 26713,pp 2683,pp 26839,pp 22699,pp 27073,pp 2719,pp 27253,pp 27361,pp 27397,pp 27487,pp 12763,pp 102763,pp 12781,pp 2791,pp 12799,pp 22807,pp 28099,pp 2710117,pp 28279,pp 28387,pp 12853,pp 22861,pp 28657,pp 28729]
private theorem b1_289 : (List.range 32).all (one 1 289 0x110d04020d11e9110402000214020d0d01050005041100050111000211021102 ab1_289) = true := by decide +kernel
private def ab1_321 : Array GoodPrime := #[pp 12889,pp 28909,pp 12907,pp 2917,pp 29179,pp 29269,pp 32941,pp 2953,pp 29611,pp 2971,pp 12979,pp 29863,pp 29917,pp 29989,pp 30097,pp 30169,pp 13033,pp 23041,pp 30493,pp 3061,pp 30637,pp 3079,pp 30817,pp 43093,pp 31033,pp 31069,pp 31159,pp 23131,pp 31357,pp 103141,pp 13159,pp 3169]
private theorem b1_321 : (List.range 32).all (one 1 321 0x2140d04111105080d000d00050402110d110d050200010006111100021102 ab1_321) = true := by decide +kernel
private def ab1_353 : Array GoodPrime := #[pp 13177,pp 3187,pp 73189,pp 23203,pp 32059,pp 32203,pp 32257,pp 32401,pp 13249,pp 3259,pp 13267,pp 32707,pp 32779,pp 23293,pp 33013]
private theorem b1_353 : (List.range 15).all (one 1 353 0x504110d020002010d0511040e0002 ab1_353) = true := by decide +kernel
theorem r1 (n : ℕ) (hl : 1<n) (hu : n≤3304) (hr : n%9=1) : Has n := by
  by_cases h : n/9 < 33
  · exact readBlock (ps := ab1_1) b1_1 hr (by omega) h
  by_cases h : n/9 < 65
  · exact readBlock (ps := ab1_33) b1_33 hr (by omega) h
  by_cases h : n/9 < 97
  · exact readBlock (ps := ab1_65) b1_65 hr (by omega) h
  by_cases h : n/9 < 129
  · exact readBlock (ps := ab1_97) b1_97 hr (by omega) h
  by_cases h : n/9 < 161
  · exact readBlock (ps := ab1_129) b1_129 hr (by omega) h
  by_cases h : n/9 < 193
  · exact readBlock (ps := ab1_161) b1_161 hr (by omega) h
  by_cases h : n/9 < 225
  · exact readBlock (ps := ab1_193) b1_193 hr (by omega) h
  by_cases h : n/9 < 257
  · exact readBlock (ps := ab1_225) b1_225 hr (by omega) h
  by_cases h : n/9 < 289
  · exact readBlock (ps := ab1_257) b1_257 hr (by omega) h
  by_cases h : n/9 < 321
  · exact readBlock (ps := ab1_289) b1_289 hr (by omega) h
  by_cases h : n/9 < 353
  · exact readBlock (ps := ab1_321) b1_321 hr (by omega) h
  exact readBlock (ps := ab1_353) b1_353 hr (by omega) (by omega)
private def ab2_0 : Array GoodPrime := #[pp 2,pp 11,pp 137,pp 29,pp 137,pp 47,pp 353,pp 263,pp 173,pp 83,pp 191,pp 101,pp 1019,pp 1109,pp 1217,pp 137,pp 1433,pp 1487,pp 1163,pp 173,pp 1181,pp 191,pp 1973,pp 2027,pp 1217,pp 227,pp 2297,pp 2243,pp 2459,pp 263,pp 2657,pp 281]
private theorem b2_0 : (List.range 32).all (one 2 0 0xd0011040d00020d05000200020d05000d11110002000204060002000d0000 ab2_0) = true := by decide +kernel
private def ab2_32 : Array GoodPrime := #[pp 1289,pp 2297,pp 1307,pp 317,pp 3251,pp 2333,pp 3359,pp 353,pp 1361,pp 3701,pp 3719,pp 389,pp 3917,pp 3989,pp 3413,pp 2423,pp 1433,pp 443,pp 1451,pp 461,pp 3467,pp 479,pp 1487,pp 4493,pp 5051,pp 5087,pp 1523,pp 2531,pp 3539,pp 2549,pp 1559,pp 569]
private theorem b2_32 : (List.range 32).all (one 2 32 0x2040604020d0108020006000200020406110d001101020011040100020402 ab2_32) = true := by decide +kernel
private def ab2_64 : Array GoodPrime := #[pp 5573,pp 587]
private theorem b2_64 : (List.range 2).all (one 2 64 0xa ab2_64) = true := by decide +kernel
theorem r2 (n : ℕ) (hl : 1<n) (hu : n≤587) (hr : n%9=2) : Has n := by
  by_cases h : n/9 < 32
  · exact readBlock (ps := ab2_0) b2_0 hr (by omega) h
  by_cases h : n/9 < 64
  · exact readBlock (ps := ab2_32) b2_32 hr (by omega) h
  exact readBlock (ps := ab2_64) b2_64 hr (by omega) (by omega)
private def ab4_0 : Array GoodPrime := #[pp 13,pp 13,pp 139,pp 31,pp 139,pp 409,pp 157,pp 67,pp 373,pp 283,pp 193,pp 103,pp 1039,pp 1129,pp 1129,pp 139,pp 1399,pp 157,pp 1579,pp 1669,pp 1759,pp 193,pp 1201,pp 211,pp 2137,pp 229,pp 1237,pp 2389,pp 2551,pp 4261,pp 2659,pp 283]
private theorem b4_0 : (List.range 32).all (one 4 0 0x1108011102000d000200111111001100021111000204060002110200110002 ab4_0) = true := by decide +kernel
private def ab4_32 : Array GoodPrime := #[pp 1291,pp 3001,pp 3019,pp 3109,pp 1327,pp 337,pp 3343,pp 3469,pp 3361,pp 373,pp 1381,pp 2389,pp 1399,pp 409,pp 4099,pp 4243,pp 3433,pp 4423,pp 1453,pp 463,pp 1471,pp 4729,pp 1489,pp 499,pp 4999,pp 4513,pp 5179,pp 5323,pp 1543,pp 2551,pp 3559,pp 571]
private theorem b4_32 : (List.range 32).all (one 4 32 0x6040205110811000211020002050605110002040200061106000211110102 ab4_32) = true := by decide +kernel
private def ab4_64 : Array GoodPrime := #[pp 1579,pp 5827,pp 1597,pp 607,pp 3613,pp 4621,pp 3631,pp 643,pp 5647,pp 661,pp 1669,pp 2677,pp 5683,pp 6691,pp 5701,pp 2713,pp 1723,pp 733,pp 1741,pp 751,pp 1759,pp 769,pp 1777,pp 787,pp 3793,pp 2803,pp 8059,pp 823,pp 1831,pp 8329,pp 3847,pp 859]
private theorem b4_64 : (List.range 32).all (one 4 64 0x61102001104060002000200020002040a0c0a0402000a0006080600020d02 ab4_64) = true := by decide +kernel
private def ab4_96 : Array GoodPrime := #[pp 1867,pp 877,pp 5881,pp 8887,pp 9013,pp 4909,pp 3919,pp 8923,pp 7933,pp 8941,pp 5953,pp 967,pp 9679,pp 9769,pp 1993,pp 4999,pp 10039,pp 1021,pp 10273,pp 1039,pp 10399,pp 61051,pp 10597,pp 10687,pp 10831,pp 1093,pp 10939,pp 11047,pp 11119,pp 1129,pp 11299,pp 11443]
private theorem b4_96 : (List.range 32).all (one 4 96 0x51100020d1100010d0d0c110005001108021111000a100e100608050d0a0002 ab4_96) = true := by decide +kernel
private def ab4_128 : Array GoodPrime := #[pp 11497,pp 11587,pp 11173,pp 11821,pp 11839,pp 1201,pp 12037,pp 12109,pp 12253,pp 1237,pp 12379,pp 12487,pp 12577,pp 12703,pp 12739,pp 1291,pp 11299,pp 13009,pp 11317,pp 1327,pp 13297,pp 13441,pp 11353,pp 13567,pp 13693,pp 1381,pp 13873,pp 1399,pp 13999,pp 14107,pp 14197,pp 14323]
private theorem b4_128 : (List.range 32).all (one 4 128 0x50d0d11000500050d02010d000211020011050d0d110005110d001101020d0d ab4_128) = true := by decide +kernel
private def ab4_160 : Array GoodPrime := #[pp 11443,pp 1453,pp 14557,pp 1471,pp 14737,pp 1489,pp 11497,pp 15061,pp 31513,pp 15187,pp 15259,pp 1543,pp 11551,pp 15583,pp 15619,pp 1579,pp 11587,pp 1597,pp 16033,pp 16069,pp 16231,pp 16249,pp 16339,pp 16447,pp 16519,pp 1669,pp 11677,pp 16843,pp 16879,pp 16987,pp 17077,pp 1723]
private theorem b4_160 : (List.range 32).all (one 4 160 0xd0d11050200110d111101110500020011050200110d060102000d000d0002 ab4_160) = true := by decide +kernel
private def ab4_192 : Array GoodPrime := #[pp 11731,pp 1741,pp 17419,pp 1759,pp 17599,pp 1777,pp 17851,pp 17923,pp 17959,pp 18049,pp 11821,pp 1831,pp 11839,pp 18427,pp 18517,pp 1867,pp 18679,pp 18787,pp 18859,pp 1786117,pp 51907,pp 19183,pp 19219,pp 19309,pp 19417,pp 19489,pp 19597,pp 19687,pp 19759,pp 1993,pp 19993,pp 2011]
private theorem b4_192 : (List.range 32).all (one 4 192 0x500110d0d110d1111050ae9110d11000d0d02000211110501001100110002 ab4_192) = true := by decide +kernel
private def ab4_224 : Array GoodPrime := #[pp 20173,pp 2029,pp 12037,pp 20389,pp 20479,pp 20641,pp 12073,pp 2083,pp 20857,pp 20929,pp 12109,pp 21163,pp 92119,pp 2137,pp 21379,pp 21487,pp 12163,pp 21649,pp 21739,pp 22189,pp 21937,pp 22027,pp 22153,pp 22189,pp 22279,pp 22369,pp 12253,pp 22549,pp 22639,pp 2281,pp 12289,pp 22963]
private theorem b4_224 : (List.range 32).all (one 4 224 0x50200111102111111050d0d041111020d1100120502110d0002011111020005 ab4_224) = true := by decide +kernel
private def ab4_256 : Array GoodPrime := #[pp 23017,pp 23143,pp 23197,pp 23269,pp 12343,pp 42349,pp 23539,pp 2371]
private theorem b4_256 : (List.range 8).all (one 4 256 0x110802110d050d ab4_256) = true := by decide +kernel
theorem r4 (n : ℕ) (hl : 1<n) (hu : n≤2371) (hr : n%9=4) : Has n := by
  by_cases h : n/9 < 32
  · exact readBlock (ps := ab4_0) b4_0 hr (by omega) h
  by_cases h : n/9 < 64
  · exact readBlock (ps := ab4_32) b4_32 hr (by omega) h
  by_cases h : n/9 < 96
  · exact readBlock (ps := ab4_64) b4_64 hr (by omega) h
  by_cases h : n/9 < 128
  · exact readBlock (ps := ab4_96) b4_96 hr (by omega) h
  by_cases h : n/9 < 160
  · exact readBlock (ps := ab4_128) b4_128 hr (by omega) h
  by_cases h : n/9 < 192
  · exact readBlock (ps := ab4_160) b4_160 hr (by omega) h
  by_cases h : n/9 < 224
  · exact readBlock (ps := ab4_192) b4_192 hr (by omega) h
  by_cases h : n/9 < 256
  · exact readBlock (ps := ab4_224) b4_224 hr (by omega) h
  exact readBlock (ps := ab4_256) b4_256 hr (by omega) (by omega)
private def ab5_0 : Array GoodPrime := #[pp 5,pp 59,pp 23,pp 131,pp 41,pp 149,pp 59,pp 167,pp 743,pp 383,pp 293,pp 599,pp 113,pp 1193,pp 131,pp 1319,pp 149,pp 1499,pp 167,pp 1697,pp 1787,pp 1193,pp 1949,pp 2039,pp 2129,pp 1229,pp 239,pp 2399,pp 257,pp 2579,pp 2273,pp 1283]
private theorem b5_0 : (List.range 32).all (one 5 0 0x2041100110002111111020d0d001100110005000a0406050200020002000a00 ab5_0) = true := by decide +kernel
private def ab5_32 : Array GoodPrime := #[pp 293,pp 1301,pp 311,pp 1319,pp 3209,pp 3299,pp 347,pp 3533,pp 3623,pp 1373,pp 383,pp 3389,pp 401,pp 1409,pp 419,pp 1427,pp 4289,pp 4397,pp 4451,pp 3461,pp 4649,pp 1481,pp 491,pp 1499,pp 509,pp 5099,pp 4523,pp 3533,pp 2543,pp 1553,pp 563,pp 1571]
private theorem b5_32 : (List.range 32).all (one 5 32 0x2000204060811000200021106080d1102000200060002050500111102000200 ab5_32) = true := by decide +kernel
private def ab5_64 : Array GoodPrime := #[pp 2579,pp 7583,pp 599,pp 1607,pp 617,pp 3623,pp 2633,pp 5639,pp 653,pp 3659,pp 6701,pp 3677,pp 2687,pp 1697,pp 4703,pp 5711,pp 4721,pp 1733,pp 743,pp 7457,pp 761,pp 3767,pp 2777,pp 1787,pp 797,pp 3803,pp 8069,pp 1823,pp 6827,pp 9833,pp 8429,pp 7853]
private theorem b5_64 : (List.range 32).all (one 5 64 0xe11120c02110600020406000d0002080a080204060106000a04060002000e04 ab5_64) = true := by decide +kernel
private def ab5_96 : Array GoodPrime := #[pp 6863,pp 1877,pp 887,pp 8933,pp 2903,pp 1913,pp 4919,pp 1931,pp 941]
private theorem b5_96 : (List.range 9).all (one 5 96 0x20802040500020c ab5_96) = true := by decide +kernel
theorem r5 (n : ℕ) (hl : 1<n) (hu : n≤941) (hr : n%9=5) : Has n := by
  by_cases h : n/9 < 32
  · exact readBlock (ps := ab5_0) b5_0 hr (by omega) h
  by_cases h : n/9 < 64
  · exact readBlock (ps := ab5_32) b5_32 hr (by omega) h
  by_cases h : n/9 < 96
  · exact readBlock (ps := ab5_64) b5_64 hr (by omega) h
  exact readBlock (ps := ab5_96) b5_96 hr (by omega) (by omega)
private def ab7_0 : Array GoodPrime := #[pp 7,pp 79,pp 223,pp 277,pp 43,pp 151,pp 61,pp 367,pp 79,pp 853,pp 97,pp 997,pp 1069,pp 1123,pp 1249,pp 4597,pp 151,pp 6199,pp 1609,pp 1699,pp 1789,pp 1879,pp 1987,pp 1213,pp 223,pp 1231,pp 241,pp 1249,pp 16693,pp 2617,pp 277,pp 2797]
private theorem b7_0 : (List.range 32).all (one 7 0 0xd000db902000200020d111111117a005a1102110d000500060002000d040e00 ab7_0) = true := by decide +kernel
private def ab7_32 : Array GoodPrime := #[pp 2293,pp 1303,pp 313,pp 1321,pp 331,pp 3319,pp 349,pp 3499,pp 367,pp 3373,pp 2383,pp 3391,pp 3967,pp 4057,pp 421,pp 1429,pp 439,pp 1447,pp 457,pp 3463,pp 2473,pp 1483,pp 4903,pp 3499,pp 4507,pp 3517,pp 5209,pp 11527,pp 547,pp 5479,pp 4561,pp 3571]
private theorem b7_32 : (List.range 32).all (one 7 32 0x608110016110608060502040600020002000d0d060406001100110002000204 ab7_32) = true := by decide +kernel
private def ab7_64 : Array GoodPrime := #[pp 5749,pp 5839,pp 601,pp 1609,pp 619,pp 1627,pp 6343,pp 3643,pp 4651,pp 1663,pp 673,pp 6793,pp 691,pp 1699,pp 709,pp 19699,pp 727,pp 3733,pp 7369,pp 1753,pp 4759,pp 3769,pp 10771,pp 1789,pp 2797,pp 8017,pp 4813,pp 3823]
private theorem b7_64 : (List.range 28).all (one 7 64 0x6080d04021406080211060026000200050002080605020002001111 ab7_64) = true := by decide +kernel
theorem r7 (n : ℕ) (hl : 1<n) (hu : n≤826) (hr : n%9=7) : Has n := by
  by_cases h : n/9 < 32
  · exact readBlock (ps := ab7_0) b7_0 hr (by omega) h
  by_cases h : n/9 < 64
  · exact readBlock (ps := ab7_32) b7_32 hr (by omega) h
  exact readBlock (ps := ab7_64) b7_64 hr (by omega) (by omega)
private def ab8_0 : Array GoodPrime := #[pp 17,pp 17,pp 179,pp 233,pp 359,pp 53,pp 359,pp 71,pp 179,pp 89,pp 197,pp 107,pp 1097,pp 1187,pp 1259,pp 1367,pp 1151,pp 1583,pp 1619,pp 179,pp 1187,pp 197,pp 1979,pp 2069,pp 1223,pp 233,pp 2339,pp 251,pp 1259,pp 269,pp 1277,pp 2789]
private theorem b8_0 : (List.range 32).all (one 8 0 0x110200020011000211110002001105020d110d0d000200020006001104110002 ab8_0) = true := by decide +kernel
private def ab8_32 : Array GoodPrime := #[pp 2879,pp 2969,pp 5309,pp 3167,pp 3257,pp 2339,pp 3347,pp 359,pp 1367,pp 3761,pp 3779,pp 2393,pp 4013,pp 2411,pp 4139,pp 431,pp 1439,pp 449,pp 4517,pp 467,pp 4679,pp 4481,pp 1493,pp 503,pp 1511,pp 521,pp 3527,pp 5309,pp 5399,pp 557,pp 5651,pp 5669]
private theorem b8_32 : (List.range 32).all (one 8 32 0x110100111106000200020811000d000200110405041101020006040d0d0a1111 ab8_32) = true := by decide +kernel
private def ab8_64 : Array GoodPrime := #[pp 1583,pp 593,pp 1601,pp 2609,pp 1619,pp 6263,pp 1637,pp 647,pp 5651,pp 2663,pp 3671,pp 683,pp 6857,pp 701,pp 1709,pp 719,pp 7253,pp 4733,pp 5741,pp 2753,pp 3761,pp 773,pp 3779,pp 2789,pp 3797,pp 809,pp 5813,pp 827,pp 3833,pp 2843,pp 3851,pp 863]
private theorem b8_64 : (List.range 32).all (one 8 64 0x60406000a000604060006040a08050002000d0006040a0002050204020002 ab8_64) = true := by decide +kernel
private def ab8_96 : Array GoodPrime := #[pp 1871,pp 881,pp 1889,pp 2897,pp 1907,pp 6911,pp 3923,pp 4931,pp 5939,pp 953,pp 9539,pp 971,pp 1979,pp 6983,pp 1997,pp 8999,pp 10079,pp 10169,pp 10259,pp 41039,pp 10457,pp 1061,pp 10691,pp 10709,pp 10799,pp 1097,pp 10979,pp 11069,pp 11159,pp 11321,pp 11393,pp 1151]
private theorem b8_96 : (List.range 32).all (one 8 96 0x50111111100111101000d0811111110020c020011000a08060c0204020002 ab8_96) = true := by decide +kernel
private def ab8_128 : Array GoodPrime := #[pp 11159,pp 11681,pp 11177,pp 1187,pp 11897,pp 11969,pp 11213,pp 1223,pp 12239,pp 12329,pp 12437,pp 1259,pp 12653,pp 1277,pp 118799,pp 12923,pp 12959,pp 13049,pp 11321,pp 13229,pp 13337,pp 13463,pp 13499,pp 1367,pp 13679,pp 13841,pp 11393,pp 13967,pp 11411,pp 21419,pp 1307123,pp 1439]
private theorem b8_128 : (List.range 32).all (one 8 128 0xf504020d0201110011050d1102111105c50005000d11110002110d00020102 ab8_128) = true := by decide +kernel
theorem r8 (n : ℕ) (hl : 1<n) (hu : n≤1439) (hr : n%9=8) : Has n := by
  by_cases h : n/9 < 32
  · exact readBlock (ps := ab8_0) b8_0 hr (by omega) h
  by_cases h : n/9 < 64
  · exact readBlock (ps := ab8_32) b8_32 hr (by omega) h
  by_cases h : n/9 < 96
  · exact readBlock (ps := ab8_64) b8_64 hr (by omega) h
  by_cases h : n/9 < 128
  · exact readBlock (ps := ab8_96) b8_96 hr (by omega) h
  exact readBlock (ps := ab8_128) b8_128 hr (by omega) (by omega)
theorem small (n : ℕ) (hl : 1<n)
    (h : (n%9=1 ∧ n≤3304) ∨ (n%9=2 ∧ n≤587) ∨ (n%9=4 ∧ n≤2371) ∨
         (n%9=5 ∧ n≤941) ∨ (n%9=7 ∧ n≤826) ∨ (n%9=8 ∧ n≤1439)) : Has n := by
  rcases h with h|h|h|h|h|h
  · exact r1 n hl h.2 h.1
  · exact r2 n hl h.2 h.1
  · exact r4 n hl h.2 h.1
  · exact r5 n hl h.2 h.1
  · exact r7 n hl h.2 h.1
  · exact r8 n hl h.2 h.1
end A069869Tiny

/-! Generic, independently checkable interval-DP proof object for A069869. No root assertion. -/
namespace A069869Coverage

def digits (v : ℕ) : List ℕ := (Nat.digits 10 v).reverse

def Realized (word : List ℕ) (z : ℕ) : Prop :=
  ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ L.sum = z ∧ L.flatMap digits = word

/-- Pruning requires no rule: one need only retain derivations for the selected nodes. -/
inductive Cert : List ℕ → ℕ → ℕ → Prop
  | nil : Cert [] 0 0
  | extend {w : List ℕ} {a b : ℕ} (h : Cert w a b) (v : ℕ) (pos : 0 < v) :
      Cert (w ++ digits v) (a+v) (b+v)
  | merge {w : List ℕ} {a b c d : ℕ} (left : Cert w a b) (right : Cert w c d)
      (same : a%9 = c%9) (touch : c ≤ b+9) : Cert w a (max b d)

lemma Cert.sound {w : List ℕ} {a b : ℕ} (h : Cert w a b) :
    ∀ z : ℕ, a ≤ z → z ≤ b → z%9 = a%9 → Realized w z := by
  induction h with
  | nil =>
    intro z _ hz _
    have he : z = 0 := by omega
    subst z
    exact ⟨[], by simp, rfl, rfl⟩
  | @extend w a b h v hv ih =>
    intro z hlo hhi hres
    obtain ⟨L, hpos, hsum, hword⟩ := ih (z-v) (by omega) (by omega) (by omega)
    refine ⟨L ++ [v], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hL | hV
      · exact hpos x hL
      · rw [List.mem_singleton.mp hV]
        exact hv
    · simpa only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, hsum] using
        (show (z-v)+v = z by omega)
    · simp [List.flatMap_append, hword]
  | @merge w a b c d _ _ same touch ih₁ ih₂ =>
    intro z hlo hhi hres
    by_cases hz : z ≤ b
    · exact ih₁ z hlo hz hres
    · exact ih₂ z (by omega) (by omega) (by omega)

/-- Deliberately uses the literal expression defining the canonical positive-part prime predicate. -/
theorem Cert.hasPartitionPrime {w : List ℕ} {a b n : ℕ} (h : Cert w a b)
    (ha : a ≤ n) (hb : n ≤ b) (hm : n%9 = a%9)
    (hp : Nat.Prime (Nat.ofDigits 10 w.reverse)) :
    ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ L.sum = n ∧
      Nat.Prime (Nat.ofDigits 10 ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse)) := by
  obtain ⟨L, hl, hs, hw⟩ := h.sound n ha hb hm
  refine ⟨L, hl, hs, ?_⟩
  change Nat.Prime (Nat.ofDigits 10 (L.flatMap digits).reverse)
  rw [hw]
  exact hp

end A069869Coverage

namespace A069869Replay
open A069869Coverage
structure R where
  w : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def ok (r : R) := Cert (digits r.w) r.lo r.hi
def z : R := ⟨0,0,0⟩
theorem zok : ok z := Cert.nil

def ext (r : R) (w v t : ℕ) : R :=
  if 0 < v ∧ 10^(Nat.digits 10 v).length = t ∧ v+t*r.w=w then ⟨w,r.lo+v,r.hi+v⟩ else z

theorem extOk (r : R) (w v t : ℕ) (h : ok r) : ok (ext r w v t) := by
  unfold ext
  split
  · rename_i he
    rcases he with ⟨hp, rfl, rfl⟩
    unfold ok digits at *
    rw [← Nat.digits_append_digits (by decide : 0<10), List.reverse_append]
    exact h.extend v hp
  · exact zok

def join (a b : R) : R :=
  if a.w=b.w ∧ a.lo%9=b.lo%9 ∧ b.lo≤a.hi+9 then ⟨a.w,a.lo,max a.hi b.hi⟩ else z

theorem joinOk (a b : R) (ha : ok a) (hb : ok b) : ok (join a b) := by
  unfold join
  split
  · rename_i h
    rcases h with ⟨he,hs,ht⟩
    unfold ok at *
    rw [←he] at hb
    exact ha.merge hb hs ht
  · exact zok

def valid (rs : List R) := ∀ r ∈ rs, ok r

theorem lookup (rs : List R) (i : ℕ) (h : valid rs) : ok (rs.getD i z) := by
  induction rs generalizing i with
  | nil => simpa using zok
  | cons r rs ih =>
    cases i with
    | zero => exact h r (by simp)
    | succ i => exact ih i (fun u hu => h u (by simp [hu]))

/-- Each natural encodes a parent distance and positive decimal suffix length. -/
def leaf (rs : List R) (w key : ℕ) : R :=
  let t := 10^(key%128)
  ext (rs.getD (key/128) z) w (w%t) t

def build (rs : List R) (w : ℕ) : List ℕ → R
  | [] => z
  | k::ks => ks.foldl (fun acc j => join acc (leaf rs w j)) (leaf rs w k)

theorem buildOk (rs : List R) (w : ℕ) (ks : List ℕ) (h : valid rs) : ok (build rs w ks) := by
  have hl (k : ℕ) : ok (leaf rs w k) := extOk _ _ _ _ (lookup rs _ h)
  cases ks with
  | nil => exact zok
  | cons k ks =>
    suffices hf : ∀ (a : R), ok a → ok (ks.foldl (fun acc j => join acc (leaf rs w j)) a) by exact hf _ (hl k)
    induction ks with
    | nil => exact fun _ h => h
    | cons j js ih => exact fun a ha => ih _ (joinOk _ _ ha (hl j))

/-- Low twelve bits give the number of final decimal digits to omit from P. -/
def op (p : ℕ) (rs : List R) (cmd : ℕ × List ℕ) : List R :=
  build rs (p / 10^cmd.1) cmd.2 :: rs

def run (p : ℕ) (cs : List (ℕ × List ℕ)) := cs.foldl (op p) [z]

theorem runOk (p : ℕ) (cs : List (ℕ × List ℕ)) : ok ((run p cs).headD z) := by
  have hf : ∀ rs : List R, valid rs → valid (cs.foldl (op p) rs) := by
    induction cs with
    | nil => exact fun _ h => h
    | cons c cs ih =>
      intro rs h
      apply ih
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact buildOk _ _ _ h
      · exact h _ hr
  have h := lookup (run p cs) 0 (hf _ (by simp [valid,zok]))
  cases he : run p cs with
  | nil => exact zok
  | cons r rs => simpa [he] using h

end A069869Replay

namespace A069869Packed
open A069869Replay
/-- Low 14 bits: ten-bit suffix offset and four-bit parent count. Each parent then takes 17 bits. -/
def keys : ℕ → ℕ → List ℕ
 | 0, _ => []
 | n+1, x => x%131072 :: keys n (x/131072)

def runBlock (p : ℕ) : ℕ → ℕ → List R → List R
 | 0, _, rs => rs
 | n+1, x, rs =>
   let count := (x/1024)%16
   let y := x/16384
   runBlock p n (y/2^(17*count)) (op p rs (x%1024,keys count y))

theorem blockSound (p n x : ℕ) (rs : List R) (h : valid rs) : valid (runBlock p n x rs) := by
  induction n generalizing x rs with
  | zero => exact h
  | succ n ih =>
    apply ih
    intro r hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact buildOk _ _ _ h
    · exact h _ hm

def execute (p : ℕ) (s : List (ℕ × ℕ)) : List R := s.foldl (fun rs a => runBlock p a.1 a.2 rs) [z]

theorem sound (p : ℕ) (cmd : List (ℕ × ℕ)) : ok ((execute p cmd).headD z) := by
  have hf : ∀ rs : List R, valid rs → valid (cmd.foldl (fun rs (a : ℕ × ℕ) => runBlock p a.1 a.2 rs) rs) := by
    induction cmd with
    | nil => exact fun _ h => h
    | cons a xs ih => exact fun rs h => ih _ (blockSound _ _ _ _ h)
  have h := lookup (execute p cmd) 0 (hf _ (by simp [valid,zok]))
  cases he : execute p cmd with
  | nil => exact zok
  | cons r rs => simpa [he] using h
end A069869Packed

namespace A069869P49563_1224
open A069869Coverage A069869Replay
private def P : ℕ := 14317667700440617531350581302516838154436869056143058217157347939503642849134755667139268882364610645889361829963704874889694576399913780485665898176061568119266338174718154130292576863261374151339613496353307678740229106363999890763151824793955976667912133532064496547887831357053085371946246666191848955661143413727161389882476654148659489484565277985137894161130725572609
private def cmds : List (ℕ × ℕ) := [(32,0x40c00024a88040c00024a90020800024a98020800024aa0020800024aa8000455600818020800026ab8020800024ac0000455900418000895a00410000495c00410000495d00008abc0002157c00022b08020800024b10000456300008ac80082000092ca0001159800022b38000856800008ad4000315ac00022b70000456f00008ae00082000092e2000115c800022b98020800024ba00004575),(32,0x20800024970000452f00c28000493000008a620185008200004d3200010a6601840000926a01030000926c00820000926e000114e0040a000124e4000229d008140308000134ec0104000124f0000229e80610000249f00610000249f8020800024a00000454100820000494200820000894300818000494500410000494600008a8e0083000092900002152402060001252c01040001253000022a68040c00024a70040c00024a780004550),(32,0x10400012434000228700a1c00024878000451001030000491100008a2402060000922602060001122800011458040a0001245c030800012460020600012464010400012468000228d80a18000248e00a18000248e8000451e01028000491f01028000492001028000492101028000492201028000492300410000492400008a4a02860000924c0001149c040a000124a000022948081400024950020800024958000452c01028000492d),(32,0x104000123ac000227600a1c00044768081400024778061000024780040c0002478802080002479000044f30183800048f40183800048f50183800048f60183800048f70183800048f80041000048f9000089f40307000091f60307000091f80082000091fa000113f8050e000123fc020600012400010400012404000228100a1c000448180c1c00024828040c00024830020800024838000450801430000490901430000490a01430000490b01430000490c),(32,0x899403880000919602860000919802050000919a01840000919c01030000919e0082000091a000011344081200012348000226980e20000246a00e20000246a80e20000246b00e20000246b80610000246c0040c000246c80208000246d000044db0184000048dc000089ba0287000091bc0287000091be0287000111c000011388060e0001238c000227200c1c000247280c1c00024730040c0002473802080002474000044e90184000048ea),(32,0x18400009152010300009154008200009156000112b00914000122b40104000122b8000225781024000245800a1800024588081400024590061000024598040c000245a00208000245a800044b60204800048b70000897004090000917204090000917401840000917601030000917800820000917a000112f80712000122fc07120001230006100001230402060001230801040001230c000226200e2400024628020c0004463000044c80204800048c9),(32,0x1030000910a00820000910c0001121c08140001222008140001222401040001222800022458102800024460081800024468061400024470041000024478020c0004448000044920205000048930081800048940041000048950000892c038a0000912e03090000913002880000913202070001113401850000913801040000913a00830000913c0002127c081400012284010400012288000225180e240002452000044a50205000088a60102800048a8),(32,0x40c00024320020800024328000446602860000486700c20000486800818000486900410000486a000088d6050c000090d8000111b40a18000121b800022378122c00024380122c00044388142c000243980004474028580004875000088ec050b000090ee050b000090f00184000090f20103000090f40082000090f6000111f00a16000121f40a16000121f8000223f8142c00024400000448102858000488201028000488300c200004884),(32,0x20800024210000444302c6000048440000888a058c0000908c00820000908e000111200b180001212400022250163000024258000444c02c60000484d00410000484e0000889e058c000090a00184000090a20103000090a40082000090a60001115009180001215409180001215809180001215c000222c01230000242c8000445a02058000485b02058000885c01c48000485e01840000885f01430000486101028000486200c200004863),(32,0x183400024110020800024118000442403068000482503068000482603068000482703068000482801430000482901028000482a00c20000482b00818000482c00410000482d0000885c060d0000905e008200009060000110c40c1a000120c80c1a000120cc000221a01630000241a8142c000241b00e20000241b80c1c000241c00a18000241c80814000241d00610000241d8040c000241e00208000241e8000443e03068000483f00008880060d02c600004c41),(32,0xb1c00012000050e00022004040a0001200c03080001201002060001201401040001201800022038183800024040041000044048020800024058000440c03470000480d0000881c060d0000901e020500009020018400009022010300009024008200009026000110500c1a00012054050c00012058040a0001205c030800012060020600012064010400012068000220d81a38000240e00814000240e80610000240f0040c000240f80208000241000004421)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,3304,91750704681979⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 3304 91750704681979 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 3304 ≤ n) (hu : n ≤ 91750704681979) (hr : n%9=1) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 49563*2^1224+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p49563_1224
end A069869P49563_1224

namespace A069869P0_2203
open A069869Coverage A069869Replay
private def P : ℕ := 1475979915214180235084898622737381736312066145333169775147771216478570297878078949377407337049389289382748507531496480477281264838760259191814463365330269540496961201113430156902396093989090226259326935025281409614983499388222831448598601834318536230923772641390209490231836446899608210795482963763094236630945410832793769905399982457186322944729636418890623372171723742105636440368218459649632948538696905872650486914434637457507280441823676813517852099348660847172579408422316678097670224011990280170474894487426924742108823536808485072502240519452587542875349976558572670229633962575212637477897785501552646522609988869914013540483809865681250419497686697771007
private def cmds : List (ℕ × ℕ) := [(32,0x810020600023a1001023430020468601820060ca8700c180004a8700c180008040601024a20050401012a28060601822a28060600812a28020234580c0c02025458040468c01818d1800811a30030400812a34040600812a34010202032a3801023470080c68f004100004a8f008100004a9000008040801027488060869200c100004a9200c100204040400014a4c020234a0060869400408d2801021a54000234a80208000254b00004697),(32,0xa08038303429cee010119dc0604010129e00c0a010129e00908010129e0030233c8161467901c200404a7900808cf4058519e80406008129e80c0a33d804080808000139ec0706010129f00002020329f00908008129f40404008129f40808028202420040527e00808cfc048419fc0102038429fc0808010129fc08083400101068000c180004a80008100c0c000202830040ad0202820080950401011a0807083418040468300c180004a83010180408a84),(32,0xe0a010129a80b0a000129a80806010103431cd6010119ac0504010129b00504010129b00c0c010129b00202336804040d0c5368040466d03430cdc0405004094dc040500c1812140102937016180608060639bc0406010229bc0004040529bc0b0a008129c4010233881a14020253901010020253902418673038280204a7300408ce6028200c081410e74038281410060605840040ace8010119d40906018129d40102070529d40f0a33b01410020253b01610020253b00604677),(32,0x484008094b801811974100e00812974060601012974030232f01c1c65e00c100404a5e014100604a5f03438cbe0001028300404e5f028301a1ca6000408cc00486004094c0058700c101a1c020406075984030400012984020233101e1c66303c38cc60486000094c6000119900d0c00812994130e33301c18000207860040a4cc0786004094ce0786014102018010293380404120c5340040466800808cd00906034280404e69038280404a69030280404a69028200808a6a),(32,0x1023248102064a014380004a4a014380008a4b018380004a4d00008c9c05070000949e0607000094a00001038380204e5104840ca40687000101c1c01049290282065400408221c000272a0241c020252a8201c080607060000a4aa0483008094ac0483008094ac0282008094ac0302008094ae0302008094ae0101195c030232c0060465803c381a18090a08870000acb0090702420221ce590483802040d0c72c81c18010252c80204110e52d01a18010252d0221c65b02c280204a5b014100204a5c),(32,0x1c280204a3a010180204111271d80a10010251d80408121251e0060c0e10010238f0020231f02020020251f006081110010138f8121031f80808020251f8040463f04440c80008119000d0e008103840040524004c481014a41040400208a4100410c820686004094860707004094860585008094880606024281c1c000292200404645020200404a4503848c8c05870040948c028302c4148c0081191c03040081291c090e01812920010204882920020232481020649),(32,0x2c2862c04848c58008218b018143170282407080989028282a240002d170020462f014180204a2f050400204a3000c100204a3000c100204a3100408c62008118c81512008128c81410010128cc1210010128cc1412010228cc0604010128d00404010128d0020231a80604635004082424a35050480404a3603c400404a36034400404a3605048c6e07880040946e06880040946e0808004082624e3802c380204a38020280204a39024300204a39018200204a3a),(32,0x60502c24020270f804041a145100040462000808c400d0a008094420b09008094420a09008094420102188803043110222001040c0a388819143120241c02025120282002025120100c020251281e18020251280404625014100404a26030280404a2604c480404a2600808c4e0484008082a28e2702c280404a2705450c500303004094500404044480204e2801010282806060a8a48a402023148040462a010102224a2a044480204a2a05050080ca2b044480404a2b),(32,0x5058c200182004094200a0b1844010230882a2c612048580814131600014848060a0002284c05060c0a03c382e280002b0a82c24020250b0201c020250b0362861704c400404a17034300404a1706c50c300b09004094300505004094300706004094320404004094320605004094340303004094340504004094360202004094360403008094380101068500004151290e00404171250e80a08020250e83428020250e8382802020b893878020230f0040461e014100404a1f068500404a1f),(32,0x2a2c00045008322c000208080040a4060d8b00409408070700409408010118140c0c000106458040520502c280604a0606c580204a0603c380404a060302812101a1670380e101a160505381c0c0c0b0a00009c0e0c8b00409410020200409412058400809412010105c594140282008094140403008094140a8b03429416010105459416028200809416038300c094180a8b01010282ce0c00808c180b0b18340304098b28340f14048504450020520d05458c1c00811838151630782428020250780404610),(32,0x282801024f800c0803024f8802041718000137c40c0c018127c81618068727c802022f902c305f30202804089f30485804089f300808bea0283054613ea098b004093ea0a0d17d81014008127d80102090c27dc0808008127dc1118030304861bf00303008093f0090c17e40102080c27e40304008127e41218018327e801022fd026305fb0385802089fb05060bfa0183000093fa010200008222c01028ff0020413164ff8222c01024ff83030600048580004a00),(32,0x6868303001026ef802045e00182002049e006468bc20203004093c20c0d178802042f10181402024f2032345e405c680204161801014790090801012794191a01012794151801012794060601812798191a0081279814180101279815180102279c02042f380e1002044f38101403024f48283001024f48080802024f482a3012164f50081001024f5002045ea0081828309eb0506000049eb00410bd80c8c024293dc0a8b000093dc008105c580004def0605802049f0),(32,0x8083e349d20141004049d20201804049d30786804049d300808ba60282008093a8010117501b1a0101275002022ea8383404044ea8080801020c0c0080a3aa0e8e175802020c0c01011bac0282008093ac0181175c191a0383275c02022eb804045d8064680e109d804c600204141801014760191a080906869bb20385008093b20486008093b20204064693b40204064693b40305004113b40d0d17700406010227701d1a2ef0303001024ef002045de00c1002049df),(32,0xc0c02024e1804045c307870b880182004093880c8d004093880081078701818dc50646802049c507c70b8c01021718111001012720211c028208871b900f0d00809390070700809392010117241d1a010127240b0c01812728221c0d0c04449b9401011728231c2e580e1401024e5838340e100f0d0040a396028400409398008117300306008227341e1a0082273401022e78181401024e78443801024e80141002024e8044385d10101002049d101c1802049d1),(32,0x18300009364010200008323801028d9802041a1c4da0343801024da03e3c1a1c4da8080c1a1c008136d40304008126d8090a008126d801022db80e1001024db83a3801024dc00a0c01024dc002045b900c1002049b906c7002049ba00408363802026dd01c2002024dd8363810120c0d00c12376050706c700204dbb02c383a389bc03c4002049bc00408b7a06870040937a0c0c048503c38dbe02c3000049be0282800049bf0242002049c000408b820383004093820f0e008093840282008093840f8e06c681214dc3),(32,0x6c7004049a207c80b460e8f004083638da30181802049a307078b4802020040934803830040934a010106c780204da50141004049a600c08b4c0d0f0040934c0101169c02022d382c3802024d38384002024d40303c0e120c8f0080a3500a8e008093500d9016a4181e010126a40508010126a402022d502e3c5aa0081802049aa05c78b56000216ac161c000126b4090e000126b8080c008126bc01022d800c1401024d80363c5b10102000049b1),(32,0x9c784a3899700808b2e0b090080932e018116602a200e0b0ac81b30098800809330010116642b202cc8201c261e010136642c202cd01c1801024cd01410271e010136680c0a0101266c08060101266c110e0101266c0908010126700504010126700e0c0101267006060101267402022ce8161402024ce8060859e08878020899e02020040899e00c08b40108f0040934002820080934001011684201e0101268402022d08403c15104d1004045a2),(32,0x9080221c988024180404988078780404988060600404989018100604989018183a3c0706111046241516010108c81b140282008093140101162812140e0e08c81b160101162c1e1e0101262c22200b8c08c81b181190008113180f0f0081131813901638050401012638201e0101263805060101263c02022c78443c02024c78040859008480202423206c800e1801044c804e4059201420020899200408b280182004093281510165401022ca8020459609c780404996),(32,0x14142c204be00e1001024be0382c01024be00a0c02024be8342802024be80a0c02044bf0040857e05c48040897e00808b001690008093000a0700809300148f008093020403008093020886008093020886008093040282008093040705008093040705008093060101160c0b080101260c0b0801012610252001012610080601012610080601012614211e010126140504010126140504010126181310100f01c19b0c0101088800204d8600808b0e06040080930e1110008083c3cd87),(32,0x1e2001024b600c1002024b601a1c02044b6842441516119135b40306008225b40a0a008125bc01022b78101001024b80404001024b800c0c01024b88020457101010040497208c8004049720a088080897300408ae60202004092e61411008092e8010115d002022ba8504457508c8002049750a488aec1210000092ec1290008092ee159115e02b222bc000042520018209c8004055780a480af2008115e4221e008125e42720010225e80b0e000209c80040917a),(32,0x686004092bc0384004092bc0585008112be0283008112be151215840806010125840202129100009ac20282008092c40282008092c41211008092c40101158c02022b18484402021090030322c6131115902220010125900608010108c8800042020ab20383803044b28121003044b28060c23220002359403022b38303025224b380a0802024b384c4456808080040496800808ad00b0b008092d21191020204844d6908080020496904c50020496a08080020496a04448020496b08088020496b),(32,0x4045510b090aa4161215482822010125482d242a9804045530a08804049530706804089540a488aa8008215501916010125582722010125582e242ab82c2801024ab802045570504802049580a08802049580484004049590584804049590b490ab40787004092b4098800808524401028ad01a1802024ad80a0802024ad8201c02024ad8141402024ae0040455c03430040495c01c20040495d09880040495d02828040495d01018504895e),(32,0x141800042f246a30080830244a382e2001024a38342801024a382a1c02024a40302402024a40604802024a48241802024a482a2002024a48100c31244a501e1402024a50241c02024a503e3002024a58181003024a581e1801021792352c1c16161102019a980685008086048d4c02018040494c0c090a9a05040080929a02820080929a1813153807060101253802022a70040454f01010040494f0ac90040494f0a0880604950004085848040415120585056499500141004049500b0900604951090805848951),(32,0x1010020493b01010040493c008086848000269e0060453d00408704c93d0bc88040493d0e498a7c19110040927c1610008085e44010289f00a08020249f84834020249f8523c0202179134fc02022a003c2c03024a004c383424008135003322010125040604010125041a140101250432220101250803022a102e2434240081350824180101250c271c0101250c2c2001010bc89a86108b00809288120d00809288148f0c0900404d4407850040494508460040494502020040494506c480604946078580604946),(32,0x808a5804040080925a159302428544cd2d09c90020492d01418020492e00408a5c01820040925e14120040925e008114c02924008124c02f260d8d0b899a62010114c43026020224c8010229905448010249905e4c0e10171301422266028400409266189314d00306008124d0312629a802085350d498a6e18920080926e1b1314e00d0c008124e0010229c01614010249c86448010249c81210020249d06248020249d0704c53b01818020493b),(32,0x1c202c2648f85048010248f82024010248f81218010249001c20010249000e1401024908181c2b2600813484050800812488080a0081248803060081248c06080081248c01042920080c010449205448110c16933498020229304e440202493804045270ac9804049270908004049280b098040492803828040492808478040492900808a520584008092520f0e00c09254159301011254040300809254018114ac1a1a159305850544d12b01410040492b00c08a58159302828524cd2c),(32,0x26260101243c121213932440050600812440030400812440030400812444010228880204262848904c50010248904e5005081414344c090a0081244c292828a00e10000248a00c0c000248a80a08020248b05c5051701010020491700808524c010268b8040451801010040491809c9804049180b8a0544c91900408a32008114642a26018124682826131200409a3416940a89923603040a8980204d1b05c68020491b04858020491c05460020491c04050020891d04c58040891d),(32,0x808a0402030080920404050b0a12061614004112060082140c0d0c00810b8a1a0a17940040920a05850040920c17140040920c04840080920e0101141c3128060524200606008124202b260081242004041814242418140b090a490020510900808a14110f008092140a88008092161694008085c50d0b07c70040490b04838060490c0b4a0262090c07068040490c0b4a0a1a07060080921a0c8c00008504c02028868302c02024870161402024870040450e05450040490f02020040490f),(32,0x5250020247981210020247a058544f40a0a002048f40181804048f50a4a004048f50b4a89ec0182004091ec018209ca00204cf6004089ee1394008091ee1695024305c54cf80a0a012182a2867c01620000247c0141c020247c860544fa0142058508fa01c3000048fa0182802048fb0c4a89f80204008111f8199513f8302827f00208000247f00004302805040b49804054ff0c4a004049000201804049000b098040490003838040490101410040490101c20040490102c305a50902),(32,0x404008123902f2a00812394020227281210020247300a0c020247305450020247300c0c0204473804084e70a4a004088e700c08524c8e90b0a82c2c8e90282804048e900c089d4151513a80708010123a80304275852541e1e151533ac0406010223ac2e2a058623b42b2a008123b40102276806080102477052500102477002044ef0a4a002048ef0b0a89e00283004091e001820b0a91e20182000091e2010113c8030227985a544f3),(32,0x1e1600812360010226c03828020246c85c50020246c86a584da0644802048da0b09850442b2601010c4a802058da05c4004048db04c3804048db0a09004048db0503806048dc0403006048dc094885e54000266e05a50020246e82018020246e81814020246e804044de0342804048de0242004048de0aca004048df0282004048df0181804048df0282804048e001c1804048e000c1058548e001c2002048e10101004048e10141804048e20a4a01a1c2d2a671002044e20081058548e30b4a800048e3),(32,0x3c3c05041a1633240f0e010123242e2a01012324322c04040d0b19940606008091940888008091940c0d0c8b119604850080919607070080919619961330060818160142062590cc02c3002088cc0ccb099c04840040919c1996133c07060101233c342c268064580202468008082f2a000133402b24010123440f1219962344010226885044010246905e54010246904c4001024698121801024698483c010446a00e14010446a04434010246b00a0c2e2846b04030010246b86c584d8),(32,0x2020020245d85850030245d864582d2a18160040a17606870080917808090c8b02428312c85e0504c010245e01418010245e84c48010245e81014010245f04844010245f00c10010245f844402f2a010132fc0406010123002f2c02840b8b198001830040918000821304010426086258110e1816330c2e2a0081230c322c26205c54010246205c540202462804044c50ccb02218322c66303028020246305e54020246304844020246382a24020246385e540202463842400202464024200202464004044c8),(32,0x10225585c58010245585e5c4ac00c2000048ac0081800088ad0040895e1a9712c02f2c00810c4b004050b00d8b89620989004106258cb100410625802046588221c040245986858020245983e34342c000132cc120e018122d0120e018122d00c0c1a160a49996805850080916a07060080916a07060080916a04040081116c05850081116c05850081116c028200809170040300809170040300809170010112e40504010122e40504010122e4342c010122e8020225d004044ba),(32,0x10100404897054700404897088b893000811260121a00812260212e01012264101801012264040401012268202e0e96084b8162909a03458020489a00408936058a004091360f9706ca8405cc9c02448000489c02040000489d01c38000489e018304058000264f848580002450000044a1094b004088a200c08948090d0b0b9148141600809148169712942a2e00822294282c008222942e2e0081229c2a2c0081229c2e2e254054580104454006080102455002044aa),(32,0x3c38040488a0c4b8040488b04c48040488b03030040488b02828040488c04040040488c02428040488c01c20040488d0343804042d2e0f0d42340608010122340406169722380a0c00820a4b191c01830041111c0404018185a5cc90004089201617004091221617004091220282004091240907008091240181124c01021517224c0f0c0101224c2a2e24a04c58020244a01814020244a0546049501c180204895024204e5c020264a80a08020244b00e0c020244b04a5c020244b00404497),(32,0x686047b01420020487b0d4c08f80183004110f81c9811f8010223f0746047f0c4b06a5c000263f86c5c0204440004044820f8c090405850e4b80404c820f8c09060484008091060182008091061e98121006060181221000021b16004099081d170081110a0e0c0081110a0102121405040101221c19140181221c372e0081221c020224403830020244402a24020244406a5c02024448322c02024448242002024448040448a05850040488a),(32,0x17180acb80404c6c0acb8040486c008088da1818008090da010111b4292c010121b81d20010121b82c2e010121b8191a018121bc1a1e00810acc01a182c30a378040446f0607004048700546004048700a4b804048700546804048710485858600e12159841c4282e008121c41218008121c801022390202c01024398545c010243981c28020243a00c10020243a0626047502c485e600102171841d40306008121d43130070c21d80104000121d8000223b86060010443c0666047a01c28020487a),(32,0x1c1804048600ecb8040486102c280404861010100404861070500404862020207260862004088c40c89004090c61b98004090c60b88004090c803830dcc10c80a87004090ca0282008090ca0986008090cc1b18008090cc01011198100a0101219c09060101219c312e0101219c0d08018121a00604018121a00a0819180c0b98d00483008090d20483008090d2010111a40604018121a80604018121a82f30000121a80202235804042c2e4358040446b0c4c0040486c),(32,0x60801024298302c010242980204454058500204854108c88aa0a09008087c60010282a8866445605448040485604440040485610cc88ae0908004090ae0707004090ae0807004090b00606004090b00706004090b20505004090b20605008110b40404100c00008c5a10cc0040485c02418040485c01410040485c02418040485d01810040485d008088ba0302008090bc01811178403000812178030222f81610030242f87c60000242f804044600f4c00404860),(32,0xe8c80404846020180404846050480404846034280404847014100404847044400404847028200404848008088900707008090900383008090921c990080909205860080909202020080909404050e4c81818c4a02028020484a00408746484b01820020484b0e4c8181884c01018000484c00c107060010262687a6444e0080889c1f19113c3a3022787060020242787c6445002c3002048500e4c00204850024287a648510e0c00204851028287e648520ecc00204852),(32,0x1d18008090700283008090700b8b0e8c82024c3803838020483900810746483903030040483a0b498786483b0e0c0020483b02428020483b0ecc8020483c01c20020483c0d8b87864040661e80a0c020441e84c3c3f3241f81610020241f8040443f0a0807c648400201804048400e8c0040484005840040484101410040484108470040484104c380404842008088840f0d008090840806008090861c99014187064c4306c60020484303428020484406458020484402c20040484505c500404845),(32,0x726401024150040442a00808856010110ac3832010120ac3832060720b03b34008120b02526008120b03c3421683838010241687a6842e06868726401026170020442f0040885e1f9a10c03b32008120c03f3421881a183c32010230c440342198161001024198242001024198120c020241a0201c020241a08068435018100604835034307664000261a8040443602c2804048360080876648360e4c004048370202004048370ecc80404837),(32,0x282008090340689008090341b1a106c020220d81420020240d86c6841c0d0d06064010460e00e1c010440e0060c383410900dcd203c02850000903c02040dcc80004c1f0605802048200ecd002088210585004088210a09004048230f0d0040482304c40040482309488040482401c200404824040380404824088807468825010180204825034300204825008106c6482602c2804088260302004048280e4c80404828020180404828024187c688290e4c8040482901410040482901810060482a),(32,0xf12004090100507004090100e11004090120406004090120d10004090140305004090140c0f0040901602040b8d10160b0e000090180a8d0000901a0a0c0000901c098b0c8d00204c0f0b0c8020480f0101002048100b4c8040481000808822199a00c185c64c110040882218990081102415980ccd00408c120d8d082800811050060a00812050333201012054040818990000982a06060c8c902c0001105833320001205c343200812060353419180d8d00e0d0190405004048190d8d0040481a),(10,0x5268000240005468010613990001a0021316004090080b0d0040900812150040900a0a0c0040900a11140040900c090b0b4d00204c06080980204807030400204807)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,6157,123053562147266982560003365⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 6157 123053562147266982560003365 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 6157 ≤ n) (hu : n ≤ 123053562147266982560003365) (hr : n%9=1) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 2^2203-1 := by decide
  rw [he]
  exact A069869EndpointPrime.m2203
end A069869P0_2203

namespace A069869P301_184
open A069869Coverage A069869Replay
private def P : ℕ := 7380498524810120741853799282755889028307847612436228079617
private def cmds : List (ℕ × ℕ) := [(32,0x101004040706008140940504010120980302213002040506413004044270101884e01020040904e018410a000022140020c00024148020c00044150020c00024160000842d00810000482f00c1002040204000140c00504008120c40304008120c4020221900a0800024190040443300808866010110cc020221a0080843400408868008110d4010221a802084360041086c010210e0000221c00004439),(32,0x10242008080a08008150640b0820d0100c030240d00204080840d01c1441b02420040481b02420040481b034288380404010100204c1c0040883801011074090800012074030220f012100102050401010000541e00c0883e0504107c06060101207c0404010120800a0821000a0c0102410002040b0841080c0c010203830080a0420403010110440303004090440081108804040101208c08060101208c0302212002040b084120100c02024120100c020241281210425),(32,0x4088120182004090140505004090140081102c010220581614010240601614010206050080a01802020242101a06050040901a03030040901a04840302901c04840080901c0606103c08080081203c010220780404410020280404810030308220284004090220081104401022090101401024090060c010440980208413028280c10020260a80c10020240a81414416028280204816018200204816024280208817018200208817034280808819),(15,0x184000090000103000090020082020300004c020283006080b0c0081400c0c0c0284201000022020141402044028161800044028161402020786301c0b0a0101201c020220401414020240401a18020240401e18409014180204809)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,587,805592⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 587 805592 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 587 ≤ n) (hu : n ≤ 805592) (hr : n%9=2) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 301*2^184+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p301_184
end A069869P301_184

namespace A069869P54017_2007
open A069869Coverage A069869Replay
private def P : ℕ := 793837769812856404934207373158590050955949252015680622645770594753502926612885340718018246046191605531964104600373577940906150718834427645921722036045492545475607631828778678886042340256061760488956972700449195069999170879972730912683804645840367493433136025482529061947233543348090166447743357795605946937365500410446527372431837776751243996115429609244630200287787751358375336099712922436744756128402630253815594024699818941774260626604645043161405980742539430306894995788308904261031698826620253976153265209440784407141736498690363044916233785858302433804992122781958079737763077109231608205378191334834177
private def cmds : List (ℕ × ℕ) := [(32,0x14081208a5801408cb00683008081c0ce58024100804a5802c10cb207831964040232c8080465901008cb2050219680402068329680d06010102819cb402011968070401012968030232d8060465b02010cb60181014114b6050319700a0632e00c0865c00c080c08000272e0080465d01810cba01811974030400012974040432f0020465e00408cbc0102197c000232f80004660),(32,0x202050205819ca60803010094a60482010081c0ce5306018ca8070200c094a8020119501706030129500d04020101c100c0525402808caa080201c094aa0b831954100404012954080232a812040d040201395400020a0301c0814080102b2a82e0c65602008cac04011958080232b0321065601c08cac070300808240ce5602c100c04a5602c100c04a5604818cae0903195c050232b80a04657024100404a5702c1808040f0672b81208040252b81608658),(32,0x181064a018180608a4a03828c94010219280708010202421c94010119300a0602012930070605040201804040f0800816930130a3268040464d0201804040a067268160c020252681e1064e004081610020272700a0802025270241064f03c200a04a4f00808120c050272780c08650044200808a5002418ca008041940100832800e0c0304050300810100c0404d280080465207420ca40201038194a4090319480502030200c0812080402b2901408060252983a100b040301394c1e080a8306c201e0d253),(32,0x18100604160a0081490811080683290c13080181044201209243058280804a4300808201004027218080464303c180c04a44044202814a44008082a14a4405428c88078400c094880b85191407040181291408040181291403023228060464600c08c8c020119181108020129180e060201291c110a3238060464704028c8e02020080948e048201009490088501c100204e48004081810040272400a04649034200604a4901008c920785192409080201018180605249),(32,0x3020100946e0c060080946e090500c0946e0a8518e00e08040303021c70008118e00304008128e0150c31c802041008010138e40d06010128e8110a018128e80302088501009c74050201409476028118ec0904028128ec0c08028128ec0c08028128ec0d0c31e0080463c03030c78018118f0030231e00c0c030251e01a18030451e80e1463d014280408a3d00810c7a090618fc0408068500419c7e0304008180e10010691f80804642028100a04a42),(32,0x58300404a2d034200804a2d024180808a2e01010c5c020218b8140e3170100c030451700804630054300804a3004c300804a3001008c60028118c40e0a018128c40f0a020128c40402318824180e0a020138c4040231902c1c63201008c64058500809464028300c094640a07014182a1ce33020202018020471981a14100c5198020863301c100404a3503c28100c030271a83c1c63601008c6c0584060300404e36010102014030271b03218637),(32,0x3a1404025140080462802c100a04a28060200a04a29080280a04a29060200a04a2908c38c52028118a405023148240c05025150341005025150240c050251500a0462a08438c540d0602c10321805029150180805025158280c05025158180805025158421c180c51580c0462b0603006041a0c0201054280c05a2b01808c58070201809458030118b0190c030128b01a0c030128b01d0e0c0628b0130a028128b01d1031680e0462d058300604a2d058300804a2d),(32,0xd06014094420d0600408401c050291080a04622070300a04a22090400c04a220a040c440683014094440c8600808381c05029110341805025118441c05025118361805025118502062301c100a04a2300c08401ca23068300804a2406c300a04a2407c382a14220e7120441c06060d06389001020b860201836180402b1200c0862509838c4a03021894060431283818060451285a1c6270ac380e04a27084301008a27084300604a27084300604a27098381e0c250e71381e0c030251380804628),(32,0x5620030250d84a1c060250d8200c080250e04018080250e04018050250e0582061c02818481ca1c078300a04a1c01808c38038218741a0a03822874070430e852201e0c048338741e0c03022874281000822874220e028228740d040301287c2c1030f8240c060250f84a2004021208387c1d0a0281287c0b040281287c060231000c046200a440c4005820140944002811880050231003a18050251085020060214883884291031080a04621),(32,0x2e0c050250b80a046170e048c2e0201185c1c080301285c260c01810bc400805217044100e04a180e448c3019081860190803012860060230c02a0c060250c0300c0e0450c84a18070250c812046190b0401c08260e70c8240c020218080180a4321708010084e1c070290c81c08270e008138640f0415072868120404012868220c180828680502140728681606038128682e1030d00c0461a01808c340481186c301030d8120461b094380e04a1b038105220a1b),(32,0x482848200d0811880080ac1e088400c11420178918402710010228403612018128480d0403012848060230900c04612064200c04a13074280c04a130f448c260281184c06023098581c06025098521c30100301064286421613048180c04a14058200c04a140f448c280a84014094281a08060286620e1401008c2811060100942805820100942a07830100942a07830d84142a17070100942a0e850100942a030118580a04020128580a0402812858220a028128581808110603418521c0f06160708c300a06216),(32,0x3e28605028200804a0506048281c19127028060460500c10c0c050400c1140c028304c400608e06060482820030470303c28608018100604a08018100604a08054400604a0806848c1201011824020230481614020250483424030250503824010250501010020250500c0c171050583c2404061009050403a2560b014180404a0b00810c180907088494180102070400608e0c088400804a0e0944804042a1270704620030210883838160c018128381d0e0303283c03023078562460f),(32,0xc06030227fc2912010227fc2712028227fc05042ff81c0807025008642c6010b850c0202811804050230084420050250081a08050250101c08060250100c046020a8500604a02098480a04a02070380a04a0201c08c06070201c094060381180c20100181280c0d041089280c160c0281088480e05203044200e04a04078400e04a0409c58c0803011810211430202014050250200a04604024100a04a04024180a04a05040280a04a05),(32,0x88201c093f4118701c093f4040117e8220e030127e80702188a27e8371400810b849bf41709018093f41889024093f6048117ec1b0c170909840401d1fb06c305e24271010070d452bf61d8b008093f61b0a00c093f61709014093f60602014093f8028117f00b04028127f01b0c028127f03414028127f02d1202810bc480c051fc01808bfa1a8b17f405022fe82a1405024fe80c082b124fe856242810160937f40604160900c09bfa198b17f82e142ff01e1002024ff04e2004024ff05e285ff),(32,0x402010093e00d08048385028df10c058be21009010083824df10a05004041e126f8806045f102420060c9f20383044249f20a450060c1f126f9052282312018337c805022fa8160c05024fa86a281f0c1b0a37d40a06020127d40d06028227d80d06028227d838160f0627d805042fb00a085f605c180e049f801c08bf0038117e03414038127e0341406820dc51bf01789018093f0218b17e41706028127e40f04030127e42810020127e42810028127e436142fc80c045f9),(32,0x8085a2c9eb03c1806049eb0a45010082814018147ac2c14020127b033182f60160803024f60301003024f6006045ec034100c049ed01c08bda0a0301c093da160b010093da0702018093dc0a03018093dc0702018093dc030117b81306030127b82514030127b80c04030127b807022f781a0807024f780e045ef0bc58bde0602018093de080301c093de0281094513de1009060413e0188b17c005020e0927c01e12018127c005020f0904031be0130a00c083424df0),(32,0x160b04c205a2cde30bc58bc60e08014113c6170b008113c60804010113c60383010113c602810cc593ca1b8b1794160c1a8b27940b041b0b2794020211890140858280602af28542407024f306e2c5e60bc504c241f106f306c2c5e601408bcc1209014093cc03010b8504c2405028f30181006044f381e1407044f38622c26120b87379c33162f384c242d144f3808085e70a85008089e701410bd2048300c113d20383010113d21609010113d2020217a405022f58642c5eb),(32,0x1008bb803020b0506c2c29148ee0140803024ee81a0c03024ee85a2804024ee8602804024ee80c045de024106a2c04026ef0662c05024ef012082b120081377822100201277829100201277c0b040281277c34182ef8180c05024ef83a1c05024ef8481c06024f00502404024f000a045e00b85810082d16098547800604150b01009bc00b86010093c011880c0593c20e86014093c2168b01c10582cde101008bc20905010093c2178b1788221202812788170a030127882b1602010a85804051e2034200a049e2),(32,0x39182ea8642c02024ea808042f164ea808045d50442008049d601408bac058300c093ac1b8c0c0593ac140a00c093ac060300c093ae038200c093ae1c8c175c2b1401810c85804051d702010662c9d800c08bb0018117602010018127601b0c0181276437182ec8622803024ec8381c03024ec82e1403024ed074305da01408bb40c06004085c2c0302188b0080b3b40984010093b60b05010093b6198b02010622cddb02c1808049db0cc5804049db0381806049dc0442006049dc),(32,0x150a0744139a0f08064385e30dcd0c06012149cd0c060b9a140b0081139a04030100939e198c020186a30dcf07c3806049cf0301808089d00dc60ba0018217401b0c170b01411ba01e8c174807022e90723004024e906c3002024e902c1005024e901e0c31160301374807022e983c1805024e9874305d30e06058281b0c6e98200c05024e9812082f164e985e2c04024e98301405024ea074305d4010086e309d4028100a049d40c0580a049d4030100c049d5048200c049d5),(32,0x210e02820bc6008051c6044180a049c701808b8e05020100938e0a040140938e188c0140938e0d850b8584220dc802c100a049c801408b901c8d17200e06048209c58361c32180a8567202816020127200a040281272405022e4872345c90241008049c90c460301c3018020147240a040201272804022e5070345ca01008562c0c066e50643004024e500a045cb0e068b960281172c32182e58582c04024e580c045cc0dc68b980281173031182e6008045cc),(32,0xe880140937c0684014086e34dbe0c8600a049be038200a049bf0e868b7e158b0100937e0b870140937e038300c086634dbf0bc60562c04026df8100c04044e0072345c000c10562c20126e00221803044e005e302b160182370003022e106e345c20342004049c209c480404311601814708381a2e18140c02024e1848200202190c370c02022e180e0803024e20421c0302188c37102c16190c00c09b88078300c0938a01810d86938a0e8600c0938a128800c0938a05820100938c1c8d0100938c0c85010085c30dc6),(32,0x1e0c1b0c01409b70218e16e411061b8c26e4180a020126e4190a020126e4391a05020e86802051b900c08b7203810f0693740984108713740a040ec693741a0c01809374190b01809376060201809376210e16ec05022dd876345bb0e46808049bb01008b761b0c01409378028116f03b1a2de008045bc0cc6008049bc01c08b7a128901c0937a1d8d09c5137a188c0180937a198c0180937a210e16f806022df076345be0d060321c9be),(32,0x702808049b301808b66250d00c093661d8b0140936604021006004043e188d982e1005024da00a045b40582082309b412070b681a8a0100936808830100936a08830180936a218d0100936a218d0140936a18090140936a06020180936c238e16d805022db0140805024db0803405024db0542005024db0160805024db80a045b710068b6e020116dc05022db8481c05024db80a045b80e4600a049b8108700a049b80f4680a049b80e4680a049b8),(32,0x1e10028226a806022d60160804024d608c385ac0e06008049ac0f06808049ac0603008049ac01808b5a240e16b40302218e26b43f1a020126b4130a020126b40906028126b83a18060426b8471c2d7006045ae0382006049ae0281806089af00c10b5e1c0c108680608daf0281808083918018246bc06022d88a2385b1114680a049b108c3804043e18028146c40502240d26c44118028126c8200c220c0bc49b64280e16c804022d9008045b21206808049b2),(32,0x140804024d200c04331a4d2006043c1c06020ec7234801810d4680a04da401408b4a028116943d1c2d286e345a50cc680a049a50c4680c049a50c4604c249a60b8600e089a60d0680a089a60d868b4c08040141134c1c8e0141134c028216980c04030126a0411c2d40623003024d40140804024d4008045a80cc6808049a80cc600a049a901408b5202810d8693521d8e020187e38da902418703404026d48160c04044d500c08371a4d5082385aa0fc7004089aa),(32,0x14080402180c36700b041f0e00009b3808030140933a0281167427120281267405021c0d267420100281267405021a0d26740a0402812678411e2cf0422005024cf0703805024cf0341c05024cf06e3809061c0e0040a33c0201167c3b1c188d267c1b0e0181267c140c0181267c140c0181267c3c1c2d002e1803024d00201403024d00201403024d0078385a104c2808089a103020100c341a010246840c08018226840f060201268c0b040201268c0e061d8e0b85874391a30201008049a30281008049a4),(32,0x1e8f1650381a01012650361a01810d06804051940fc78b2a0183165427120283265403061b8e00819b2a0582014093301f0d01409330230e014093301d8d0140872343418210e5660210c028126601c0a0281266405022cc8823406024cc80c045990f868060499906c280a04999058200c0499a11c78b340b0401809334030116683f1c01812668150802812668471e2cd81e0c451e4cd8622c0302200e080423360783010093361c8d00809336078300c09336168a014087034d9c0ec680c0499c),(32,0x803010093161a0f024106a3cd8b02410060498b01408b181c0f16300b040201263005022c60301c07024c685e38291a118c3634371e2c680c0458d0d0782e20321e6c68603805024c68643858e0f880b1c08060dc7931c1a8f0101131c188f0081131c170e00c1131c1c8e16403d1e01012640060401012640351c010126403e1e2c8806045910c46806049910141006049920f878b241e0f028313241c0e004093240081164c351a01010d8680205193),(32,0xf878b081c0e02010743804028c2008045840b4480a0498501408b0a0d860180930a1d8f0100930a1b8e0140930a0d860382130c13880141130c198d0703930c1d0f0bc60723cd8605028060898603c20060898602810060498808430060498804018080498802c10080498801808b120e8501809312030116240b041a8f00809b12030116240c0403812628100602812628371e2c502c1005024c50683c0c06198f362804022c50583804024c50140804024c58080458b),(32,0x259015f40a06020225f4431e020225f4371a180c0d468080917d02c100a0497f10c70983c97f01408afe078300c088638451e8bf8602c04024bf8180805024c000a0458002c100a0498010c700a049800ac500a04980030100c0498101808b021e8d1208130202810fc682210d81100780a04981094480a049810b0480a0498201408b0423101608411e020126080804020126081f100201260826100201260c43202c18060458300c08b060d070f8780604d83084380a04984),(32,0x7c300e04977050180e0497707c300e04411c6bb81004578034100c0497812c80af01288018092f00a04018092f00b85018092f00602018092f00b85018087e38d7801808af2249015e41e0e028125e40d06028125e41008028125e405022bc8201005024bc8944057a060307c3c97a01c10060449226bd0140c0302211035e8371c018125e80a06018125e80302269125ec0604241025ec391c010125ec0604010125ec4f222be00a0457c00c087a3800026be00a0857d),(32,0x602018092e2250f018092e2238e10468963cd7215480ae42910040189e40d720d8500804972108700a0497201408ae40281128780404d7202c100a049730c4485a2057226b981a0806024b980c044a1e4b989e400302281035cc491e028125cc05022ba0562006024ba0923c5020030135d006022ba084383b1a240f024188c3d574124780a0497414480aea220e014112ea120701c112ea138801c112ea220e01c112ea238f08c38843803048ba81204577054180e04977128780a0497711c700e04977070280e04977),(32,0x164800c0496b17088ad62c1015ac59222a9025ac03022b58060456b00c08ad60a8500c092d8278f00c092d8278f00c092d8299005028a44003028b60221004024b689e3c04024b683e1853200a05154822da018115b404042b70180c04044b70943805044b709c3c07044b70be44570160800c0497001c08ae02a10014092e0220c018092e00682018092e00983018092e0030115c007022b880e0457115480963c9710f4580c0497101808963c971),(32,0xac3c06024b300e04566154780e04966098300e0496601c08ace0381159c14060381259c0d040381259c07022b38ae4007024b38180857204b383c1406024b38ae4006024b40b44013064b40180805024b400a0456816080100896809040923c04026b402e1005024b401e0806024b480c04569144780c0496901808ad2280f04418b240d69044180c0496902008ad4040115a85f220b8625a80b04038125a859200b0611c70b04116a028100c0496a028100c0496a),(32,0x2c10034212c00503014092c02a9001c18ae4003028b00180c04044b080a085611748806089610a4389c3c04046b08080856101c08ac63511158c63202b18a23807024b18b43c07022f90358c1e080381259007022b20561807024b20d244564078200c0496401808ac8160701c092c8028115078bc4014062e9055901606030125945f2003012594230a03012594170603012594561e03012594561e038115079aca120615c780e04d6503c100e0496603c100e04966070200e04966040101004966),(32,0x80892440504241145580d0a018125580b080201255c4e222ab8201803024ab8121003024ab89e440d0a4ac00c0c03044ac018140104279135600506239000811ab00503140812b40101156852200181256803022ad8b64455b15480040495b13478100c55200101456c5c222ae01a10501e0d0835700e08018125700704018125745c222ae8040455d02818040495d00c08abc2a9000c092bc038200c092bc2c1101c112be2e91157c0e080181257c03022af80a04560),(32,0x2c18080494d01008a9a020115343d242a707a4854e01810060437226a70644003024a706c4403024a707c4854f008086e4408061c11453c0d080101253c02022a78644002024a80140c02024a80583c02021a9135400402178f2544070402012544291c0201254438222a9006045520dc88aa401011548241a0101254843241d11254c33200101254c21181d11018186e440002aa98040434204aa062403f22010135500604018125544322008111489aaa1b90008092aa0a87010089644d56),(32,0x4045440080874441d121d9100c0aa880201151441242a28784403024a280e0803024a28422403024a30824854600808a8c01810ec880404d460744008089470e88808089470342808089470d080764404046a382a1404044a48301805044a4876440b084a48100c04044a48080854904018080494b10890a960904100912960181152c352000810ec88060514b02c10080494c048200c0494c0dc800c0494c02c10764494c0f088a9a030115343f242a68744454d),(32,0xa040cc7127a06030140927a2312004089048d3d01008a7a1c8f0140927c241214f83c20231224f80604020124f84022020124f8472429f86638040249f81208040249f80204432449f81e10030249f88e485400b868060443246a00080454002c1808049400502808049410a860080494110c90a82219204029282030200809282078400809284128b00c09284018115080c060181250c03022a18422841244a18784403024a18100803024a208a4c544),(32,0x180a028224d8050429b06424060249c01c08060249c03a14060249c00c04538048180c04938128880c04938114800e049390ac400e0493901c08a720b0401c09272251214e40b04030124e4060229c8a44c53a05420904893a08c380a0493a12090a7407030100927402010fc89274209101009274279314ec1d0c018124ec0904018124ec4624018124ec3e22018124ec190a020124f0050229e08e480b06249200c08904953c02410080493c10c880a0493d),(32,0x7c34060249800c04530034100e049310d4500e04931140800e0493116c98a62060201c092621b8c154900a04d31140880c0493116c98a640281160992641689014092640884014092640d0714c912640201144909040431e8990180c04024990b04c53309c400c0493302c189a4403026998a0480302289234cc0704020124cc572629a07a34030249a0a24853408038040493400808a681c8c1489126a0e860100926a279212c880804d35050200a0893612c880608936030180a08936),(32,0x381c05064948b84c0206494842205222028334a45624028324a41006028124b0050229602c1005024960ca4c4e1e49603e1404024960281004022b1134b00a04020124b465262968200c040249683410040249681e0c05022b1117090080552d01408a5c329314b80b04020124b81506028124b85120018117490aa440f06a970120804024970c64c52f01808a5e238e0200925e07820200925e0201170900a04d2f180980e0493002008a60040114c05f262980b44853004c180c04930),(32,0x4020040249089044381e49088c440d082913348452261c8f15499a420282008092420d87008092442a93148802022910301803024918a84c04042b93348c51240101248c020229202814020249209e480402261100c0a2482c13149411080301249453261c0d15499a4a190c0180924a0201130880c04d2501810a4c180b0181124c2c1314980a06030224984c24020213891a4c158b0141124c028214985f262940522453244940b04852800c08a50128900c09250261100c089244d28),(32,0x8648050248d03e1c0102261334680804020124681d0c271302011a36180b010088e48d1b024109c4c91b02810060491b00c08a36050213c99238158a00c088e48d1c01808a382412018092380a8401c0923a138901c0923a060201c0923a259310088a24cd1d020100c0491d1309886484d26140b138981c1191d01408a3a2a1314780d06028124781f1023922478040228f002044e26168e347847240181247842220d07247c07040101247c5026050314c99a3e0101147c040229000804520130900804920),(32,0x9040281244c3f1c018115c980405113170a0a28279200c09228279200c092281d8d00c0922801811450120801812454030228a86e30040248a8a84c020248a81c0c040248b0ac4c2a102a9334581d0c018124583216018124581f0c0181245c09040201245c190a0201245c2e14020113491a2e0d85014092302a141460040228c02810040248c05224040248c044184c2648c82a10050248c8984c050248c81e0c060248c84820040226130040a2322492028112341b0c014088e48d1a03c180a0491a),(32,0x3022860ba5050c09c48040490c00808a182f9414342410018124345726018116098020510d01008a1c1a0c0100921c10070100921c0001164980804d0e150900c0490f174a0a1e178b1649921e0d860100921e04820100921e1188010092202b93010092200482010092200b0501009220020114401e0e020124440b060201244404022888221004024888a64c0402488832185a2848900c08522648909e4802024890180c020248909848020248900604513),(32,0xb45009064828060450517ca0a0c050200c0920c018114185626018124180b040201241c06022838b850040248380a04507058200a0490801808a10030114200a04030124205c282840ac4c48222a931409014085726028174201006030124241a0c2e142424652a2848bc5050900c08a121a0c00c09212018114240904028124285f282850602c04024850aa4c04024850100804024858be5050b00c08a16158a00c09216289201810b04cd0b),(32,0x303140a08c480104299453f0130c018223f049220181134919fc200f010091fc0b05010091fc0784010091fc2290164a11fe2c9413fc3b1c018123fc1108018123fc0a06018123fc5a2828006e34020248001a0c02022b9434000604291300809a001a0c164a05828582888081408030248082614040248082a1405024810180c060248100c0459284810a24c0806299313090a44c3b1cc8101c10050248102c14050448181e10060448180808542648180a0850314ca00c0c56286818100c04044818200c05024828b04c505020100804905),(32,0x120a89e4020113c842282790120c030247900c080302479092544f30e49084508f30141004043b26679804044f3108a004048f40080888508f40e09004048f4018108e508f5120a002043e2667a87248010247a8824c040247b07848372224940100a1ec0c89010091ee281513dc4728018123dc1210018123dc4928018123dc1410221301c219f0118b008091f00707008091f00d8a008091f0100a010188a4ccf902c30080c8f906048080c8f9168a8502c8fc1148808088fc06c3808088fc),(32,0x10089d80402010091d82313010091d80d05010091d8168a010091da28150dc791da018113b44526018123b41508018123b42812020123b84928020123b844260e8610c984a250ee0441808044928018143b81708028123bc2310038123bc49280903130a19de2093018091de0602104980604cef034100c048f0044180c048f0034100c048f0018089e00d87128a91e00984014091e002810f8991e0030113c40a04020123c4060227887a48040247881a0c060247888450040247880a044f2),(32,0x583804048e20241804048e20644006048e304c3006048e30181006048e30503006048e40543806048e403c28a8548e4008089c80805008091ca0886008091ca271407848964c030287281a10030447301c1403044730362003044730241804044730120805024740140c030247402e184b28474006044e80342006048e80181006048e900c089d22695068391d20483008091d2010113a84f2a27500c0801024750a2544eb01008985005026758a4544ec0c85808048ec),(32,0x1d9014ca80404572a86d89a50040246d808044dc0e88008048dc164a89b802011370562a020123705c2a26e86a3c030246e89e50030246e8aa54040246e804044f2802013374311c02012378291602012378532802012378572a0201160a99bc020113782c1a0201237c24140201237c06042994237c07042b15237c50280181237c271827130d8799c00f8900c091c001811380110a0181238052282708362004024708a654020247081a10030247083a2403024710aa544e2),(32,0xac54050246a04420050246a01408050246a81408050246a8b0584d503018aa54512866a820100302271433541c0e01812354040226b008044d603018a454170c66b03018030246b006044d7168b09ae2a15008091ae0a0500c091ae279400c091b00c0500c091b0299501408aa540b0686c020104d2802813360140828142364140802012364552a26c89850030246c88648030246c806044d903c1808048da154a88648542a66d07e44030246d09a50030246d0b0544db028100a048db),(32,0x1008be502b126670c454040246702a1404022d943338190a0483233c04022678b85004024678180c040246782010602a0201333c07042680c2544d0030180c088d001c109a02c14014111a0078201c091a40a83014091a403011348632c26900a044d2018089a42d14018091a4078201c091a60381134c612c2698aa4c06024698b45406024698b45406024698522406024698ba58060246a00e044d4174b09a80984018091a80b05154a80604cd4),(32,0xac540302462008044c5178b098a1b8f00c0918a2b1500c0918a018113185f2c2630663802024630402802024630c058030246386034602c120b331c1d120181231c060401812320622c264004044c80644004048c80080899231961324160e01012324652c2650c65802024650261803022b140080a194040300c091960181132c0c0830150100999607850100919602021330652c2660100c0304466006084cc02820bc5403046660d0584ce),(32,0x804020122f0321a020122f44b2a038222f40d06018122f40d06018112ca997a018112f42d182d1622f80904020122f80904291622f84f2a0081134a80a050be02c100a048bf16cb097e020112fc0d06028122fc03022a9622fc0904028122fc05022600b25836204600ac58130c2b9633000704020123004d2a0101230003022600b0584c10080898201011304502a010123044d2801822308572c008223080304261008044c40f08008048c4174b00a088c4),(32,0x808b0588b50c850b85802022d1642d8562a010122d8522a010122d8562a010122dc0e06020122dc3416008113ca004050b7164b006048b80c85006048b8140a006048b80241006048b801408972170901408ae58cb913098b25805022c160040a972028112e4210c030122e80904291522e8582c018122e82810020122e81e0c020122e8522a020122e83e1e028122ec1a0a030122ec230e030122ec190a030122ec0f06030122ec582c25e07038050245e00a044bc04c200a048bc070309c588bc0482008048bc),(32,0x19cb895e030112bc5c2a030122bc602c018122bc050225780a044b0190b8960020112c05b2a020122c01008020122c0562a020122c0632e2588ba5804044588140c04044588160c0504458826145b2c028332c40c04030122cc602c25980a044b303c180a048b301408966028112d0050225a00a044b4164a80c048b4024100c048b4168b006048b4170b096a2b15150a0a24c5328279352d4602e25a86a2c020245a804044b5),(32,0xd082b9622945e2e2528b65c3a202e1703c30b25d4a502c2006048a501c1806048a60282006048a6178b894c038300c0914c0182129c06060182229c5e2e253806084a71a0b8952010112a45f2c078622a45f2c008122a4682e25500404632c0181174a802054aa1a4b89560a05008091563096008091562b9401c18c65802028558221004044560160c602a45600608632c0e8832b00c04028122b805022570180805024570c65805024570c058060245701808060245780c044af),(32,0x1010938120a01011138020212700806020222705a2e068422784a2a020122781f1002012278582e00812278030224f0160c050244f80a0449f06838ae5c89f14cb0080489f160b89402a16128005042500985405044500120c05044500b65c4a20582808048a20201008048a215cb81e108a202c1806048a200c08944088415cb91460181128c07040181228c512c0181228c04022520a8580202452006044a403c2806048a4),(32,0x3820080912c0a040080912c15090100912e020115cb80404c97044180804897078300804898030100a04898094400c0489816cb81808502c64c01808050244c03214060244c8bc5c499018089322d17010091320f0715cb80a04c9901808932180b150b11340904018091340904018091342615118a0a458c9a0c4600a0489a158b86c3c592e0382160b81008572ee4d08e54050244d0b86049b02c180c0489b02c180c0489b0ac580c0489b02c180c0489b080489e58110a29160180a9362a971270552e24e0080849c),(32,0xcc6048e03818080488e02810080488e054380a045a2c6470502c5e2e01813238653024781208040244780a0448f160b0a65427162b960140a91e078600808ba5c0a088478b65804024480080449003028bc5c18106480ac58040244804e28040244807a3c05044488bc6049101c200808891054380808891088480808891058300a088930dc680a0889300810b45c893040280808893074380808893174b892a080415cb112a188b0080912a058300c0912a0c0500c0912a170a00c0912c2e9805c28b860c96),(32,0xd660487198b8502488700c0890e040200c0910e0482010091103317122067301c0e1a8c191002011220271002012224040224480e0804024448321804024448c25c200e2e160100a1121107194c11143418122802022450281465304450020448a1a0c0916301700c09116080300c091183498123016080201223021120201178b00a0508c030100c0488d0180891a341812341106030122341c10030122342f18030122346c3224700a0448e),(32,0xd04030121fc623023f8260c050243f86c38050243f8522c050243f85e34050243f8b25c050243f80c04480034100c048800c068b25c88008c50bc608800a460a658010264000604572e02013200180e2f182204603024080c0448115cb80604881140b00a04881018109040605010111040806154b91040806010111042f981208030424100e0c03024420d26048402c20040488417cb8040488400c1090a04030101110a0102190b80808c8506830cc5c887),(32,0x542602811a8b98f23417014090f2028111e4672c038121e84920040121e85a28040121e84e24040121e85226020119cb894446a2ea3d0d05c070243d04818070243d8561c070243d8c8583c1c43d89a48060243d8803c060243d8a24c060243d88a44060243d82a10060243d83814060243e04618060243e08c44060243e07238060243e09448070243e07c40070243e01c0c070243e02a10070443e83814080443e87e40080443e86434080443e88244643243e884445f3043e86c3c060443e80c0847d),(32,0x1004030121d41004038121d47a30028121d40702381721d40e04038121d41906048121d8722e070221d8090223b0f060050243b01004753043b0d458050243b0ec6001023b9831d80602381701c098ec399706c210ee3d18110590ee0782018090ee321501c090ee3396014090ee3a98018090ee3316018090ee0983018090ee2c1201c090f0040111e0682c030121e05c28038121e0733013871c8c18f003011b8b90f00602018090f03496018090f22811018090f23095018090f239180e458e260c79),(32,0xb04030121b80f06030121b81206030121bc06022379046446f1f4c01a0c86f09038080486f010088de0402010090de0582010090e0409911c01f0c020121c0722e028121c003023c98004098e0030111c40602238834140602399731c4783005831e8c18e23917018090e20e85020110e40a841ccb90e43e9911c87a3023902610732e12071c4ba0e402021d8c10e40c85010110e41205028110e8050200c090e80a0300c090e83c1801008f260030283a0280c050243a00c04475),(32,0x1608060243412a6446902c100a04869084311a60662463481e0c040243480804469094380804869010088d2028111a80a04028121a8832e0101230c0602906a08030080486a220c0080486a0f4580a0486b230c88d6020111ac1b0a020121ac812e0201200b98d60582010090d81b8a014090d8449900c090d80b04010090d80d05010090d8030111b41106020121b43112028121b41106028121b41508028121b407022370180805024371086446e0ac400c0486e),(32,0x1989014090c60703238c00604c63014088c60703018110c84d1911900e06030221902d1003022190080447182190822e0282214b804088e3003026190922e0b832198070223307224070243300e04466098300e04866224b80e0486601c088cc4a9901c090cc0401119c993223386220070243392060070243383c1407024338260c070243391c6007024338260c07024338280c080243412c644680a4380e0486823cc06e28868058200c0486802c100c048680b0400c04868),(32,0xee60040242d0f064050442d80a0845b1e8c88b60604010110b60202116c090402012174040222e9066445d01c10060485d1e0c0060485d010088bc4399090490bc018111780c08018121780f080181217c8a3222f90864030242f8100c7e300201317c0b06028221800f08018221808b321f0c230c98c0020211801008020221800b04028121880502231072280502431116600502401731880b040281218814080281218c050223192e64463),(32,0x48111588b3422b010044560742810048560fc70100485602008f66085603c1010048561d0b83c188571e4c0100485709c401204857204c88ae4099115c14080381215c361a0381215c79301008215c060222b8240c060242c02c14060242c0fe64458074380a04858030180a048580b8600a048581d8c00a0485802c100a0485903c200a0485905c300a0485901810fc648590a058f064622a3d994164030222c80a0445a02418060485a04428080485a),(32,0x200a018090a24018018090a21586018090a21385018090a44619018090a40782018090a40b0301c090a41c8901c090a44018010090a41205018090a41004018090a60401114c0802229810044530381010048530c4400604863262983a1007024298320c080242a110644540b4380e04854214c8903c8541f0c00c048541dcb8fa60120662a00a04454054180a0485401c088aa080201c090aa128601c090aa238f01c090aa4199024110aa078201808f860070282a90e64456),(32,0x383018110940b0401c090981d0901c09098038111301408038121301b0a0381213014080381213000023f9801c09898431911c5909a070301c0909a19081fcc909a3e990180909a06030180909a09840180909a0603204c909a1f0a0140909a4119104510c64c4e0181089c3b98044210a64c4e0141089c06030141109c1c090181109c1406208c10a01285018090a03816010090a04619018090a0030111408b32018121cc98a01887014090a03595238c84414c51078200e0485122cc80a04851),(32,0x17890100908a020111142510020121141908020121180a04020121182a10028121188b3201812118200e0201211814060201211c05022238220c8b32290e230ca08e12070100908e0d860100908e078201409090078201809090461a124690900f86014090660c48058280a0484809838100484902408892469a1124080222483214080242990040a0920804020090920f8602011094218b020110940803020110940e86020110943e9802011094451a11287930038221281008409912c69046504a),(32,0xfc5c040241f81408040241f93a6844003c180a04840234c00a048401e4b00a04840014088800903014090824e1a1104090402012104872e02012104732a020121048e30020121040c040201210804022210803005024210dc5005024a19184911a60772ac2105820020245980140a0840381110c96340281210c290e4718074318861d0b0140908634130fc691a60050282186028050242184818050242202a100502422126684440d05008048440241008048440a848080484407828080484503c180804845),(32,0x102684370301806048371e0c80204837214d0870018110e00804018120e0050221c910684391f0c8080483901008872050301011074409901411074459a10e88232028220e87430028220e8050221e12a6843c01c10080483c030191a6883c02411146483c03c20060483c264d087a010110f40a06010120f40b06469900c0987a4e1a10f80704469920f80804010120f80f06020120f8813047190080987c0281238c12264c3f270d0060483f),(32,0x20911bcc80804c2f094480a048300f0780a048300a050f66870323a1a40c07b34211120c0030221801e0c030241883e20030241886c3803024188de6403024188160804024190361c050241906434050241901808050241901a0c060241980c044331f8d08660a8601409066160c0140906603011c8c80a04c3302c180c08834018108683f1a10d00f0a028220d026163c1a20d0040421a0e064040441a008044361fcd086c04831e4d106c38980080906c01011c8c0b450c36),(32,0xec6804024148cc6004024148d464040241488e446c32020130a44620020120a87534100720a8612e018120a8160a351900c09854070300c09054208f00c090562e9601409056371902810da64c2b02810080482b0f4700e0482c1bcc80a0482c1bcc8060482c15ca8ea68231061600a0442c1c0c81c0c82d12c90080482d0100885a1a8d1d8d105a369900c0905a37190100905a23110100905c3b1a1a4c0e8685e2c8170120804024170ea68120a41708a4803024170824004024178e66804024178080442f),(32,0x76340381208c6d320381208c08022118140874340181308c190a36990a848d6640102a118180806024118321406024120da640b0441204a2007024120de6805024120261006024120e268441e379a02010e0694240140884809040200904a391a0180904a329801c0904a0e871bcd054246d348128180c06024128c660060241280c084261c4d084c26920141104c04830141104c2e971a8d00a08c260141084c2f980141104c3b1a10a047203a1a20a00302214006044281a0c8060482812c900604828),(32,0x1008838281100408fa68020280e0501c040440e89c40050440e8522003043b190041203a3c990101103a0d040140903e11850140903e12860140903e240e0140903e13860140903e409a018090400a0301c090400e8401c090400f8501c09040210d1e8d00604c20084280e048201d0c80a04820018088420602018090420602018090420a83018090420b84018090423a19018090420c84018090423d1a1088050221100a04422038100a04822040180a0482207c300a04822048180a04822),(32,0x8200009008000110142c340001201830340001201c37340001202000021e9a00409812221a024588668c0a00008814249a0000901601840000901801030000901a00820000901c0001103c56340185150c800090100887000048120846804088131d0d882a01011b4d00608c1507858da68000260a82e28020240b0d868020240b06a34703440b8282472340081305c03040081205c010220c002044181c8c804088191dcd004088190b848040481b01c10040481b1c8c0040481b0ac40040481c),(4,0x3e6c000240000004401088d00004802090d00004803)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,8417,177864110452535285046475244⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 8417 177864110452535285046475244 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 8417 ≤ n) (hu : n ≤ 177864110452535285046475244) (hr : n%9=2) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 54017*2^2007+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p54017_2007
end A069869P54017_2007

namespace A069869P64083_498
open A069869Coverage A069869Replay
private def P : ℕ := 52442172581452114864013808835450759117874768059144430226114440185426135518750189875146149331630229025675067844736608007620917362807493410759113008377495553
private def cmds : List (ℕ × ℕ) := [(32,0x8180004878000088f20083000090f40083000110f60103004100004c7d00410000487e000088fe008200009100000112040004241002080002442000044850001090c0001122002060082000099120001122801040001222c000224600208000244680208000244700208000244780004490000089220082000091240001124c010400012250000224a800044960000892e00011260000224c8000449a),(32,0x10280004855004100004856000088ae0205000090b00184000090b20103000090b40082000090b600011170030a00022174000222f8061000024300061000024308061000024310040c00024318020800024320000446500820000886600c200004868000088d20103000090d40082000090d6000111b00106000121b40106000221b80206000121c00104000121c4000223900610000243980610000243a00004475008180004876008180004877),(32,0x106000120c4000421900818000241a00818000241a80208000241b0000443700c30000883801030000483a01030000483b00820000883c00410000483e0000887e02860000908002860000908202860000908402050000908601030000908800820000908a00011118040a0001211c040a0001212003080001212402060001212801040001212c000222600818030a00013134030a00022138040a00012140010400012144000222900814000242980004454),(32,0x2070000901202070001901401030000901a00820000901c0001103c050e00012040010600012044000420900a1c000240a000044150143800048160143800048170082000048180041800088190000883602870000903800820000903a00011078040c0001207c030a00012080010600022084000221180418000241200418000641280818000441400a18000241500a18000241580a1800024160000442d01030000482e01030000482f008200004830),(9,0x1100007100001200402060001200801040001200c000220200a20000240280a20000240300a20000240380004408)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,2371,64113349⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 2371 64113349 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 2371 ≤ n) (hu : n ≤ 64113349) (hr : n%9=4) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 64083*2^498+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p64083_498
end A069869P64083_498

namespace A069869P3_3168
open A069869Coverage A069869Replay
private def P : ℕ := 1380853223835046398677555685749717527289449248434352103330846207792642946187838302056511758576109816622427369959068923556921981315277785022443760583130753841876980687162211332992457594952044151875749454691413809020031833985118285520338215779785351709469245469114815734367017516578125037110771381577237490811131912634678302089707311632077600374744294004347679473530489027128387422763336139122054133440591716842958042787726537184246221093903355539853340108876817506383985812500082542671571209994201575898147334929326755225101606364111267634618533017615806026092164189174212980186292169344791584994154400475163459936922151680578815215566163992020576475193479143368620403744626156347382561332941559147884048444195148395985512387478492084615011799249851596038528168472887561331453898308909945515266131091675524977708371841164524084290421585575972360292481837615122596385157365920870409303599451143275888776348286904592002988477218142219710757358969710148845569
private def cmds : List (ℕ × ℕ) := [(32,0x80c1002047d10060806085d1802047a301420f4801830040974802841e94020600012e9400023d30060c010400013e9c0002018300409f5002031ea4020600012ea4020400012ea801023d5804047ac00c180004bac00410060cbad00410f5a01831ebc010400012ebc010400012ec000023d880408010201820000a76401011ecc000201022ecc02043da000047b400008f6a00011ed800043db8020800025dc800047ba),(32,0x48501c200204f91028280608b9200408f2404851e4c070800812e4c01023ca0060801025ca0101401025ca80204795014200204b96018280204b9602028060c070a7cb80004797018200004b9801c200204b9902828f340203004080a0c06089cd0080801025cd8040801025cd8040479c000080e10b9c02020f3a03040040973a02830040973c02830040973c02830040973e02830040973e0303004097400203004097400303004097420102004080e10fa1010100404ba2),(32,0x1c300004b7b004100c1400047be00a0c01025bf01018070a04863df8030400812dfc050804862dfc01023c00060c01025c00101801045c08020878100808f060406000097060305004081018f84018280204b8401c300208b85010200208b8501c30f0e01020000970e00811e20080c3c48081400025c480a1400025c50000478b020280004b8c00810121401027c680204090a5c70121401025c70141401025c78060801025c78141401025c80020479001c200204b91),(32,0x4765018380004b66000080e1c01027b380e1c76801c380208b6802838ed40184000116d40102000096d80081030380004f6d00808edc0607000096dc0506008096de060701018141800029b78080801025b800a1001025b80040477100c18161cb7102c380c10b72024300004b7200408ee60587004096e80406004096e805071dd4080c00812dd401023bb00e1801025bb0101c77700c200004b77008180004b78004100e1800027bc8101801025bd0121877b),(32,0x182004096a808091d540102060800009eaa0384004096ac0688004096ac0283004096ae0182004096ae0182004096b000811d6001023ac81a2001025ac8181c01025ad0020475a030380208b5b030400208b5b034380204b5d038400204b5d02c300404b5e0303800040e107af016180e1000813d7c080a00812d7c0e103b000c10010205870000a6c00202004096c2020300408141cf6100808ec4010202c416c400811d8c080e00812d8c09103b20040801025b201020765),(32,0xc101a1c00027a08181801025a100204742028280404b43038480004b43004081e24b4401c200204b4403c480204b45014180204b4500408e8c01820040968c06890040968e00811d1c01023a401a2401025a4016200d1201033d2400023a48182401045a50060801025a601c2401025a60020474d03848060c090e00814d340f12050703849e9c03860000969c00811d3c10123a801c2401025a802024751008180004b51004100004b52000081e2001027a982024754),(32,0x1023970060801025970222801025978020472f010100404b3003c500004101479800a100102080a3cc401023988060c020459901e28000459900a0c020259a00004101403853cd0101400812cd4020400812cd40204078a2cd8000239b01e28010259b82028090c078a3ce0010239c02028739034480204b39040500204b3a034480204b3a04050e7606090000967606890000967801020040967a090a1cf8000239f02024010259f82428740040480004b40),(32,0x811c680708080b2c6c101600812c6c131838e000040d14080b0040a638088b1c74030400812c74010238f0020471e044580204b1f038500204b1f00408e40018300409640070b0203964200820000964200011c880e1400012c8c01043920282c01025930222801025930282c727040500204b2700408e50080a00409650090b1ca40306008103c48000532901c280208b2a004101c28b2a014180204b2c038480204b2c00c100204b2d014180204b2d),(32,0x30400812c14060800812c1801023830080c010258381c2c101800813c1c0204088c2c2000023840223001025848243002045850000470a03c580204b0b044600810121878601e2c00025860060c00025868040800025870020470f04c60e20080b00009620088b00409622078a0081162400011c48121600812c4c0c1004062c500002088b03c500205314048580204b15008100204b1504c58e2c00011c581014000104858020531704858060cb1800c180208b1800c102630b1a),(32,0xa14010257801018010257880610101a068b0446a5e20305000095e40284000095e60203004095e8098d008115ea0102000095ea00811bd8141a37b82230000257b802046f805468df2090c000095f200011be8141800812bec161a37e0222c000257e00810141800813bf4030600812bf8070a00812bf8010437f80a10010457f8262c010258080608010258081c20010258100204702030380204b03048600204b03028300204b04014180204b04020280204b05),(32,0x384004095b600811b6c050600812b70101a00812b70030400812b74010236e802040e1a56f01c34010256f022386df008100004adf004081e340002770002046e103868060c0f1a77081c30000257101a2c00025718182802065720203400065720061001045738121c0104573802086e901c280208ae9054680204aeb014180204aeb00c100204aec00c100204aec00408dda00811bb4101601012bb8121a088c00009ddc0608004095de068a048680204eef028380204af0),(32,0xa8e004082c38ec803c500204ac805870d920689004095920b0e1b280b1000012b280a0e0b0e00009d9600011b30181c00812b34070800812b38181c00812b38050600812b3c010236780608010256802a340102568002046d100408da20c0e004095a40b0d004095a40c0e1b4c1318088b0546800092d3034380204ad5044480204ad602c300204ad603c400204ad7024280204ad7034380204ad801c200204ad802c300204ad9014180204ad9024280204ada00c100204ada),(32,0xa0e004095640b8f02c48303ceb300008d66098d0000956800011ad4171e078a0547000052b6014200004ab7010180204ab805c781418181e75c80408000255c802046ba064780608abb054700204abb06078d7800811af0171e00812af4151c00812af4161e35f02838010255f02c3c6bf04c700204abf05878d80090e008102638010296002c3c6c100408d82050800411584090e00411584040605471588018400009588010304c680004ec5048600004ac6044580204ac7),(32,0x3a406a1064780204aa107480d440c8f01418343c0002951006080102551806080102551802046a400408d480d0f0040954a0b8e0040954a07890040954c0c0f0040954c06880040954e04860040954e05870040955003850040955004860040955202840040955203850040955401830040955402840041155600821aac030400812ab4131c0082058780e152ad00408d5c0a8e0040955e0b8f0040955e078b00409560018200409560068a060782a38eb100408d62098d02038303ceb2),(32,0x24280004a8e020200404a8f070800004a8f068780608a90014180204a90068800608a9100c100204a91060782c341b207490020469200408d260d10004095260d100040952800811a501a2000812a54181e00812a540b0e00812a58181e00812a58090c00812a5c181e00812a5c070a00812a60080c00812a60050800812a64060a00812a64030600822a68040800822a68010234e00408010254e03640060a0d103a74000234e8323c010254f03640010454f8020869f),(32,0x1a2433c02e44010453c0344467a008180208a7a06888cf8000119f01820000129f4000233f03240000253f804081a2000013a000a0c00012a04090a01012a081a2000012a081c2000812a0c060800812a0c02040e102a10040600012a10030400812a141d2000812a18010234300a0c01025438384001025438060801025440141c010254400204689020300204a89074800204a8a018280204a8a00410d160204004115160e100182151a0102070800004e8d),(32,0x182004094c40404004094c60081198c060600812990152000812990040400812994131e008105888142526500808ccc088e058880004e6605c88020ca6705080020ca6700c100204a6a014200204a6a00408cd60183004094d60a10058882438e6c00410cd80b1119b81420000129b81420000129bc0a0e000129c0090c008129c4070a008129c8070a008129c80508008129cc0508008129cc0306008229d00306008229d0010233b00204676068900204a7705c880204a77),(32,0x1023270081001045278324404080b100203a49e0102078914a20102000094a2008119481f24329838440002529800041d22008139501e2232a8020465506c800204a560708802041d2272b01a24010252b81a24010252b81620010252c01620010252c0121c010252c8121c192252c80e18010252d00e18010252d00a14010252d80a14010252d80610010652e00610010652e0020465f004083244a5f064880204a60068900204a60064880204a6105c880204a61028280204a62),(32,0x2830040947a10110040947c01820040947c04040040947e008107c9147e0303008094800f1200009480008107c914820182004094820e1100409484008119081e240081290c1b220081290c0708008129101a22008129100506008129141b22008129140304008129180f1200812918010232381a20010252383c4801025240161c010252401c2801020f123924090c008129240c12008107491c940385004094940508004114960284004114960406004083848e4d00c100204a4d018280204a4e),(32,0x50700204a28070980204a29048680204a290709802041b267150203001025150384c62b038580008a2b0344838480002716812140102517012181f2651780e10010251781218010251800a0c010251800e14010251880608010251880a101d245190020463200410c660e920041146611130101946a0f920040946a111318d80204000128d8010231b8464c638080900004a3802c384248000271c80208000251d0000463b080880204a3c01c200204a3c080880204a3d),(32,0x408c2a04850040942c0f130040942c03840040942e02830040942e02830040943001820040943001820040943200811864010230d0384c010250d03c50010250d8364c010250d83c5061c00008c380d9302c483248000290e80610000450f004080102510010141e245108000462107c980204a22014180204a2300408c460182004094480f130040944800811894010231283c4c01025130384801025130060801025138384c010251380204628),(32,0x24380204a01034584050a0201c300004a02018280004a03014200204a04088a0c0a01830041140a1214181c010230380204608084980204a0808ca0c12109300011412028400009416020300409418119418340204101300409c1a00810809941c10130040941c1013183c010230784450610078980204a1004c500204a1107c980204a11044480204a1201c200204a1203c400204a13014180204a13034380204a1400c100204a1402c300204a15),(32,0x90a008127bc0b0c008127c00708008127c0090a109400409be20283004093e20283004093e40182004093e40182004093e6008117cc01022fa03c5001024fa040501b244fa80a1401024fa83e545f600c2002081d26000247d80306008227e001040e9427e001022fd03e501c26008137e81d26010127ec1a24060707ca000051fb00808bf80e13000093f80202008093fa0f94000093fa0d92004093fc008117f81922008127fc1d26008127fc1720008107498324520002c400204a00054784050a01),(32,0x121801024eb80e1002024ec00e1400020d95376006080081276404060081276404060081276802040081276802040d1501019bb60001176c1a2a008127701b2a0182277401022ee836545de05ca002049de06ca8bbe0004177c1f2a0001278c050c00012790040a0001279403080001279802060f9400009bce0f94000093d0098b004093d21094004084450dea0445002049ea04c5802049eb03c4802049eb0445002049ec0344002049ec03c4802089ed02c3802089ed0343802049ef),(32,0x386004093800e15004093820285004093820e15170803080001270802060001270c01040001271000022e283c5400024e3004081f2a0001371c00022e40425401024e483e5401024e480e1401024e50405401024e500a1001024e580e1801024e58060c01044e600a1401044e6002045ce00c1836549ce06ca800049cf06ca800049d00445802049d1068a802049d103c5002089d200c2032549d20344000049d40303800049d502c3002049d606ca802049d60242802049d7),(32,0x40681a2c1e2a008146ac0508008126b01e2a008126b00306109626b40508008126b4202c2d70060c01044d7040585b000408b60078b07cb13620e9500011362018300009366010200009368008116d40204119626d8212c000126d8090a008126dc222c2dc00e1001024dc00a0c01024dc80a0c01024dc8060801024dd0060801024dd00204202c4dd802045bb080b0b780e95000093780f15014203a5400028de8162001024df0060801024df8121c01024df802045c0),(32,0x3a5c00044c983a5800024ca8000459607cb00004997080b0000499800418000499900010b3411970000933804070000933a03860040933c1217167c050a0001267c040800012680030600812684252e2d100208222c0001368814160081268c212a0081090b1b48090a0040934810950040934a08090040934a008116980e10119600409b4c11960040934e0081169c1f28010126a0212c000126a0151e010126a4202c0608084b000051a90243002049aa0487002049aa01c2802049ab),(32,0x161801024bf80204580024280204980080b8020498101c20020498103840020498201418020498203038020498300c10020498302830020498400408b0804050040930a0d170040930a03040040930c02030040930c0203064b80c10d87008100204987064b8b1000011620182e0b9600409b120c171628050800812628182e2c58060c00024c58040800024c60020458d064b8265098e054b0020898e03478020499005cb0020499002c70345c991068b80008991),(32,0xa0c01024b580e1401024b60060801024b600a1001024b68020456d00c18506096e090b8000496e00008ade1397004092e0149815c4272e000125c400022b904e5c060814170000a2e60586000092e80505004092ea0182004092ea0404004092ec008115d80606008125dc272e008125dc0404008125e01b20008125e002022bc8323c242e1115094b80005579008104a5c97a094b8000497a04450020497b090b8020497c03c48020497c01420020897d03440020897d00c10020497f),(32,0x1014008125602830040525640e12008125642730008125680c100081256826302ad8141c00024ad8121801024ae04c60060812983574070a0081257426302af00a1000024af0080c000213180040a2be018209cc12c00205004092c01398158402080081258427302b10000c242e00833588293000812594090a00812594090a0081259807080081259807080081259c05060081259c0506008125a00304008125a00304008125a401022b48020456a09cc0020496a0a0c0020496b),(32,0x233000012508121e0081250c26322a20203800024a201e3401024a284c6454603460000494603058000494702c50000494802848000494902440000494a02038020494b09cc8a980306000092980285004104a6000048a68020454f00c184c600a0e6a784e6000024a800a0c00024a88080801024a90506001024a9004045530a4c0000495300408aa81317004092a8149803840546003048aa82c3401024aa8546007084ab0283001024ab0060801024ab8242c01024ab80204558),(32,0x98c8020492e01818020492f00408a5e020200809260121900009260020200409262008114c402022990446400024990080c233249984060000249980e10010249a03e5c030449a80a0c010249a8426453600c10020493606ca8020493700408a6e0c94004112700f19004112700b9200411274078c078c00208d3a05480020493c02030020493c04c78020493d01828020493d04470020493e01020020493e03c684664050a69f8040c000249f8020800024a000004541),(32,0x408a30141a1464253200012464050800812468283428d8060c000248d804082632000134700b12000124740a1000812478263200812478080e0081247c040c1399247c060c00012480050a0082248401042918060c0104491854640102492802045250546052649260a4c8000492609cc0000492701820000492801418020492904040020492a00c10020492a03838020492b00408a5606060040925812980040925805050040925a0688098c80204d2d02020020492e),(32,0x151a0040920a05060040920a02030040920c04050040920c01020a0d120e03040000920e028300409210131a004084e68d0900c10020490906888020490a00408a140c1000409216121a004092160b0f00409218080c004092180a0e0040921a070b0040921a090d0040921c060a0040921c080c0040921e05090040921e070b004084268d1002040020491003050446891101838000491101430446800026890040c000248980208000248a0000451508cc80004916090c8020491709cd04c64918),(32,0x104000123bc00022780526800024788121c010247901c242d3647980e18010247985a6c4f40142802048f40b4d89ea0184000091ea0103000091ec00820b0d00004cf701c2002048f80b0d002048f90141802048f9004089f40182004091f4151a13ec010227d8546c4fc0a0d000048fc0041800048fd000109fc149900408566800028800262801024808080c0102480822240202481004082a34481002045030384002049030a8d00204904030380204904),(32,0x111a004091b00d14004091b00081136418260081080d19b2111a008111b40b1200010466c020686d02a40243646e00608010246e00608010246e802044dd004089bc101a004091bc111b004091be0c15004091be119b004111c00b14004111c00183088d11c40a12000091c40991000091c60910004091c8111b1394101e000123940f1c000123980e1a0001239c0d18000123a00c16111a000099d20387000091d40306004091d6139b02c48506ccec0102800048ec00c2000048ed0081800048ee),(32,0x181b0040918e0081131c0d10008123202e36008123200b0e00812324010226481218010246505a6c010246500e1401044658586c010446580a0c01024668586c010246680608010246700a0c0102467002044cf00c1002048cf0a8d802048d0004089a0151b004091a2141b004091a20384004091a40384004091a40283004091a60283004091a60182004091a80182004091a800811354010226a84868010246b0486c010246b002044d7070a802048d7),(32,0x1830000916a010200008626c010285b00204323645b80608010245b8646c4b8004089701a1c12e43136000122e40204189b000099740b0c000091760a8b00409178191b00409178098a0040917a03840040917a08890040917c02830040917c07880040917e01820040917e068700409180008113000b0c00812304303600812304090a00812308010226100e1001024618606c010246180a0c010246200e10010246200608010246280a0c0102462802044c600c1002048c6),(32,0x608010245181a1c0102451802044a402c3002048a40c0e012148a50242802048a50141802048a601c2002048a600c1002048a70141802048a700408950018200409150179c01c29152008112a40304008122a82f38068a0b8e002050aa00408956060900409156181c04c685e70cac0284002088ac00c1802048ae0203002048ae0041095e03050041115e191c008106270cb10101800048b100c1002048b20cce0966008112cc333825a06270010245a066704b5),(32,0x323800812240030600812240090c00822244010424880e10010244985c6c010244980a0c010244a05c6c010244a00608010244a80a0c010244a802042f3844b00608010244b05e70010244b802044970bce0930159b00409130181d1264080e00810b8e00c142c36000162641c2000812268060c008122681a1e0081226c040a161c0a4d05a7109b06070000489c05c68020489d0bce00a1089e05460020889e0c0e002048a004c5002048a003c4060708a10444802048a10141802048a203c4002048a2),(32,0xb0e008121f0313a008121f4090c008121f41116008221f8070a008221f80f12008122000506008122000d10008122040304008122040b0e00812208010224101218010444185c74010444180e10010244281c20010244280a0c01024430181c0102443006080102443814180102443802044880202802048880c0e8020488901820020488900408914020300409114181d004086274c8b00810020488b0c4e8283488c00008918171c0000911a00820bce00004c8e01420020488f),(32,0xc10020486a02830020486b004088d60405008090d8189d000090d8179c004090da0284004090da0c8f004090dc0183004090dc0b8e0c8e90de008211bc1518008121c4313a008121c41316008121c80506008121c81114008121cc0304008121cc0f12008121d0010223a01a20010243a85a70010243a8161c010243b00a0c010243b01218010243b80608010243b80e14010243c002044780142002048790ace0020487900c185e7487a0b0e0000487a03040000487b),(32,0x2028010242c82228010242d01c24010242d01e24010242d81820010242d81a20010242e0141c010242e0161c010242e81018353a00813174090c00812178090c00812178070a0081217c070a0081217c05081b1e2180050800012180040600012184030400812188343a231802044630d8f08c8191d024286674000283200e10010243280e10010243280a0c010243300a0c0102433006080102433806080102433802044680040862748680c8e802048690c0e8020486903038020486a),(32,0x10222280408303c00813114313c223002044460c4f088e179e0040908e189e1120030800812120313c2248020c2e3a000231240b120081212c323a00822130091000822130343a22700e18010442704650010242800a1001024280424c01044288060c010442883e44010242980204453074800204373c62a06874010242a0363c010242a80a0c010242a83238010242b00608010242b02e34010242b802044570546002048580d4e8020485804c580204859),(32,0x4e5c2f3c000130c8050a169d20cc1a20000120cc191e000120d0181c000120d4171a000120d81618008120dc323c00810bce98700a0b004090700607004085e74c3904850020483902830020483a04048020483a020285e7483b03840000483b03438020483c01418020483d02c30020483d00c10020483e02428020483e00408607483f01c20020483f0ccf0020484001418020484003438020484100c10020484102c3066780102621002044420141802048430c4f0020484300c1002048440c0f00204844),(32,0x60a0000903205890000903405080000903604870000903804060000903a03850000903c03040a4f00204c1f01418020482002c40020482000c1002048210243802048210040884403860a4f00204c220b4f802048230204802048230b4f884803080000904802870000904a02060000904c01850040904e171e10a00108000320a0000221586074000241605e700102189e0000a05a11950041105c169b0041105c1093004090601599004086278c3007c9002048310a4c00204831074880404832),(23,0x88000e1f000090020f1f00009004008200009006000110101e3c000120141f3c0001201801040001201c00022040407800044048040c00024058020800024060000440d080f0000480e054a0000480f05098000481004c90000481104888000481204480000481304078000481403c700008815038600004817034580004818)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,9492547,3595533314717716346209268843788⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 9492547 3595533314717716346209268843788 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 9492547 ≤ n) (hu : n ≤ 3595533314717716346209268843788) (hr : n%9=4) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 3*2^3168+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p3_3168
end A069869P3_3168

namespace A069869P257_279
open A069869Coverage A069869Replay
private def P : ℕ := 249632952651006185613150855026822179503549278818199928480857894651449200648869292015617
private def cmds : List (ℕ × ℕ) := [(32,0x103004100004c330000886800820000906a000110d80104000120dc0104000120e00104000120e4000221d0000843b0000887a000110f8000421f802080002420802080002421000044430000888800011114010400012118000222380004448000188920001113000022268000444e0000889e00011140000222880004452000088a600011150000222a80004456),(32,0x420000c80f004100004812000088260184000090280001105403080001205803080001205c030800012060030800012064030800012068000220d80410000240e00410000240e8020c000440f0020800024100000442100818000482200c2000048230000884801840000904a0001109802060001209c0206000120a00206000120a40206000120a80104000120ac00022160040c00024168040c0104000130b80104000120bc000221800008431),(14,0x1030000900000820000900200011008030a0001200c030a0001201002080002201401040001201c00022040081403080001302402060001202801040001202c00022060041400024068000440e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,923,178115⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 923 178115 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 923 ≤ n) (hu : n ≤ 178115) (hr : n%9=5) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 257*2^279+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p257_279
end A069869P257_279

namespace A069869P39623_1977
open A069869Coverage A069869Replay
private def P : ℕ := 542311460242888772650689481857577481900647810815100311380930401816932398976682292770652995423304175531608873091824057548907937939003429906333561874930754890021794743526543196495448529266204273455217882886801423487303489388949971931539123359060454171107908329799660292626239426000548896490284375544444381217110157570921325608191857615297314972380606967124521538572796182070109072711896678641254510562500676759719203981810448644558136864006502947804427702670038054963129650623699852848963728832101172635616831612933156003150911803757805382705539461658570916333947415074706494701876669546892529768595457
private def cmds : List (ℕ × ℕ) := [(32,0x1810c9e0302193c06043278201064f02418c9e0202193c0904020129440904020129441006328806040c065288100803025288080465201008ca40382004094a40201028100a0409040181594805023298180c65303018ca60281194c08043298080406040101394c040232a0100c65401810ca801011950020232a00a0c65500808caa0001008114aa01021958000232b00004657),(32,0x36100b04020139280c040281050180c0924a058180c04a4b038100c04a4b06418c960301192c060232580c0464b03c100e04a4c040100e04a4c01c08c980c8300c094980702018094980782020094980a8301808200c0d0402810481b498080201c0949a080201c0949a08820200949a0d851934070232681e0807025268100464d038100c04a4d02008c9c040119380f063270100464e04820c9c0381193807023270160c030252700c0864f),(32,0x120c060452180c04645020101c0ca4503c18c8a0e05191414083228100c02020904391402023228100804025230241008040b84014102a11646038180604a4605018c8e040200c0948e0181191c12060281291c1d0832401a08040252401c08050252403610648024100804a48010081808050205020040ac9006820200949204011924080232482a0c649044181408010209830080ac920301192408023250300c64a02c100804a4a02c100804a4a034100c04a4a),(32,0x60201c0c140871f03010050251f0260c0b0451f80c0463f030100804a3f030100a04a3f044180204a3f044180a041206020148fc0f040381290007023200381464001808c8008830180948008830180948003811904160832080e0464106028c820b050100948205020180948206840281008041208000159040502058329080d060281290805020a052908150a32100a040b06080439080302040301409c840302030194860382190c160a32181e10643024180c08a43),(32,0xf04048128e81d08030107020140923a018083010030271d0280c230a51d03610060251d05a1863b09428c76160618ec0e04040128ec1908118528ec05020f8501009c760682018094760882020094780c0301809478150618f00602118528f0230a31e00a041708008138f006020d0401c09c78040118f41104040128f4080231e8441463d064200e04a3d084281208a3d068200c04a3d060200c04a3d038100e04a3e08c28c7c09030200947c09030140947c0903014083c14e3e),(32,0x68200a04a35080280a04a35038100e04a3601c08c6c168618d8060231b02a101406030138d8060231b02c0c0d040a0338dc0d04030128dc060231b85c186370682042140202158648dc0d04028128dc1b08028108c28060523705c180a04150671c00c046380bc30c700b0301809470038118e01b080281094281c081c08018168e01104040128e4080231c85e1863902008c720782020094720d8401409472128502009472100404011474170618e8080231d05a1863a),(32,0xa0462e01c08c5e038118bc1d0c31780e0462f014081e140102717832180602517826141e0c51802c1405025180141006025180461c63006c300e10a30040280804a30030280804130a0584048280205a30064302010140a7188201008065188060c230e51880a0c1c0c5188060c140a51882e0c080251a06c1c63402008c680d0400c09468160601409468038118d01a08038128d01606038128d41b08068228d40e04168628d4060231a85818635054200a04a35),(32,0x2840443018140408912026180e0a09060302828180202d1202014050651282a18625044280a0ca25030100e04a2807c38c500b8601009450030118a0140c030128a006023140301862906030c52020118a4050231481a141d0e51481c14040251481814040251481c14040251501c1404025150301862a058300604a2a030280e10030271502214090851582214020451581c1405060c0638ac0808090500411c5607030040945a048200c0945a06020100945c020118b8190c0402060300a0522e),(32,0x1b0e028228700f0802812878210e30f03218070650f01c101e0e50f03018030250f01e14030250f0120c040450f80e0c040450f82814040450f81610040450f816081a0e5108080462100808341ca2103c180a04a2101810321c02020d070140ac420f871888241031102818080251103a1c040251101208040208860140a4440582018094440a86074394460d07014094460301188c04020986288c0b0a0281288c0f0c0d0705031c460201188c1b0e3120361c62404c300404a24),(32,0x3a18050250b0240c050250b8280c050250b81a08050250b84a2061705c280a04a1705c283e1c030270b81808040250c01c081f0e50c00e0461805c301004a18044203c1c060270c00e0461902008c32070301809432038118640d06038128641d1030c80e04619020182c18050270c84e2461a01c10c340f081868160e01822868050430d00c0861a050380808a1a054300a08a1c064380a081e0e70e0462061c044301c14140c028248701a0e0182050300a0921c),(32,0x2a100602508038180302148838400a04110701409c201006040194220582014094220c050140942216080080942207030100942202811844050230900a04612048205220a12024100a04a1208038562003027090421c04025090421805025098461c1b0c0804384c250e0e8604021c26018108c38341808069098421c030250981e0c030250a03614030250a0522061400808c2805820100942a0b840080942a120701008421c050290a84e201a0814883858140603012858060230b04e20616074300a04a16),(32,0x50201009414188918282b10048208c39c1401811828050230580a0460b01408441ca0b0ac400c04260e0281482c110603012830260e100606829c1812070140941817091830281002012830230e02812830230e01810a041c1805020100941a02811834050230684e20020250681208040250680a0460e02c100c04a0e088380804a0e09c400e0828100302483804023070381406025078562060f09840140829107078080460f084380804a0f078300804a10090385220a10),(32,0x9848c040282080400804e0201408c061489180c09060201280c0d080201280c1f100281080400805203080400a08a040a848c080202098494080403010114080d8701411408108800c11408140806c304c20e060b848c0c01811818030213882818150a018128180e060181281c2d1204020b849c0e120800c083e1c130a903822100302503814080402504060246080a4401208220e030248200d0602012820100602812824050230486224609010085420a09020100804a09028100804a0a),(32,0x1706028127f80f04030127f81606030127f830120f850c44810091fe03c180a049fe01c08bfe088201c093fe04010c0493fe040117fc0f04178901409bfe04820a4400e04dff02008c001086020094001a8a18000902300020080a0250004a20060250005624210e06820b0484a21600050201004a000b4481c08a010a040c020c050200940204011804221002010a849c02170a1804291230080a0460102c180a04a01078382a14a02070385024a0203c200a04a02070380a04a02),(32,0x10082610030137dc06022fc0862c5f801808bf01e0a17e03512028127e00b06028127e005022fc0481c05044fc86c242d104fc876285f90a840642404046fc80a085f90cc4802082d10018247e41e0a020127ec2d0e030127ec3410020127ec06022fd8602004021c0937ec1908028127f0230a028127f01b08028127f0220a028127f00b04030127f02e10020127f01306028127f41d08028127f41506028127f41c08028127f41608030127f4040219090a43828111fd034100a049fe),(32,0x1e12028127b82a142f783e2418100a0737bc0806138a27bc05060f8900809bde138a00c193de008117bc0606018227c02212020227c02d142f905a285f200808be4138a008093e4010117c82f14018127cc0504148a27cc2412010127cc32142fa0221001024fa04e2402024fa01e0c04024fa8682802024fa80e0803024fa8140803024fb0220c03024fb0140803024fb006042c120b850bc480a055f601808bee0682018093ee030109c400604df70b0480c049f7048200c049f7),(32,0x140a00810b0500a051e807c380a049e8048200a049e9030100a049e90b858bd2020117a40a04020127a4190c02010a0500a051e90301850289ea01808bd4158b038213d4028117a8140a01010985002051ea0382008049ea02010bd6088402818422406048f58522c5eb0905004089eb024180a089eb01c08bda1008020093da150a17b40e04040127b42112030127b40302108901c09bda040117b80602148a27b831162f70542821124f701c1005024f70161005024f700a045ee),(32,0x1c1402022778100c128b27780606018227780a06018127801f120181278023140282090503e240e0aaf0004045e00181004049e100c08bc2140a00c093c201810a0593c41209034293c4158b178802022f10622c5e300808bc6120a008093c6068400c093c8188b00c08662cde40a85006042c1402014790150a0282279409060282279431162f285c285e50704006089e50582006049e703c1806049e700c08bce0c0600c08482004028f38240c05024f40160806024f40602c5e8),(32,0x5e2c06024ec0180806024ec00c042412100837601708030127640b040301276410060301276431182ec80a045d901408bb2128a09c58100829168ec8200c26144ed008045da0241008049da0a85802049da0905008049da090500a049db0ac60bb60201176c1f120201276c24140201276c0f08020127700a040301277025162ee0342005024ee00a045dc028184c2c9dd0b060bba128b177403022ee8281c03024ee83a2803024ee808085de),(32,0x331606020c0506e2c0302ae880e045d20541810049d20f860ba40381174834160201274806022e900c045d20d4580c049d20f068ba60281174c0c040281274c2e140502274c2e140201274c2f140201274c0b040201274c35182ea00c045d40b4500c049d40b8500c049d401808ba80804020193aa0403175427120e0708c4016111d50c060baa03031754130a030327542a160303275413060381276018080381276007022ec066305d8),(32,0x40180a049cb08c380a049cb03c180a049cb054200a049cb01c08b98038117300a041d8c27301d0c1c8c04c29b9804820180939807830180939805820d45939a038117343c182e68682c5cd0b8580a049cd0080870309cd0201008049cd0ec60b9c148a0100939c158a0883939c1a0b17380302150a0281856280202ae706c2c5cf01410b9e178a0141139e1a0b0141139e040117441c080301274408022e8864281e0e4e88682808024e8810045d1),(32,0x762c05024e30160838164e300e083a160101371803022e3008045c701408b8e15070140938e200b094307c2c07028e38702808024e40a2345c812460b90230c010093901206014093901b8a01409390220c014093901307014093900d84014093920602014093920f0501809392208c01809392230c018093921006050207c2c06028e482a0c06024e500c045ca050180c049ca05c200c049ca0d4500c049ca058200c049ca044187c2c06026e501c0806024e5886345cb034100a049cb),(32,0x20116fc3416028126fc06041b0b00c09b7e1a0b0100937e07840e4580a04dc0128680a049c00e4580a049c00d4580a049c00d8580a049c0104600a049c1030180a049c112468b821c8b010093820e07010093821b0b01009382218c01411384030217080e0803022708170c018210460782c4218ae10722c05044e1094345c40241008049c404c2008049c4120682010461a6e200e0803024e201a0c03024e2008045c5038180c049c500c08863004026e28120805024e28140805024e3090305c6),(32,0xa04028126dc1106028126e006022dc0120804024dc070345b80201008049b80100864309b802c1008049b901008b721c8d16e403022dc8623003024dc80c045ba0e468b74170b014093740c870140937406840b4593760985018193761d8d028213761d8d16ec2e16038326ec130c06040c460060c2c16020366ec07022df096345be030100e049be108600a049be01808b7c06830180937c030116f8160a030126fc4a1a2df886305bf),(32,0x1d0c020093641387020093640903020093641d8d080307a34db20b4487c341c0c6d900e045b20cc600e049b20fc68b66030116cc38182d983c183d1a4d98120805024d98522c05024d9870342916010136cc3218020126cc431c2da04c283d1a4da006045b40ac583a1c2d160f0746d00704178b00809b68048200c0936a1e8d00c0936a0b8500c0936a018116d405022db0261003024db0261004024db06c3004024db0180805024db81e0c05024db874345b7038180a049b7),(32,0x6022d609a385ac0ec580c049ac0f4603414471a6d600a045ac09c300e049ad08030762c04026d689a385ad054200c049ad010088a349ad10c68803005026d687a2c05024d70803005024d703e1405024d708c345ae0381808049ae0542008049ae0dc5008049af0883008049af0642008049af0241008049af0401808049af0c84808049b00742808049b00501808049b001008b600582010093601688014093620c0401409362078201c093621d0d010087a3405028d880c045b1),(32,0x181169403022d30a0385a603c1806049a61246806043b1800814698511c2d38461806024d38160806024d3888300202250d00c0a34e028116a03d16280e26a04418098412c69b50228c010093500e0501009350020111469350280e16a40e06018126a44016018126a41708018126a4441a048211c683014461aad4814080502250d36a83c14028126a81306028126a80502208c26a80e04038126ac0702238d26ac0402208c00c09b5618080f0580c04dab034100e049ab120680a049ab0a0380e049ac108600a049ac),(32,0x4f1c2d00321006024d004e2006024d00421c06024d00341406024d00843406024d001a0806024d081a0806024d08240c07024d08401c07024d0834184a1c4d082610481c4d087e3405024d080c045a201808b44250e16880a0402812688180c02812688200e028126880e060281268c511e2d1892385a301008b460905118713460d0600c09346040201009348020116904a1c2d202c14421a0181369007040181269403022d289c385a5),(32,0x268e16680602238e2668481c060212471b340c85014093340301166c06022cd8702806024cd8281006024cd8943859b04c200c04441a0381466c4b1c2ce07c300c064ce0a03c59c0c4488e3899c034180c0899c11c707e3499c03018843403041f8d46703f1a0282267032120301267806022cf0903459e01808b3c03011678421a0301267831120481267c2b100481267c3d18270e267c230c0401267c4b1c220d01009b3e260e0ec608a34d9f114680c0499f054180e049a0),(32,0x1808b2608830180932803011650541e2ca00a0459401c1098389940cc58582836160281465037180181108681c11194028100a0499514878b2a268e0502932a1d8c11c700604d950c050060499513070060499601008b2c0804130700804d960b0480804996058200a0499703c180a0499713070b2e1d0b0100932e13880100932e020116601006020126600904250e26603514250e00c09b30110700c09330250e104602c14d9902c100804999030189438999078300804999070280e0499a),(32,0x1d8d01010843802028c60160c02024c68040458d108700404451c018146340804200d2638421a010126383d1a01012638080401012638240e0281263c0f060281263c05022c78140805024c802c1005024c809a3c05024c803c1805024c801208431c4c808a3804024c80080459104018080499114478b220c0500c093220382010093222a8f16480b04020126481408028126484b1c030126480202210d01009b24068201809326030112471326210d018093260703018089038d930e8600c04993),(32,0x140c03024c181c1003024c1806045830ec78b08030200c09308050300c09308190e00c093081f0f0d87130a01010e07930a03020080930a1a8e0080930a1b8e0c0680a043f1e8c300604351c170d0080a30c1b8e0100930c06030100930e200f161c3e1e01810e071b0e188d00c0930e0181161c070401812620401e2c405a3002024c40703802024c4006045890a85806049890e070060498904830060898a10878b14130a00811314198d008113140704008093181188124781610d8c),(32,0x3c1e018125ec190a020125f00b041b8e25f00e06020125f02212020125f00a04020125f41408030125f406022be81208371e0d0735f41d10028125f405022bf0764057e0c870160c97e03418060497e0d078afc0b8700c092fc1c9015fc0904010125fc321e01810d079afe09860b8700604d7f01808b0003011600321e01010cc78060518001408b0011090d879302198f0101130202021604341e020226042f1e020226042b1c020226043a1e2c18743c583),(32,0x784010092e60482010092e8020115d042202ba0060457402818080497401008aea1d8f010092ea1f1009c508240d750e878060497501410060497510480aec05840f0792ec1e0f004092ec008115d8221000810ec780e0d1770e07002049770803806049780f87802043f1e018145e004022bc8763805024bc8381805024bc86e3802021f8f0140a2f20b04014092f4221015e8391c020125e8391c10870f879af40b0500c08763cd7a00c08af40803010092f606830e4700404d7b04820060497b),(32,0x4c1c07024b701a0807024b708a3c56e12c80adc028115b8411e028125b81708028125bc1b0a028125bc1e0c028125bc05022b7890403a1c028135bc431e028125bc1106028125c01508028125c0180a028125c04720088425c0170a020125c0411e020125c00b04028125c40f06028125c41208208f25c412081a8d25c43e1e020125c40f06020125c805022b90120803024b901a0c04024b901a0c3f1e020135c80a04028125cc05022b988640573020100804973),(32,0x12480080896513480ace0884014112ce0282159c4b200102259c0506238f01011ace020115a404022b48160804024b489840170a4b48100803024b488e3c05024b509e4005024b500c0456a010088c3c06026b500c0456b030100c0496b12478ad62510014092d6218f014092d62590014092d60603118780a04d6b14888ad8028115b04920018125b0431e1f0e01811ad8078300c092d8048200c092d8030115b44b202b68160805024b680a0456d),(32,0x46200281257c190c0301257c0b040301257c1c0c0301257c190a0301258010060301258006022b009c44560048280c04960010088e4026166b002a1405024b00241005024b08120805024b089a4456111c801c1096102c200604401e060445840f08018125840c06018125880302221025880706231004028823d16202c180404962020100404963124805e3096302010040496301408ac8050312c812c8028115904c2002822594170c028225940b08028225944f222b280808565),(32,0x281155c09040181255c40200201255c41200201255c140a0281256005022ac086445580e4780804958024100804958058300804959038200a0495910888ab21c90010092b202011564110a1e90256845222ad0100c04044ad0522c04044ad0764004044ad0964455c028180a0495c00c08884095c09048080495c0582808044320028145700e06028225744b222ae80808341c4ae83e2005044ae8221005044ae8301841200282357408022af8a24455f),(32,0x260f018092a42a91154806022a90160852224a902c1005024a90662c4d20010135481c0a0201254816080301254c19080381254c50220181254c10060301254c17080301254c1908038125505122150925500f062510255050222aa0220c04024aa0120804024aa0200c04024aa0160804024aa8220c04024aa8180804024aa8080455502c10080495501808aac0602018092ac0381155849220281255806022ab0361806024ab884400a044ab89448557),(32,0x6018100494d07c280c0494d18090a9a128601c0929a2a9001c0929a2e120100929a28900180929a299001c08aa4006028a68301007024a701e0807024a70be4854e074280c0494e088300c0494e0b4400c0494e0d048100494e01408923c06026a70200c07024a780e0454f05820100494f06c28100494f09838100494f1288008044f226a78a64407024a78562007024a78100855012880ac4495012c800a08950034180c08950048200c08950074300c089500e8680c0895008c380c08950),(32,0xc24005024a380c045481a888a90329101408d044d4802810b43c4e1a6a40220c04024a40301004024a40280c05024a48c44005024a48280c06024a48180867224a48260c05024a48782406024a501c0806024a502e0c06024a50ce4854a03410bc4001026a501a0806024a505c1c06024a586a2006024a580e0454b040100e0494b17088080494b17c88682494b01808a96138601c092981707020092980481153060222a60100454c154800a0494c158800e0494c),(32,0x2d90030292800b0601c092800281160809e3c29148a00662c06024a000c04540034280c0494001c20a82319215045d220c0725040e0a038425042c14038425045622020415c88061114101820a820a8301c0928a3a12151406022a284a1806024a280c04545090300c0469220a04451461200301251406022a301a0806024a30d84454607828ca442a0e351145185f20020125181d0a0281251805022a30e24854701808a8e08830180928e341100c08d244d4705c200a04947),(32,0xc048150849d8ca4853b15480080493b1488008045b2269d80a0453c1a490a78188a01009278028114f006022f1101408aa400302a9e0da4853d1a4900a0493d0b0480a0493d04c181e08612269e8b240060249e80804552049e8aa400502281034f41d0e030124f82610030124f86924108824f85520038124f8080229f02a0c6122018134f81004038124fc160c038124fc1f0e040124fc3d18048124fc1004048124fc4d1e2c1001809a7e0181184884220622289f8b040070249f81004540038280c04940),(32,0x261204c292660a0500c09266018114cc0a04028124d01008010124d010082a1224d04b22020124d00d06020124d40804020124d4040229a8aa4853501810060493502010060493600c08a6c2b9214d8020229b0080453716490a6e28110100926e2810010112700603010112702d9214e05924018224e052220202138800609138158800c0493a01c08a74321214e8060229d0b044060249d01808060249d80c0453b0e0580c0493b),(32,0x1a8c0140925805820140925807830140925828920140925825110140925812081308925a178b0140925a028114b40904028124b45024008113c90160c3f2029120a458a64a12d12888080492d1308888403e1e188d44b82914020124b85524010115091a5c018114b84922018124b85b24297848240402497886402d182c120040a25e018114bc0b06018124c05322068424c01f10010124c05322010124c00704010124c41c0e010124c40b06010124c4040229903218040249901008040249902c1405024998a648533),(32,0xf870060492503418a04892512888040492500808a4a1d0d00c0924c220f04c28a248060489309644040249300a045270d8600a0492701408a4e04820140924e0c050140924e249003418904031168940aa4c5280c058060492813090060492800c08a50090400c09250160a14091252048200809252249200809252070300809252030114a85024020124a80b04028124a83014028124ac3b1a028124ac532429582a10050249589c48050249580a0452b0a8480a0492c),(32,0x502249100809a38040214740d06030224741a0c038224745226018224740b06030224744b240302247411060301247c13080301247c060228f8ae5051f048200c0491f01008a04c91f128900a0491f028100c04920030180804920154a0a40281314800b0601812480271601812480070401812484030229080e0803024908462803024908060452214498a44018114881f1224920040894480302a910a44c52311488060892311c8808089231209028184724000212c900409923),(32,0x5c300c0891503c200c08915110900608915134988a4891511490080891501008a2e15090100922e08040100922e04020100922e2713124900804d1714c98a30128800c09230058300c0923001811460472401812460210e0281246407042813246452260a8624641308018124641c0c0181246808042d1424681b0c018124680f0601812468180a0201246c56260281246c170a0281246c0b040281246c0e0602812470130802812470592828e00a0451c044200a0491c),(32,0x201004024860a8504020188d343405022868a65050d020109c4c02026868160c04024868180c47244870080450e148a0a1c2693143806040181243807040201243c4d26221100809a1e2693143c020228782414020248800404482448809a4c020248801e1003024888904801024888040451108848040491202c18060491212498160c4826018144481f100181244c170c0181244c07040181244c49260181244c1b0e01812450130a01812450030228a00804514),(32,0x301141c4e24188a15099a0e0281141c0a040281241c5b2828404418050248404418050248409e4c53280d8512c90321550814098080490801008a100602014092120e05018092120e05018092120f860180921228930180921209830180921403011428542628502a10050248502a1005024850301405024850361805024850180805024858aa5050b03c18080490b03c18080490b048200804492468582a14040248580c0450c02810aa5090c028109c4c90c03418080490c),(32,0x8e2c08024818ce50503058180e04903114580e045c2468183810070248183c10080248201004504198a0a082e13010092081f0a01809208070201c092081e8a01408ba4c07028820280c070248201e08080248282a0c06024828c4505050dc480c049050dc480c0490501808a0a030114140c04030124140e040301241806022830602006024830602006024830b45006024830aa4c070248300a0456260381341807022838b8505070a4380c049070a4380c04907),(32,0x1b4a004048fb0241008048fb0281808048fc0d45008048fc010089f83594030291f8020117c900604cfc014109fa1809014111fa351413f40a08020223f46426020217c919fa0a04018111fe369413fc2a0e028223fc050427f8802c050447f82c0c05024808aa34050248081a0805024808481405024808c648050248087424050248082008070248109e30070248100e04502078200e049020942810049020d040ce4c060268102208080248184a14060248181004503),(32,0x331301808da50cf5030100c048f5018089ec030113d86d28050223d81106038123d80502329323d86226018123d8050227b0e2504f71b4a03c18642667b82810050247b8cc4c0804339333dc0904020123dc6626020123dc752a27c0de504f80381808048f801008d6508f81949808048f81d4a89f2379413e40904020123e46526020123e41208020123e40f06020123e86726020123e8040227d0da500f0a47d01a0c030247d01408050247d80a044fb),(32,0x98301c091e0048113c46426038123c4772a2788de504f1018089e20c84018091e21909018091e20582018091e20702018091e4359401c091e43093014091e43a9505c20ec54cf2048180e048f20ac40b0486b2810861b0a29e40201190980c04cf201c089e6369414c88e050cf3090300c048f3018089e6361401808c64ccf302810d0508f318c980c048f3048180c048f41d4a89e80e85014091e8371401c111e8080302810b448351a87a006044f40401806048f402c1008048f505c200a048f5),(32,0x12044ed1d0a06a1c8ed0d43810048ed0d83810048ed1bca010048ed0441010048ed1b8a010048ed020089da1586020091da389413b8712827705818080247705a18080247703c100802477010044ee0381010048ee1849810048ee0882810048ee0401012048ef1e0a89de11851d8a91de12051b4a11de0a83018091de361400c091de028113bc5f26028118ca19de0c84014091de3113014091e0030113c00e04038123c06c28038123c061260101180980e050f0),(32,0x8528020123a0050227403c1405024740e04006024748a62c06024748f84c3e103f1333a4300c030123a47e26030123a418083d130742102500602a7481c0806024750d23c852a47509828050247509a28050247505214060247508a24060247500c044ea01c089d6230901c091d6238901c091d6080201c091d6110401c091d61f08024091d63c9401c091d60902020091d83e9513b03e10040123b03f10040123b008022760340c0802476010044ec0441010048ec0d03810048ec),(32,0x319301008dc50030286f0fe584df1e8a80c048df1e0a80804752a66f8883c050246f83424050246f8c448050447000a084e01e0a89c00786010111c01f0e1a0980808ce005040e050080837140ac629c0359200c111c4401513880a080182238803042710ce40060447201c10060447200c084e41d498fe5043163c13018129c83a93018111c83f1301c111cc2009020111cc300e018110e543b1287300e084e61fca0541c81286730180c060447304a1c060447311c544e81d8880a048e8164600a048e80dc380c048e8),(32,0x883010091ae0482144a11ae0181138a11ae0201135c1206028123600c04030123605e2a2112184a99b02f1504820be54cd8150a00804532802814360672a26c81808060246c8b050030246c80a044d914ca004045928030243640d0602012364130a02812368110a02812368050226d0ce54060446d01008040246d0c8504db034200a048db02c20c2508db1a0a8b4508db00c089b62c93030211b836951370070600812370622800812370050400812374010226e806044de),(32,0x1808050246904e1c05024690ba583e1a2f96334805022690240c05024690240c050246980c044d308430b4548d303410b0548d3148a80c048d3030100c048d3030100c048d40a8380c048d413ca00c048d413ca01a084d2866a0ae54050246a0ae5416082a953350050226a00a044d508c300a048d5018089aa080301c091aa2c1505020aa54cd5158a89a50060266a8ba544d6074280a048d6040180c048d6164a872408d6138a006048d60201008048d60241008048d605c2008048d7),(32,0xa05006045f2a6648d2584ca188a8994301500c09194120900c09194088500c09194301500c09196018116ca00804ccb0804008048cb0342008048cb010109982e14010111981489010111980d870101119804030101119832161338381601812338240e01812338160a0181233803022670682803022e95333c200c2d95233c12082c9500c0999e2e1500c0919e180900c091a0040200c091a00a0400c091a00d8500c091a01608010091a20201134410062e1503c18ae550d105c2008048d1),(32,0x14089821009014091822b9501408a0503d2286081808050246101e0c05024610261006024610c258040246103420050246101a0c050246100c044c30241008048c3188b09860603010091860a0701009186038201008a050cc301008988311613100704018123100f0c0201231002022d150c4799883196131403022628b85403024628141403024628101003064630c4584c6174a80a0c8c601820a65007082b9400c1a98c02011324672c264808044c905c300a048c9),(32,0x1a10030245d0b2584ba08c40ac588ba0181806048ba0241808088bb164b09760f87010111760102148a80808cbb0542008048bd0100897a2f9612f41a0a018122f4391c2b1502410ae540302a5e8200c040245f0c4584be0582008048be15ca808048be01008aa548be02c1008048bf18cb097e08830100917e160b0100917e2a1502c10b454cbf01808980329613000c04030123002714030123000602281423001306030123041b0a03812304692e2608c6584c1),(32,0x174b036185e2c6598883c05024598ba5805024598140c050245987434572a45a0a648040445a0582c040445a07c38040445a008084b401010968271001408b654cb609c48c2588b60e46008048b6180b0160c8b6164a806048b60783808048b7120780a048b70d0580a048b7168a80a048b7034100c048b8064300c048b801808970210e16cb1170170a01409170088501409170058201409172030112e4120a020122e45a2c25c85024040245c81610040245c80a044ba),(32,0x682831131d0b195e3c1712bc1d08038122bc772e2578a644712c45783810050245780a044af020100a048af024100a048af124780a048b0054180c048b00581810048b01b8b00c048b000808d8588b000c08ce5406026580863806024588ce54060245881c0806024588c45006024588a444060245881a0806024588c854060245887834070245908e3c070245900e044b217ca006048b212c800c048b2018089640884018091642d9301c091661a0c01c091661f8e01008ba58cb3),(32,0x1cca80e048aa03010f25815063c1642a81506030122a87e2c2558fe5c050245581e0806024558f4580a04389532ac0f04038122ac230a3514010099560702018091560b0301c091581b0701c09158040112b065260d841e4b195838151a4a00e04cac01c08958038112b06a2807021e8b195a0702200b915a17060200915a0b830200915a34141f0b915a30931dcb115a339401808dc54cad190a00c048ad0982810048ae1ecb895c2e120200915c12850200915c07020200915c301304418e858cae0481810048ae),(32,0x80600c08dc54ca21c4a816148a3200b8301c8a302020060c8a303028f258030638150d05a94604820100914c42971298040225304a1802023e9502410f854220cc53008044a70100894e110501c0914e3f9601c0914e39921eca8ec4c611e8540f254060245410c5c4a8018089503f9605018fc58ca81e0a80a048a8068200a048a801408950040112a47f2c2548ea54050245480e044a9050180e048a91e8b00e048a9218b8954030112a806022550e654060245500c044aa),(32,0xf0801811134359604828d258060484d01808060244e0fe5c49c03c180a0489c070380a0489c058300a0489c05c300a0489c028100a0489c0140893a04821dcb113a0b060100913a08050100913a08850100913a020112747e3024f02214040244f01610040244f01810040244f0e85804023a960342a13c3c9709c5913e060400c0913e030300c0913e038300c0913e0c0900c0913e04030101114001021dcb914001821280141001822280802e251006044a21e0b006048a2),(32,0x2c1601008ae5805028498dc6049401410928319710890c85c412484a01c10040444a0c65c592c44a0140c5b2c279500c12128028112586f2e24b01208040244b06830050244b0bc540b0444b8220c6e2e44b8e25c4970100892e0201125c2e160201225c622c0201225c050224c0cc58060244c0e65c040244c05228050244c0cc58050244c00a044991c8b8140c8991d0b893211090100913211890100913235160100913231950e478ca542b1a84d0ec5c49a074400c0889a),(32,0x2010080488902c18080488908058aa5804026448ac58522a068532285b302450060448a01810060488a04840060488a15cb89162a97008091160101122c0e0e0101222c2b1a01022230562e0506154b83c2d08c02c30020888c0a058060488e02420060488e084480a0c88f150b891e120a150b80a0cc8f0141891e028112480c04028122481b0c03012248612e0201224805022490b05805024490cc5c493018089262915034211260a05014091262e1705028c25cc93),(32,0x9c380c04884104800c048841acc090a03011214280e03812214622e0281221406022428401806024428743c060244282a0c07024430d060486188b81a08612e6430401805024430ae58050244303214050244306638050244300c04487034100c0488706828100488715cb0100488704c20bc5c050264385a34070244381a0807024440c860488018089102b96024111100703014091100884014091102615114a0b65c48282d17522025180201222005022448b85c489),(32,0x1c0c08fe3698034110fe2790014090fe1487014090fe0682014090fe2e95014090fe0682014090fe37181200491e03812200230c0381220007022400ae50070244000e045a2c44002810070444083614070444081a0c070444088238652e4408361406044408aa54060444089e4c06044408b25810082e97158b0702c582cc408180805024418260c050244180a04483050180c048830b8400c04883120880c0488301808908068201809108331810c80d460c840b8400a04884034100c04884),(32,0x782014090f4028111e8050223d0ec6047a034100a0487a01408d854030263d0120447b1b4b80e0487b1dcc08f6341401c090f6038111ec6a2e038121ec1306038121f019083b9821f00c04030121f03d14030121f0753023e0c04c050243e0ce58050243e04014050243e01608050243e80a0447d0d8480c0487d1689008046e2e321641f4050223e834100502309631f4050223f0ca58050243f0aa44050243f05e20050243f0c8585d2a030131f814060301188b0080507e),(32,0x7f2e018121c80c06018121cc883023990c600202429831cc822e010121cc0804018121d0873023a1005c03023f960080a0e80984010090ea020111d40c06020121d41b0c020121d4040223b01c0c040243b1026047601c100604876058280604876208c08ee048200c090ee018111dc12083d9700c098ee0883010090f0028111e0782c030121e01206030121e01606030121e40c04030121e40c04030121e47d3223c80a0447904c180a0487902c100a04879),(32,0xee5c040243610c6017084368080446d028100a0486d068280a0486d00808f45c06026368e8586e2a331320cc08a3946e214c01c0883306370fc5c060243700804722c36151909a0dc0a04014090dc3e98024110660c6e02c10080486e030100c0486f1ecb81e0c742c63790a607d2e43781c0c060243780c0446f20cc01c0c870238c88e0028111c087303d1721c082300d07210c18e0038200c090e03d1700c090e0018111c48730238806047a2e4388f85c0302438912604721dcb006048721f8b80604872),(32,0x802020090ce3314020090ce0401119c792e0401219c1c0a040121a0210c040121a0270e040121a03714040121a08832150822cc98d0038111a05d26038121a07d300f861f8c0c2507c30269161a00c04030121a01308030121a4180a030121a41e0c030121a42e12030121a47f300503208c18d22a92014090060c69014088d20603014110d40884014110d40b85018110d41388018110d42791018110d43b97018110d4030111b00b04030121b08130230e20cc18d80803014090d81006014090d8240f204c01a0cc6c),(32,0x210c0bc40833063101a08060243102e107a2e02011f8c20c44398118c060223184a1406024318260c06024318f45c060243180c04463220c03410864238c88c84198014090e60c64078200a04864030100a04864088280a048641dcb80a04864238c88ca43981194180603012194060223283810732c01813194050223286e2405024330320c08024330de5408024330220808024330e658371441180ac4108614661f4b80e048660c440120486710458120486720cc0501c863063381004467),(32,0x872e038121781a0803812178260c038121783a12038121781b0803812178852e03812178070222f0100445f210b8100485f048191c6485f078280e04863062f86420070242f8260c87302e0f1fcba0be4117018090be3d16018090be0d8401c090c047191180060223002c1003024118040190a614600a8380a04860068200a048601e0b00a0486004819086086104c180c048611f4b80804861090310a6005026308280c060243083c14060243091c6446204818fc5c862030100a048620ac300a04862),(32,0xe06020121609a32128721604818020121608b2e01012160030222c01208030242c9225c040242c8862c040242c92460040242c80a0445a264c88b40c84010090b41f0a010090b44918010090b41687014090b64b99116c14060281216c39120281240c18b60d84014092260020282d80a0445c09c300a0485c120580a0485c038100a0485c0cc400a0485c054180a0485c258c88ba1085018090ba210a01c090ba040111742d0e4698010090e5d05d03c110e5c050262e9286445e),(32,0x3f190141109c409911387d3208871e8c989c39980141109c38980141109c0582018090a00906018090a0489a11408a32228008044501e8c00804850054380804851010088a20585010090a245191144030222882018040642911c6845201820060c852200c0060c85225cc88aa0583008090aa01011154531e0181234c0040505502010080485624cc80404943262b01008030242b09e38030242b1366445700c088ae0201115c4b1a0101244c00805057),(32,0x30200c0908c040200c0908e39190743908e0101111c0202223808044481c8c8040473326240ce60030236980140a0903c991124672e030221247132018221241c0e3a991a8c18920583010110923698010110921107014090960602014090960682018090960301112c73300301212c0d04030121301c0c03012130060222601608060242600c0444c1e4c862387c326260e660050242600c0444d05428dc5c84d1f8c889a020111347b3220911e4c989a01811ccc00804c4d),(32,0x24200408553061e8040843d04430040883d01810b86483f174c804045e322c1814cb88c4983f03820040483f040280404840180c8060484002c180604840034200804841184c80c0862326208060444101c1006048411a8d0884040300c09084309903c20c4640a0882100604442184c8120c84301010b66084302c18080884318cc808088431a4c832188451acc822106f326228c460050242280c044451a4c80c0484509c40e464846038180a048460a850d8648460100888c30980100908c371906030d664c46),(32,0xe4684381acc80604643061c07638050241c064346b32028130e01406030120e46630030120e40d04030120e46b32030120e4351a030120e42a14030120e41306030120e80d04030120e81d0e030120e8060221d02a14060241d05c30060241d04624060241d01808060241d80c0443b058300c0483b188d0876070401409076138b014090760e0801409076028110f0613421e01e14050241e0100c050241e042285a32010130f0160e020120f0603421e8b66443d),(32,0x261005024190200c05024198f86859264198140873324198722803023c1a30cc0302381920cc0d06391900c098660502010090681a89010090683698014090682591014090680a030140906a028110d43010028120d4743209031d4c86e2d0351b8c00a04835114800a04835038100c048361c8d008048360a8380c048361b4c00c04836120800c048360fc780c04836070200e0483701c0886e038110dc230c3a1a20dc0b04329715ca986e208f01408da64c370e0700a04837068200a04838050180c04838),(32,0x2110020120ac77342158dc60040241581a0805024160f66842c070380a0482c1c0c80a046e326160dc64050241601408050241680e0442d1e4d085a0b061ccc905a381900c08e264c2d08040080482d0100885c09050100905c268f0100905c3a9a10b81b0e018120b8793421781a10020241789038020241782e187032010130bc0a06020220c0451a020220c06c30391903c20e6640604a1802e1006024190fa6843201408e864832100580c04832028100c0483203818e464832),(32,0x2910020120940f06020120943f1c0281209412060281209883342130481c05024130140805024130200c0502413072340502413018080502413902684270783008048270100884e05020100904e198c0100904e030110a0190a030120a07e340b0520a0050221405c2c05024140381405024148160806024148fa6842904820f6688291d0c808048290a05002047030020140a41608020120a82612020120a804022150100874324150060442a04418060482b),(32,0x1008838020110741c100201207420123a9a207445200201207475340201207471323518190b983c0b870100903c3d1a0100903c200f0100903c28141bcc80804c1e1f4d083e09060101103e38190081103e1d8e0101103e03830101103e04820100904206841ecc9042421a00c090421b0c0100904201011e4c80804c21010090c688220683008048221c8c0401c7b326110622c03024110904403024110fc6484343c980fc7a0460a8501411046168a00c110a68010481188840040441182e10040241290a68425),(32,0x492600011b8d01c10713400816050482402012054170c02012054703400011c8d008050150fc8008048161ccd082c219100c0902c090500c0902c018110583a1e01811b8c982e1f9000c0902e07040100902e35190100902e1b0e014090301d8f1b4d0a44c70342a941bcd08a45c181c0d0080481802418080481804c28080481804c2808088190c0680808673260c8de680404371a3064040420c81c10040440c81c0c040240d8562c040240d80804743440d8e8680d063a9a0100a036048201009036048201009038130a014090383b1a00c08ea68c1c12888080481c),(32,0x44340001200c463400012010483400012014000220309a68000240389e68000240400c18000240480a1400024050081000024058060c02042e9a0000a0182c990000901a0b870080901c0001194d0ba6402028070d26802024078281803024078060469340081303c6d340302204002022080201402024080c26402024080da68030240881a1003024088c664030240881a1003024090dc6803024090120c03024090cc6403024090120c6e344098e068150c40980a08010240989650010240980604414),(3,0x2080002400000044010f8d00004802)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,16007,120154987879589339378069162⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 16007 120154987879589339378069162 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 16007 ≤ n) (hu : n ≤ 120154987879589339378069162) (hr : n%9=5) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 39623*2^1977+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p39623_1977
end A069869P39623_1977

namespace A069869P50811_300
open A069869Coverage A069869Replay
private def P : ℕ := 103503834993531572529385993873768913741186160550559886831072932372145468222274901377884604071937
private def cmds : List (ℕ × ℕ) := [(32,0x20600820000987c000110fc02060082000098800082000090820082000090840082000090860082000090880001111401040001211800022238020800024240020800024248000444a00410000484b0000889800820000909a00011138000222780208000242800004451000088a40001114c000222a00004455000088ac0001115c000222c00004459000088b40002116c000222e8000845e),(32,0x814000240d80814000240e0000441d01028000481e0000883e02050000904000011084030800012088030a0001208c01040001209000022128041000044130020800024140000442900c20000482a00c20000482b00c20000482c0000885a01040000905c0104004180004c2f00010860010400009064000210cc0308000120d40308000120d80206000120dc0104000120e0000221c80610000241d0000443b00818000483c00818000483d),(24,0x44000103000048010000880401860000900600011010030c00022014040c0002201c050c00012024040a0001202803080001202c020600012030010400012034000220700818030a0001303c030a00022040010400012048000220980814000240a00814000240a80814000240b00610000240b8040c000240c00208000240c8000441a)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,772,1668904⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 772 1668904 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 772 ≤ n) (hu : n ≤ 1668904) (hr : n%9=7) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 50811*2^300+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p50811_300
end A069869P50811_300

namespace A069869P3_3189
open A069869Coverage A069869Replay
private def P : ℕ := 2895859100072115225079433261481391611790123070252598382204490786364756739883717470834417747521405854149356803764401311175246046959297437415387977394433826680999993802043605821407798430168869297194531720405007852413977800705558782715548329899008409908216847074045074046959259518926848077826928424417466758329546912845640870584033868003834803781095745659805744703273412124220351940422975910832094070053203800160643145348366282909016331059521609877114511916011235587148188614656173104528770906181759823297951479741707463373832283989708673142475525754959022839231234313655079099823642995525768362053660889265290000333636164241229223486955011948193935996104955172473789016953850233036226033264501056650103327962840743848937809274425294632234541224820424774335391425569253095021381205746327110057231397351169510558051067423441864012417826209033821587332098870718229583254325540255685220611862196164023316699096362578538928251290974981392350854216878045578071780622337
private def cmds : List (ℕ × ℕ) := [(32,0x60801025d5002047ab008100204bab00818f5800011eb000043d680004020400813ebc02043d8000047b000008f62010200008060801029d9002047b300408f6600811ed001023da002047b500408f6a00841ed801083db002047ba00408f7400811eec01023dd802047bc00408f7800811ef401023de802047be00408f7c01021efc00023df800047c0),(32,0x4080c10b97010200204b9701c280204b98010200204b9802028f320082010200008f9900408f3603840040973604040040973803040040973802020040973a00811e7402023cf0080c000203043e78030400812e7c050800812e7c01023d0002047a001420f420183000097420183000097440001008100204fa301018f4800011e900406010200c1802080002bd2800047a600c100204ba700408080cba700c100204ba800410080cba800c100204ba900c100204baa),(32,0x48600008141801029be0141801025be80a1001025be8141877e00c180004b7e008100e1401027bf80204780014200204b80024300204b8100c180204b81020300810b82004100c1400027c100c1401025c180c1878400c180208b8400408f0c00811e18050c3c38061400025c380008788010280004b8a010280004b8b00008f1802050000971a02050000971c01030000971e00820000972000011e44040a00012e48050a01040001006100104bc98060c01045ca80208795),(32,0x1023b48161801025b48181c76a00408ed40182004096d60486028396d600811db001023b60121c01025b68121c01025b68020476e00c180204b6e020300208b6f00410ede0506004096e2050702030060c060a9b88121800025b90141800025b98040477402c380004b7400c10161c06087ba8121801025ba8161c776020300204b7602c38eee0386000096ee0486004096f00587008116f200011de4080c00812de80c0e3bd8000477b),(32,0x103000116aa008102c300004f57028280204b5803c400204b58020200404b59028301e2000027ac8101001025ad00a0c01025ad00c0c01025ad8060801025ad8080801025ae0020475c00808eba0688000096ba0405008096bc0688008116bc06881d7c050800812d7c050800812d80030600812d80030600822d8401043b08020476303440141c0c1000814d8c0e1000812d90050800812d900d1000812d94030600812d940e103b30020800025b3000040c0e010202c380a11767034380004b68),(32,0x386034480004f42010180204b4300408e8601021d100d1200022d10090a00812d18101201832d18070800812d1c101203842d20050600812d2001023a48060801025a481a2001025a5002040f125a501c2002025a581c240406078901822696078901c2969800811d3001023a68141c01025a68182474e00408e9c06091d3c091000822d3c0e123a88080c0b1000813d44030400812d4801023a9002040b105a98162001025a981c24754028400004b54),(32,0x121200812cc4101200812cc4060601012cc81012040504c50080d33200408e66018200409666090a00c1166800811cd0121439a81e24010259a82428736014180204b36044500608b3700c100204b3704450e7000811ce0050600812ce40d1200812ce4030400812ce80e1200812ce8010239d80408010259d81e28030659e0000473c030480004b3d008100204b3e04050e7e0001034480204f3f03848e800082030480004f40024380204b4103c480404b42),(32,0x2c480204b19030500204b19018300208b1a02c500208b1a010200208b1c028500208b1c00810182cb1e008100004b1e00408e3e068b008101c2cf20028500004b2002c500204b2103858e4400011c880b1400012c8c0c1400022c90000239301e280002593820280406078a03848020572800c100204b29038480204b29004082228b2a010180204b2a040501c2411147958040800025958020472c044500204b2d044500204b2d044500e14b2e00c18222800027970000472f044480004b30),(32,0x78b0040960800811c14101600812c1411183830020470604460e0e068b0000960e010300409610090c1c2400043848242c000258580204111400013c3001023868222c01025868202801025870020470e030380404b0f044580004b0f024300208b10024300208b1001c200204b1201c200204b12014180204b13014180204b1300c100204b1400c100204b1400408e2a00811c540c1400822c580c1400822c58010238c00204718),(32,0x182000095e001011bc40e18000103c60182c0a14b7880e20020657901a2c0006579002086f5010280208af5050580208af7008180208af7054580404af9000082e30af9060601a1cafa00c100204afa054580204afb00408df60384004095f80a0b004095f80283004095fa0b0c004095fa0182004095fc0809004095fc00811bfc0e1000812bfc131804852c000c0e00812c00121800812c040a0c00812c040102381010140102581026300a0c090c3c0c0608000103c58020530301418222cb04),(32,0x408db60507004095b6078c004095b80406004095b8078c004095ba0305004095ba078c004095bc0204004095bc0284048681e30edf008180004adf0041022340002770006080102570824346e200408dc4088d004115c6068b004115c600831b940b12080c00419dca090d004095d000811ba00102374820300102574822346ea00408dd400811bac0e1800812bac0f1a376000046ec034600204aed04068ddc0183000095dc0102038600004eef),(32,0x202362020380002068d3b10101c070d04471d8a070d0040958a01820040958c068d0040958c008103c7158e0206034680204ec703870d9000021b200d1a00012b28040c00822b2c141c3668041000025668020c6ce06470da20a8d004095a20c0e1b48151a00010586802052d205868da600011b4c151a00012b50161a00012b54171a00010506002052d6054600204ad7048580204ad701c200204ad8040500204ad8014180204ad9038480204ad900c100204ada030400204ada),(32,0x111200812ab8171c00812abc0f1000812abc010235801a1c010255802a386b102c300204131c00014ac40b0e00812ac8090a00812ac8090c00812acc070800812acc070a00812ad0050600812ad0050800812ad40304080e2ad4030600812ad8010235b002086b7038680c18101c75b82034131c00013ae4030600822ae80306098e2ae8010235e002046bc044680208abd044700208abd020300204abf014280204abf018280208ac000c202038ac0010180004ac200c100004ac3),(32,0x811a6c0b0c00812a70171e00812a70090a00812a740a0c00812a74070800812a78080a00812a78050600812a7c06080b8f00409d3e0182060795400487004095400c0f1a84070c00812a84181e35100a1401025510303c6a300c200204aa306078d4800830000954800021a94191c00012a9c1a1c00812aa001023548060c01025548343c6aa004103034000275502e30010255583238010255602a2c0102556002046ad04c500204aad05c700204aae),(32,0x24280204a8a00408d140384004095160d0f004095160283074815180c8f0040951800811a34030400812a341d2004052a38010234703a4004065478343c010254783a4069000008d200d8f004095220f101a48010234903c4069306070060c1b1e00014a4c000234a03438000254a81818010254b03438010254b01414010254b82428010254b81010010254c02024010254c00c0c010254c81c2001020c0f3a64040401012a680c0e0c0f00009d340c8f004082c38e9b),(32,0x487004194e80910004194e80384004094ee0b90004094ee0283004094f0008119e00304008129e41720008129e4010233d02c40070e0b900041a4f40c1001c394f6098c000094fa090b004094fc0183004094fc080a004114fe008219fc0e1001012a041c200c0e00819d020c8e07480262ce8202c380208a82054580204a84024280204a8404c500204a8501c200204a85044480204a86014180204a8603c400204a8700c100204a87034380204a8800408d100586074815120d90068780204e89),(32,0x8119841920008129841b2200812988010233101214010253183240010253180e10010253200a0c010253200a0c01025328060801025328060818225330020466602c483044a67054800204a6706088040ca68008180004a6800410cd20406004094d60b90004094d60305004094d80102004094d8020405c894da000119b41520008229b818223380020467006088ce20a90000082840010293882c40010253900608010253901620010253980204673),(32,0xc100041149802050648949802040000949c01830000949e0102000094a0008119441c22008129441b20008129480a0c040507089ca40586004094a60405070894a60485000094a80404004094aa0283004094aa0303004094ac0182074894ac0202004094ae0081068814ae010119601c22000129600306008229641a2000822964010232d8020465b0688002041d2272e03440010252e03440010252e83440010252e80a10010252f03240010252f0060c010452f8020865f),(32,0x2044010809920246822440002d1901434010651982c48101c0a9238d80814000228d807100b1100009c70080d00011472078b00009476070a00409478008218f40c12008228f41b24018228fc0a0e008128fc1b2432001018010252003648641018280004a41014200204a42004083448a4300c18020418220285490c1b24322002081822000139101922008129141a2232300208646014180204a480688802041b227240060801025248142001025248020464a020380204a4a060800204a4b018300204a4b),(32,0x80a0001286807080081286c1a2630e00a0c010250e0020461d00c100204a1d06098c3c00811878172630f82848000250f8061000025100040c00025108020800025110000462304c90141c142400814890090c008128940b1400812894070a008128980912089200409c4c02840040944e058b0040944e018300411450048a00411450008118a80710008128a80e24020603c91c5602870001945602040040945c091218bc0206008228bc132431880004631),(32,0x1d2600812818070a00812818010230380a1001025038384c60800c183248000470400a0c01025050020460a00c100204a0b0749802041a247058020460c0709802041a2470603244010250681820010250680c1002025070141c1b260001383801043078060c01045078364c01025088020461100c100404a120649820301a260001484804040101284c00020d13284c1b2604882850010230a0364c010450a82e48010450a8364c61702c400008a17028300204a1901820080ca1a),(32,0x60a008127c821282f98081001024f9842505f40081800049f4004103c4c00026fa802045f6084a0bee0f94008103c4c01028fb842505f801c2802049f802c4002049f90142002049f90243802089fa00c1802089fa01c2802049fc00408bf80284080a13fa1014000093fa0203000093fc0182004093fe0081180001023000465060107c980004a0101820404c010270100a0c010250181a2001025018060801025020161c010250200204605024300204a05),(32,0xd151768182800022768121c00012770111a0001068a002051dd0406002049de0182802049de03050365001026ef8081001024ef82c4801024f00040c01024f0028441a284f0800085e106ca000049e3070a000049e40142000049e50101800049e600c1002049e70345016241e286f4002045e803c5802049e9070a002049e9034503a500b126f5000045ea070a000049eb070a000049ec03c5800049ed0385000049ee034483c5000026f78141c01024f80020421284f88101801024f8842505f2),(32,0x2081e2a4e180a0c01024e20364c01024e28060801024e28324801024e3002045c605c8802041b2a6e38304c01024e382a401a2a4e402c4801024e40060801024e48284401024e4802045ca0488002049ca064a810201a2a6e58203c00024e581e3800024e601c3400024e681a3000024e70182c00024e78162800024e801424192a000137440408008127481a2a2e98040c00024e980208172800013750060a008127541b2a0c94275804080001275803060081275c1a2a2ec002085d8),(32,0x306008226b80102101526c001022d80405403044d88405401024d8846585b20203002049b208cb0b66030500409366119616d00408000126d00306008126d4232c2db0020800024db000045b7084a800049b800c1800049b900810425400026dd0425400024dd802045bc080a802049bc07ca002049bd00c1002049bd0182002049be004083e5411166df0080c02024df83c5400024df80c1401044e0002085c00101804049c2078a800049c201c2002049c3),(32,0x2c3c01044cd048580d0e4ce0283401024ce0020459d04860020499d088a8020499e04058465801026cf0020459f07098020499f084a802049a00689002049a00446004049a1060880004212c6d082e400304109636880e1600812688202c0487268c0c140081268c131c0f9626900a1200012690091000012694080e00012698070c0001269c060a008126a0222c088b26a40408008126a4212c090c26a802060f9500009b540406000093560385004093581096014203e54dad0142002049ad00c1802089ae),(32,0x40c00012608030a0001260c02080001261001060002261400022c38405800044c40000458a090b0000498b00008b1812960000931a080a0000931c078909cb00004d8f00408b2006870040932213160040932205860040932400811648090a0081264c252c0081264c070800812650222a008126500506008126542028008126540304008126581e260081265801021216265c1c240081265c232c008126601a220081080a80c1519800c18020499906080020499900410445899a),(32,0x22b483a5c01024b503c6056b03c70385c00046b582a4400024b68284000024b70263c00024b78243800044b80223000024b90202c00024b981e2801024ba00e1001024ba81a2401024ba80a0c01024bb0162001024bb0060801024bb8121c192e008135dc01020c9725e00508008125e0182e008125e40306008125e4172e0386060b9af40082000092f4000115ec192e000125f00b16008125f41b2e2bf0122800024bf0102401024bf8385c580018400004980014380004981),(32,0x1017004092a6098a004092a81017004092a80889004092aa0889004092aa078807cc12ac0788004092ac0586004092ae0687004092ae0485004092b00586004092b00384004092b20485004092b20283004092b40384004092b40182004092b60283004092b6008115700304008125701830070e257401022ae8306055e050b8000495e054b80218162e0005457c060a0f1700409ac80081078b92ca0102004092ca0e97159800022b30385c00024b383a5c01024b403c5c569),(32,0x222c01024a08546001024a081e2801024a100a0c01024a101a2401024a18060801024a18162001024a2002045440243802049450a0b8020494501c30505c1c226a30505c00044a30101400024a400e1001024a48060801024a500a0c01024a50020454b00c10020494b094c0020494c00408a9803840040929a11170040929a02830040929c03840040929c01820040929e02830040929e0081154003040081254023300081254401022a884460552080b80004952),(32,0x1830040925e159914c00104000124c00002149800409a62151800409264028300409264139702c385460d3300c10020493302430020493400408a6803850040926a14980040926a02840041126c14980041126c018200409270018200409270008114e4010229c8525c010249d05660010249d04e58010249d80a0c010249d836400102151834f00304008124f0191e008124f4010229e82e38010249f05460010249f02a34010249f80608010249f8263001024a000204540),(32,0x608020248d0000425320388346825320205098c83c5511b00008a3611980001123804060000923c03850040923e14991480050800822480151a0081248803040081248813180081248c01022918222c010249204e60010249201e28010249281018010249281a24010215193498060a008124980b100081249c04080081249c090e008224a00206141800411a5003850b4c9254020300409254151800811256010200009256008114b02e3229685460000249680a1001024970586452f),(32,0x4068500070c80004900078c8000490107cc80004902074c0000490302458020490407cd0a0a038a074c80004d0501c48020890601448386490601438000890801028000490a00c20000490b00818000490c00410a1a12990081121e12990001121e068800409222078a004092220587004092240689004092240486004092260588004092260385008092280487000084864d1402030020491501020020491501828486491600818000891600408a30018200809232129908cc00004d19),(32,0x94b802048ee02c3802048ee08cb002048ef0243002048ef084a802048f001c2802048f007ca002088f10142002088f10749002048f300c1002048f306c8802048f4004089e80c90004091ea111a004091ea0b8f004091ec0182004091ec0a8e004091ee008113dc131a008123e01e32008123e01118008123e41e32008123e40f16109a23e80304008123e8070a008123ec010227d80a10010447e03a64010447e00608010247f00608010247f00204203447f802044ff),(32,0xa0c010246e85e64010246f00608010246f002044df004089be1799008091c0181a000091c00a0b004091c20485004091c2090a004091c40384004091c40809004091c60283004091c60708004091c80182004091c80607004091ca008113940a0c008123982c3200812398080a0081239c03040081239c0608008123a001022740080c0102474854640102474804082b340f1133a82932000123a81114008123ac2c3414990acd002050ec03c4802048ec09cc002048ed0344002048ed),(32,0x80c0102466002044cc0081060688cd0c0d000048cd00c1002048ce0c8d099e0081133c333626806068010217990000a1a00687004091a2181a004091a20586004091a4179a00c106068cd20242802048d3004089a60384004091a8181a004091a80283004091aa0486004091aa0182004091ac0385004091ac0081135c05080081235c2f32008223600306008223602f3200812368010226d05e64010246d86068010246d802044dc01c2002048dc0bcc802048dd),(32,0x169b01421170068900411170088c00409174058700409174078b014185e6ccbb0243002048bb00408978038500409178179b024405c6ccbd0142002048bd0244002048be00c1802048be01c3802088bf0041097e02850bcd9182161a000091820a0d00011184098b0040918801820ccd918a088a0040918a199b0485118c07890040918c199b131c0d1000010bcd002050c70303802048c80bcd002048c80283002048c901c2002048c90202802048ca0141802048ca0182002048cb00c1002048cb),(32,0x586802048a50242802048a50506002048a601c2002048a60485802048a70141802048a70405002048a800c1002048a80384802048a9004084e6c8a90304004048aa09cd800048aa03c5002048ab0243802048ab0344802048ac01c3002048ac02c40020c8ad01428020c8ad0242802048b000c1002048b001c2002048b100408962028300809164159b00009164008112cc0204008122cc2934010122d00002149b01020546d0b40acd80a148b50446000048b50405800048b603c5002048b7),(32,0x151b0040911e098f0040912000811240111c008122442a36008122440f1a00810a8d9924090f00409124068c00409126080e00409126058b0a4e1128070d00409128141c03c6912a060c0041112a03880a0d912e050a0000912e04890a4d80008c980b0d8000489a01828000489b01420020889c024285e7089e00c10020489e0bce093e0081127c01022500566c010245005a6c4a10404802048a10bce0944070800409144179c128c0c0e0001228c0b0c00810b4d800050a4),(32,0x104000121e4000223d05470010243d8567047c02038000487c01c30020887d01c28020887f01420020887f01418020488100c10020488100c100204882004089040081120c25360081220c283804870a4e1908010200009108008112142c3a243052700102443002044870183002048870a4e0910020500009110018400411112161c122c01040001222c0002151b00409918169c03c4111a0c1200008546c010284682e4401024470020448e05480020488f),(32,0xc185470000263300c100102433802044680101802048680a4d84e682b380c0f41a40204000121a4010223500204293643585670010243585a7446c0a0d8040c2b38008241b0010223701a2001024370567001024378161c01024378263001024380121801024380222c010443880e14010443881e24010243980a0c010243981a20010243a00608010243a0161c0102161c31d4010223a81218010243b05670010243b00e142c3843b80a10010243b85870010243c0060c010243c05870479),(32,0x102802048500a4e812202a3a628804100004428802080002429800044540ace0465c2c3800014154141a008121582d3a00810b8e98ae090c004090ae171d11601016008121602e3a22c81c28000242c81a24000442d0181c000242e01618010242e83038010242f01214010242f02c34010242f80e10010242f82830010243000a0c01024300242c0102430806080102430820280102431002044620384802048630ace002048630304002048640a0d80204864028385270865010200004865),(32,0x3840040907c090b0040907c02830040907e080a0040907e01820040908007090a4e80204c4000408882028300409082139c004090840182004090840203004090860081110c0204222052740004422002042c3a4230507001024230587405064238060801024238587444800408890159d11242938008121240102225050700102425052740e18151d312c04080001212c030600012130020400012134010222705874010242785070010242780204450),(32,0x4860041104e038400409052038400409052028300409054028300409054018200409056018200409056008110b0010221605c780810179e30b42c3a000120b40206000120b80104000120bc000221805a74000241885a740002419042542e3a000130cc010221a00204303c41a85a70010241a85e78436014205a74000261b00408010241b8060c2c3a41b800044380ace0000483903440020483a0b0e8020483a02c38020883b05870020883b02428020483d05060020483d),(32,0x104000090120083000090140002102c213c00012034000220704878000240780e24223a00013040152a0002204414260810090e80005013090e8000481402c6000048150285800048160245000048170204802048180a0f04a74273c60c80c20000240c80a1c000240d00818000440d80610000240e8040c000240f00208000240f800044200a8e802048210142002048220a8e8020482200c185a788230a8e800048230384800048240344002048250b8f0020482602c380204826024300208827),(8,0x3478000240003478000240080208000240100004403068f0000480401440000480501038000880600c280004808)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,205765,519558411599640508385754976426⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 205765 519558411599640508385754976426 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 205765 ≤ n) (hu : n ≤ 519558411599640508385754976426) (hr : n%9=7) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 3*2^3189+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p3_3189
end A069869P3_3189

namespace A069869P469_190
open A069869Coverage A069869Replay
private def P : ℕ := 735990178474088319559746309871098887288001175863408046637057
private def cmds : List (ℕ × ℕ) := [(32,0x30200809056010110ac0604010120b0030221600e0c01024160060442d01010020482d01010040482d0080885c018310b801022170040c42f0001085e000110c40304000100810020503201010866020200409066030200c090680182000080808010281a004044350080886a010110d4020421b004084360081086c020210e0010221c0020443800810872000110e4000221d0000443b),(32,0x70c20c80810000240c80a14000240d0000441b010200004060800814070070820e8000804060082307406060081207c0706010101818020501f010101010820010100204820004080e1082000808842038400809042038400811044028300c110440183018210440484109001022120080c010241200e104250141802048250202084c0102010180204c260181884e01020040904e030310a0000221400e0c02020283004080c0c0002c148040442a00c10100c82a010100a0c82a),(32,0x506004110100204014280208c080383081403840041101400821028010220601e180b0a00810342a018078500c0901a0786000082018010280681610020240701a14020240701a1402024070100c020240781410020240781410020240780a08020240800e0c020240800e0c020240800404080a40880808060a40880808020240880e14412004080a148120040882402040081902602850001902603840040902c0203004080e14c160080882e0102000080c14c17004080e14818010200204818),(11,0x60c00012000060c000101c3002050010203002088020041080405061010040800012010030603050000980a0486000081018010280301418407020300e14020260381418408)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,1439,1348703⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 1439 1348703 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 1439 ≤ n) (hu : n ≤ 1348703) (hr : n%9=8) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 469*2^190+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p469_190
end A069869P469_190

namespace A069869P8929_1966
open A069869Coverage A069869Replay
private def P : ℕ := 59672508959797086699836466306095957030398275016050084057874465344457811140295086268021914603421956324611115375658957375586669223857730516781460849330830657228122679113788375871148316015875628256296557903655156765578724704385886533516784764681670586264588096776734575336162617764704077837447892544905951974897301068315412266908891407065667714453677566452669594742909158931621991250008446842789205310990762531433131930968734521439513755755343536919274402418832281764982921190657197825940114666939904824447747775122819561083604716343054828158935095269366165168552184283183140395013243747912495661057
private def cmds : List (ℕ × ℕ) := [(32,0x1c08c960682192c120832580c0464b008081208060272580e080002050200c0a4960281193005023260160c64c01408c980503193004023260080864d01010c9a0202193404043268080864d02010c9e0201193c040232780c08010252780c08030252780c0865000808ca00181194004040081294004043288020465100408ca201021948000232900004653),(32,0x1808c88048300809488050300c0948804030100948806831914130832280a0864501410c8a05030001148a0201191c1a08078306421c8e098302010240c050292380a040904018102810040564701408c8e03011920060232400e04648024100404a48048181208110672401608050252402c0c64901408c9206021924050232480e08030252481608050205020100a49203811928140632501a0864a01408c94028119280904008101c100a0524a),(32,0x160831f0180c0202040200c080a0963e00c08c7c06820140947e0803028102c10e3f010082c10a3f040180804a3f06020c80090301009480060201c094800b0402810301001020b840140b480058201809480058201809482098319040b04030129041708078329040d06018129040a040201290404023208080464201008c840201190805023210200c0904070302c101e0c0502d210261064304c20c860502010081c10e4301408c86050200c094860201190c0b0632200a04644),(32,0x3c28c6a020118d40e0a31a8060463501410c6c078518d80708020228d80708020228d8040431c0281463803020c70038300811470060400810100c0404038300c134700c0518e80c06020128e80604088428e80d06018128e80302068400009c74098418ec0704018128ec0d06018128ec0e08018128ec130831e006041a0a51e01a0c050205030040a4780101044200604e3c020100804a3d06c28c7a080400c082a10e3d030180604a3d024180604a3d024100604a3e),(32,0x190c31682214160c51682c1803020a0638b4100a020102c18060522d01010161005047170301862e030200808a2e01c10c5c0805010101c140b08088558b811083180160c050451800e0863006830c600704010102814e30014102814a300342002080e08028248c00a04028128c80d06058203819c640984014094640c0618c81008020128c81108020128c8040231980e080502519820140302078538cc120a3198060463305430c680382038200804e34004081410040271a01a10040251a01e14635),(32,0x602313008041c0c5130481c62709038c4e04030141144e07840141144e0e060081144e0b050101144e0b84028114520a84010094520101064280c04e2903c182a1003020d050100ac520d8501409452100618a81608028128a81106030128a8060231503a1862a040180a04a2a030100a04a2b01408c56028118ac0a04028128ac130a028128ac0a04028128ac06023160221004025160321862c01008c58020118b0040231600a0462d),(32,0x20230d80e08030250d82618030250d828200f0a0b083870161030e0060461c0202006040e0a00814870120e30e81810020250e8221c61d010180204a1d024180808a1e008101c18040406864878050231000a0462005c382218a2001008c40068601009440078602428080ce2106040c42048501019442038504430080ce2103c30080ca2102c180808a24044280808a2401010c480603014114480886014102c18030491200c0462603c200c04a2609038c4c0a8501408100ce26),(32,0x11060200942c15081858070230b04c1c616084300c04a1603c100c04a17090380e04a1701c08c2e070201c0942e0d0501c0942e1087185c1e0c0301285c080230c01e08080250c03414050250c0422061801808c300904004083820080490c03218050250c0200c080250c828101a0e50c8402061901808c320c871864050230c81a0c050250d01008050250d01a0c050250d00e08100c50d0301c61a040300604a1a01c102418a1b),(32,0x100616082840301030800804610084380404a1000c08c20040200c0942002811844230c028128442f1001012844040230880c046120c840c24140700c094241206010094241287010094241186010094260201184c301030981408030250984e1c03021507384c270c02012850301030a00c0461401008541c120611860381842180002f0a03c10060250a80c0461503c100e04a150a0380a04a150a4380c04a15090300c04a15040101004a1605c181004a16),(32,0x202140807c39c12110700c09412110700c094120f860101141414881828220e020207830060920a088380808a0a088300804a0c068200a04a0c078280e04a0c090385820a0c09c380c04210c02014830240c058228340d0402812834140602812834240e16082834210c02012834160815882834240e02012834070230701c0807025070401807025070220c07025070441c070250703010070250780e0460f0c040c1e170807c305820e0f01808c1e0f860100941e048207c3941e110703818481ce0f),(32,0xa85010114000d880101140005030101140007830140940402811808100603012808190e048207840301d202014083c20a0201408c060482014094061009180c040230181208040250182c1c04025018462460400c08c080c8800c094080201181002020c0828102312018108449c0a098700c08241ce05064400804a0506c400404a0509c48c0c0a8700c1140c0e880101140c0002048383620020490303a1c0302504050200302128838201c0e01812820030230400804609),(32,0x201c02024fa0161002024fa830240c0c4fa81a1801024fa8100c01024fb0161401020c090544004055f60181006049f702420322408080d0947dc110e010127dc1510048427e002022fc00c0c02024fc008085f906048121019126fc806085f9020100a049fb08048bf6100917ec1810018127ec160e040327f025142fe004045fc0443804049fc08448bfa108917f4140e000106c4002051fd04c303e2002026ff03a2002024ff01a1002024ff8321c05064ff804041b0e04030683802055ff028180808a00),(32,0x1c0c05024f7052285ee07c3808049ee0482008049ee0401808049ef0a050bde040200c093de0b8500c084224def0341806049ef02c1008049f001008be00984010093e00482084480804df0030100c049f101808be2110a17c40e060e0803019be20d08014093e20582014093e40582014093e4028117c820142f90362404024f9008045f20140836249f301408be60f0a17cc1a122f98262003024f981e1403024fa038285f405c4804049f4),(32,0x241005024f38341805024f381e1028120281379c33142f4008042a124f4050242e14050337a00c06018127a0140a088409449bd0010117a032142f48100827124f484e2402024f4866285ea038180c049ea024100c049ea07c300c049eb0903826109eb098400a049eb09c40421c2a126f585e285eb01c1008049eb00808542404026f58301404024f604c201a0c4f60542404024f6004042b14140937b01b0c018127b01308020127b42b142f68482004024f682e1404024f680a045ee),(32,0x722c0402190a378405022f08542405024f08200c05024f105c24250e160937883816020127880f0602012788241002012788140a020127880a040201278c38162f18140803024f183e1c03024f181e1003024f180a045e401808bc80d860080860280a04170a57900b06150909c4062280502af20582405024f28301406024f286e2c5e501408bca188a060313ca0d06010093ca02811798190a030127981108180a2798301401812798150a0281279833142f384c2004024f380a045e7),(32,0xb058bb00f09008093b00b870a4513b2168b176401022ec8622c5da08c4804049da01410622c9db0e460bb6160a01c18562802028ed8522409064ee00a0802024ee004045dc0e858bba010117742f1402820b8500004311403820884006061dd0dc50bbc198a038186228dde01008bbc12080a4480404dde07c3006049df0c04806049df0c0480a049df0b048060433146ef8361404024f00602404024f00742c5e00b448341432140281478005022f002c1005024f080a045e1058200c049e1),(32,0x5022e80482806024e800204261602013740130a120a274422140201274429182e88482c190e128b374402022e88402802024e880c0802024e90482c02020f8a374820140101274803022e98482c170e128b374c1f140181274c03022ea04c2c5d40905804049d400808ba8140b17541810018127541f140181275407040181275830182eb0281c29164eb002041f140101375803022eb844280102118a375c24140201275c1c100201276032182ec006045d8),(32,0xa8500809390068300c09392190c172412080181272415080201272809040201272832182e501c0c29140a840b45806042a14020177280b040201272c10060201272c0402158b272c2312168b01009b96078301409396030117300b040301273031182e60562c5cc01008b98048201009398048201009398178c173404022e68542c04024e6808045cd01008b9a028217382b182e70462804044e70482804044e70482c04044e70301804024e8058305d0),(32,0x48200a049c10c4580a049c10b05032189c201808b84058201c093841a8c03c186e30dc20301808042d16130a084485c2c27140e88870805022e100a045c301408b861b8d170c0704170b270c03022e185e2c03024e1864305c40a45008049c40bc60221431186e2008045c40281808089c50d060b8a12090101138a140b0101138a158b0101138a0281171c09040281271c25120281271c2a14198c271c2a140201271c341802012720371a2e4006045c807c4064309c8),(32,0x2408b761f0d16ec08022dd81e0c08024dd85c2803021b0c0040a3760b0601c093760f06020113780b85020113781509024113781e8e16f0381a2de068302c164de00c085bc038280c089bc01808b7c0a8401c0937c070301c0937c180b0100937c10070180937c168b038206630dbe01c180a049be0c05824109bf0ac500c089bf034180c089bf01810b7e0c860181137e00820b0580c08dbf038100e049c10e860682c9c1048180c049c101808b821b0c098487030dc1),(32,0x160804024da80c045b6044180c049b6108600c049b60e8580c049b601808823028106db0280c06024db80c045b712068b6e05020140936e210c0140936e198a0140936e1c8b0140936e068201409370238d16e004022dc0702c04021e8c36e02d121d8b01409b7001810f8600a04db801c08b721e8c01409372200c018093721a0a01809372030116e412061b8b060286a2d1b9040100c049ba01808b741f8d16e83716030126e806022dd06e2c06024dd012045bb),(32,0x8234170c4d700604411a4d70562805024d70703003021c8c36b804022d708e345af0482806049af0c4580c083b186d784a2402024d78703002024d781c1005024d80442005024d80140c05024d80762c31144d88762c2a124d8888345b1020187e349b10703802049b101010682c01026d883418461a4d901e1001024d9002045b20341806049b31006006049b3108681a0c9b410c680804451a6da0120804024da00e083d16020136d00b04020126d41608020126d4481a2da808045b5),(32,0x4020100934e218e16a003022d4006045a80d06006043b1a6d4006045a80d46008049a9110704a20431c6d486a3004024d48763404024d487e345aa0d46012083618188b46a83f1a04820f869b54018116a803022d507e3409044d580a045ab100683a183f1a010146ac371808030e4600a051ab030100c049ac10c68b58190b01409358180b014093580582014093581b8c01409358220d16b405022d68582838184d68622c05024d680a045ad0d8600a049ad064300c049ae),(32,0x2811684411a12081086804051a1058207c309a212070b441d0c01009344058201409344210d00c09344058201809346248e168c15080281268c411a0281268c05022d18341405024d208e385a401008b4807830100934802811690401a01812690140802812694431c2d28140805024d2828143f1a0b050f86a34a1d8c0100934a07030140934c07030140934c1e8d169804022d301a0c04024d3008045a70201008049a70201008049a70ec6808049a7),(32,0x120804024cd00e0459b030100a0499b11470b36208e03c208638d9b010087e3405026cd80a0459c0d0580c0499c01808b38220e16703d1a0281267005022ce086381b0c210e367439180f07267432161e8d02419b3a210e167404041e0d267434180202267406022cf87e340a04208d367c481c0c0512471b3e208d0140933e05020ec600604d9f01008b40050201009340250e16803c18028126801508210d01811b40278f168405022d0894385a1044180a049a1),(32,0xa0459412470b2a0301165406022ca8843806024ca8522006024ca87c3406024ca82e1007024cb0341407024cb08e385960f068060499612878562899608838823805026cb084383d1a0281365807022cb81e0c05024cb8241006024cb8803836180a05365c391a0d060e8680a05197108707a3405026cb80a04598024100a0499811070b3005830fc71330058310071330080400c09330250f166403022cc87634431c4cc8180c02024cc8140802024cd08a3859a),(32,0x258d010093200e0401c09320038116403812258d01c09b20068201c09320158601c09322270e16444b1c058226440d04030126441406030126444b1c0e05264405022c880a0459108c280e0499213070180899201808b24068201809324210d01809324238e018093240b0302009326260e164c1b080381264c481c1d8c09c39b260301164c06022c98180806024c980c04594034100c04994034100c0499404c1888389940f4680a04994118700a04994),(32,0x6022c40a23c5880fc680a04988124700a0498816080b1202811624080601812624511e2c484a24441a018136240c0801810dc60602d18901010b14288f1628120a020226280806200d00811b14258d010093182a8f1630160a018126300d06018126300302268e2630571e200b26341208018126340904020126344e1c01012634260c018126380e06270e03418a2380402ac7090340202250d0100a31c02011638220a0281263c0302258d263c0c040201263c3d14020111060521d18f14470080498f),(32,0x160805024c10180805024c10683005024c10260c06024c189a3c58301408b060281160c06022c186430431c0201360c1206030126100c040301261054200c0526104c1e06832610371a02812610391a028126101106028126140b040281261405022c289a3c0c064c28803804024c28080458502c100a0498601408b0c270f16183c1a020126183c1a020126180c040281261c05022c38a03c587114700a0498711c70060498702c100a04988),(32,0x12870080497c0241096381708250e0100aaf8270f15f4461a020125f44d1e0d0512c79afa058200c092fa138700c092fa268f15f84d1e2bf00e0457e08c300e0497e118700604441c008145f80c04030125f8461c030125fc0602250f25fc461c2bf88e3c06024bf87834481e020135fc1b0a028125fc05022bf8883858011478080498006c28903c9801107806049800542006049800f870060498012478b020803010093020883010093021c8d0fc700804411c8c08301004024c10983c582),(32,0x682c06024ba8402006024ba80c045751247824144a1e6ba87c3805024ba8120805024ba8a4405760b45008049760643880380f0a6bb0943c03024bb07e3803024bb006045760a04842203f1a038345dc03022bb884380102248f35dc491e010125dc33160102118705a2917812c781c104c1e6bc0301804044bc0602405024bd036144a1c4bd0080457a14878af40984010092f4020115ec2a10020125ec521e2bd8080457b03818080497b120680a0497c09438843030126be0080457c),(32,0x7238341a200f0100a2da0402010092da0482010092dc241015b81a0e018125b81e0e018125b803022b70080456f05830080496f06830080496f0e470803c0002208f0100aade1c0d0cc60863cd7013080ae00885008092e00a850f4700604d700f478100c421e018145c00e08261025c412081d8e25c4401c008125c4331a008125c43f1c020125c80704238f00409ae4289015cc1106010125cc451e010125cc1508020125cc0e04038125d02612028113079ae8038115d0491e02810f0680405174040180c0497411470a840975),(32,0x341e0201258c0904020125901a100201259004022b2072400804188f359003022b2008045650543808049650f08020189650c878080496503c280e0896610c88acc080600c092cc1e10054407a40d660cc7804049660fc80ace06050d4792ce1c0f008092ce0383008092d01f1015a00908008125a00404008125a40706008125a402022b500a0802024b50241402024b58824056b00808ad60784008092d8219015b03c1e05830f478020516c03018040496d),(32,0xf060281256c12080281256c3b222ad8120805024ad83e2436200181356c0904020125700904198f01c11ab80603010092b81a90157003022ae0080455d0d480aba0382010092ba19100c0780804d5d01c186c4095e0e888abc1a90018192bc0101157802022af0603c05044af86a401a101a10357c301e0202257c3b202b08603839204b08482c02024b08724002024b080a0802024b08422802024b10160c02024b100404562078480604963020100604963),(32,0x1609010092a81e8f010092a8020115501e0c028225540b06249125542710020225542912020225543c1e0202255407022ab8301005024ab8441806024ab8481c06024ab81a0844204ab81a0806024ac00c04558048180c0495811488ab00d8501c092b00e8601408783c04028ac00c0455801808ab2211115640b040281256405022ac82e143d20188d35641308020125643a20020125643f222ad00a0455a0d470060495a03818080495a0e080080495a),(32,0x250f00c0929c018115382d120281253c1a0a0281253c10060281253c4e200281253c53222a80140804024a804e2004024a80281004024a80140805024a803614471e0181354005022a88441c05024a881e0c4e224a88080455101008aa20a84010092a2269115481c0c02812548421e02812548421e0281254810060281254805022a989844553058280a0495301808aa61f8f110800804d53028100a0495314090aa82511010092a80804010088240d54),(32,0x50220281251c0e060301251c0102249001809a8e030115204e202a406e3059244a408c4004024a40080454801c10080494801008a902a1115240e08018112081a92281110c78763851228a480404411e020135244b200101124800805149028188a3c3e1c6a50a644150c279135280202269025280504281100809a94010115284f202a5802044f224a58944002024a58aa4454c12478040453226a6006044f200101353057222a68441c03024a68060454d13880060494d0c450060494e07830060494e),(32,0x50180e0494201c08a862f91150c55200c04250c06022a184c1806024a18a24006024a18b24406024a18180806024a18ba44544168880a0494412c780a0494407c280a0494402c100a04944084300a0494401408a8806020140928a258f0140928a0c840140928a028115141b0a0281251451200281251406022a308a3806024a30260c06024a30a44406024a302a1006024a30100806024a301a0806024a38aa445470f8680c04947030100e04947),(32,0xa4300e0493e1a490a7c311114f81f0a2d1001409a7c18070140927c028114f8050229f8d24853f084280e0493f160800a0493f0a830100493f16c880a045f22030144fc69242a00361006024a00280c06024a00782406024a00321006024a00280c06024a000c04540084280c04940050180c04941034100c049410d4400c0494104818b44494103410ba4494116c8810085420028145041a08028125040d040281250806022a105c1c07024a100e045d224a100e04542),(32,0x1006028124d8662429b00a0453619490a6c020114d857220281170880805136028100c0493719490a6e2f9114dc642429b8060453716c8806049370f860060493800c08a702d10010092702e9100808ac40040289c0742c040249c8c8485391748818145f22030344e44118018124e4160c0181170881a145e22a9c86a28050449d0c44853a0f4580a0893a04828ba44030469d06020060449e00c0853c0bc40ca4893c098380c0893c0dc480c0893c03018bc4493c0a430c64493e),(32,0x5828080492f024100a0492f00c08ae4892f02010080492f05028080492f044200804930164907e3c93000c08a60018114c00f08020124c00c06028124c45524018124c45724020124c45a24080414089a62050300c09262018114c80604018124c80604018124c80604018124c861242998040453300808a66010114cc6224048224d06224020124d05922028124d05620088324d45e22030124d40c04038124d46024028124d4632429a80a04535),(32,0xb0500604927068300a04928068309c4492814c9008049280a048080492802818080492915c98a520a0500c092520e8701009252118801009252028214a81008028224a85124040313c91a540c06050289040010489503c1c030449508c3804024960b44c52c02810a44892c068280a0492c01808a5a208d0180925a2a120904125a2a1214b40502296828104c22028134b41106038124b85324028124b83a18289211480a8483e1ca970a8484a222a9234b85524028124b849220001130880a0512e14888361892f),(32,0x2f1314885724030124884a1e030124881608030124880e040381248c07022918240c07024918ba4c5230b450ac48060269188638060249181e0c060226910000a246289101809248030114905d26292014080502492094440502261134903c1a030124900804299201009a4815091348924a2d93149404022928a448160a2a923494502404021489002044c220e0864943518018124942310018124985a26018124985424018124983116020124981f0e0201249c5a262938aa4852714c900604927),(32,0x15c98040491a02420060491a13c90060491a05830aa4c91b16498181491b014189844020268d82014020248d8b84c51c13c880c0891c034209844040468e0c64c51e17490a3c06830181123c03021478120803022478060428f00c0851e038100c04920050180c0492001808a403093024112400582014092402b91014092402d1201409240038114840d04028124845e261508248405022908a040050249083814050249083410070249100e04522),(32,0x50228a01608050248a0c24c51502810be4c915094480a04915028100a04915164900a0491501408a2a028114585f2628b03e20040248b0080451607840080491615090080491617c98a2e0d070140922e2a920140922e0c870140922e2b120140922e0803014092302e941460140c02012460090402012460130c020124600904020124600a04028124640f0a2b932464040228c81c14040248c80804519160981008572668d0080451a),(32,0x120850f18498a1e11860241121e028215890742cd0f0bc48ca5090f0a8400e0890f01010ac4807046878ce4c0c0448880e0451119c98a222c92018092222f121444190802812444220c2b92148884a1d111164900804911078280e049121989882389120e0600c0491204c180c04912174900c04912034100c0491301808a263213144c16080281244c31160281244c0c040301244c5a240301244c060228a0c64c514040180a049140ac500a04914040180a04914),(32,0x70380a08907130800a089070e4680a0890702c180a08909044200a08909030180a0890905828c44c9091187008085c2402824424331602822424050228581608050248580c046126485882305f260201342c190c0281242c2d12309301409a1633941430050228602e1405024860ae480d0648602614050248602c1405024860341405024868c04c50d04420080490d01008a1a06840100921a08040100921a0a041809921c06030180921c2b1217c989e405d268870100c5424030134380b06030115890040510e),(32,0x1808a043594140864262810220c05024810bc4c0302301334086026020124080f06020124086a282818682c04022f93340c0b040201240c12060201240c0a040201240c0b04020124102f14030124100602309324100d04038124100502301300809a08030114146a282828140805024828502406024828ba4c04024828ae4861260281341405022828d25050601008a0c1d8d168900804d0608440080490614488080490617c98080490618c98a0e248f168900a08d07),(32,0x2c1300c091f40403174a11f42b93008091f42c93014111f62c93004091f60483004089e48020287d8bc4c050447e00e08552447e0180c020247e006044fd18ca0b248612867e81208040247e82810040247f0b44c050247f0c8504fe16c98a2445e26020143f8040227f01e0c040247f8ce504ff00c089fe2a9200c091fe291201008a648050287f8140860264800bc4c1a0a3013340058240281240063280181194a1a00048217898a848d0006828060490002810060490106828cc5090105820080490105820200c61260101154900a05901),(32,0x5724010123d01b0a028123d01c0c0281178980c050f40d4580c048f5018089ea0602018091ea309413d41508028123d4160a028123d4050227a85c28060247b0c4544f6014089ec0783014091ec080401408b04ccf6150980a048f618ca89ee1389010091ee2d9413dc0904018123dc0a06018123dc0c06018123dc2210028123e0050227c00c085b28010133e00804020123e0040227c808044f9070389848462067c8b850030247c806044f91609806048fa),(32,0x18ca0040465286770c050030247700c0803024770cc504ef1aca89de010113bc0202277804044f019ca008048f017c9808048f01709016088f11c4a89e2180801c091e2341401408d25002028788602406024788e4544f2104680e0469286790b44807024790d4504f2048180c048f20a038c6508f20a4400c048f206c200e048f301c089e61c8c1a4a11e62b92018091e60582198a0662c63288798421805024798441c050247981a08060247a0260c060247a0d0544f4),(32,0xc089ca2b13010091ca020116ca00404ce5014089cc3015064411cc0604010091cc2993010091cc2792160a00804ce6010089ce2f15139c07060201239c0a080201239c58280081239c5d2a274022180204474004084e80141804088e80382006048ea174a002048ea008089d43014008091d60503160980404ceb1589804048eb18ca09d80402008091d82c93008091d8020113b405022768b44c6228028133b406022770d8544ee170980e088ee),(32,0x1509808048df03818b65414082693437c56280181237c0d04030123801a0a030123805626030123805426030116ca19c003811384120602812384060227080c044e104c200c048e1050200c048e101808a04c2c186708180806024710ca544e2184a83014602a6710bc5405024710180c050247101a0c05024710a44c050247100a044e3188a89c60603010091c60302178a91c6038200c091c6291300c091c63115139007040181239003022720100803024720c4544e5),(32,0x686014091a828951354050226a81618050246a8904c020246a89654040246a80e14040246a88a484d2a46b09a544d60142804108d601c3004108d6008209ac0101136804042c1523685228008123684d260181160a99b6040200c091b6028113705b2a26e03818040246e008044dc178a80a048dd170a806045b2a66e8ba544dd05c280604522866e8a850030246e8481c030246f02a10030246f02610040246f0a6504e2602011409804054de080300a048df04418ae508df),(32,0x301005024678ac5005024678be584cf0502008048cf164a80a048cf00c08a85005026678240c050246800a044d003c180c048d0150a00c048d003c18ae540c062b1543402214028123400c04030123444e26030123440b040301234408042b950fc88aa550d1144a002048d10704808048d1150a09a4028113484b26100b12898422d0d2010089a40b88010091a42c15010091a62513010091a62714010091a62995010091a60907010091a602011350110e02812350050226a00a044d4),(32,0x2c100c048c8018089902d1613204d280281232005022640843805024640120c552a464808044c9164b099201811324522a018112ca19921e0d00c091922c961328492602022328150a0784148a896510ca0e060a45406062815134a008098ca18cb0998289400c091982d1501008b254ccc0401808048cc0502008048cc0140899a2e9513344f280281140a199a05820140919a07830140919a038113385528028123385d2a01812338391e291412c980a050ce01408ac548ce024100a048ce),(32,0x2d950080917e140a170a806045728020152fc682c2600ba54030246004a2404024600bc542b182e1500808c0554c015ca006048c00502808048c10502808048c10804008048c1164a008048c10281808048c203c2008048c203c2008048c206c3808048c20b06008048c201410986050300c111860503010111860b0601011186138b0101118603011314592c26280a04562a46282210050246284424050246281a0c060446300c084c615cb098c27140141118c05830141118c0e08140a80a08cc6),(32,0xd0629150100996e030112e05c2c25c07c405a2c45c0a654040245c02010040245c0ba584b90e878a4548b9170b09722a1500c08a254cb902c1808048b9010089742f1612e8562a1c0f22e8542a0181144a9974030200c09174301612ec020225d80404572a45d804044bb174b01a10612c65e0b054030245e0b054030245e00e08030245e806044bd0181006048bd0bc6006048bd00c0897c319612f8020225f0562c020245f0cc584bf),(32,0x7022590220808024590d05c4b201c08964038112c807022f1600c09964138801c09164100602009166309612cc1a0a040122cc08022598be584b3154a808048b3148a80c048b307c380c048b3048200c088b405c280c088b4140a00c088b4044200c088b416cb0968299501410a254cb4060300a088b402c100a048b6040180a048b6124900a048b6028100a048b6144a0984c592c1f9042d81208020122d8050225b81408030245b88644040245b808044b7),(32,0x1008020122ac150a020122ac2a10020122ac6b2c2560321403024560160c0302329632b01008018122b0250e018122b01508018122b4070433960f06195a06030080915a10860080915a088300c0915c04820100915c0f050100915c09030140915e068201c0915e33960742915e0201190b115e0c840140915e0f04014091600602014091602f95014091603396014091600281194b1160098302c10ba5405028580300c060245880c044b1038100c048b1038100c048b1198b8b8548b10b8480c048b1),(32,0x180894c3c1712980e0403812298140802811c8b008050a6050180c048a70ac400c048a70c0480e048a71d8b894e060201c0914e07031c0b00604ca70180894e06821c0b1150120701809150349501009150140801409150389712a004022540d85804024540d25465283415190a0da585822c5483a1807024548441c07024548d658040245486c28060245480c044aa1b4b036188aa1a4b012086a2c655008044aa0542808048aa0683008048aa0bc4808048aa1acb0956349605828d058cab),(32,0xdc60080489e02010080489f03820080489f16890080489f05c30ea5c09063b17427c32160181227c03022500120c702c4500aa44020245005c2802024500f45c732c4508a4404c1e3a1604c2a142158900809142018112887b2e0181228828100181228810060281228c7d2e3a96228c04022518481c04024518240c0402452008044a40281008048a41e8b82e107b2e1b8b42901f0c02811d4b008050a4034100c048a51fcc094a02811294792e2528260c040245283214040236950602a14a188901408e254ca6),(32,0x2811260060224c8e85c2d1444c8ea5c4991acb008048990d8600804899194a808046c2c028142640a0402812268762e24d07a34040244d0622c040244d0c854040235160e06a13402011268040224d8703005023596326c2c140301226c672a04021b8b0040509b188a80a0489b1ecb8938020112703216361602010d65909c00c08938128900c09138200e00c091383a961274642802011bcb193a10880100913a1e0d0100913a06830100913c09850100913c2f9301008d054c9e07038080489e),(32,0x3397010091200784018111222c9401811122361705430da5cc91064380a08891034200a088911ecc09263a97124c08040181224c52240181224c130a0181224c07040181224c040224a09c44040244a01e10732e07043250030224a0f4604951ccb806048951248006048951ccb806048950241006048961d4b892c228f00c0912c06031b0b00604c960140892e3a17125c411c0201225c6e2c0201225c0b0402012260040224c0e85c4980f0680a04898),(32,0x3e1407024458481c08024460401408024460341008024460e66048c05c20ce580a046460d85c06024460220c060244602e1006024460e86048d06c300e0488d05c200e0488d044180e0488d1a8b891a05020180911a08030180911a319602c1111c36171238130a311622380f0601812238090401812238030230960100991c04820100911c058218cb111e0281123c692e06841a0b991e140a0100911e0201123c672e26911b0b9920341700c091203116014091201189170a80404c90),(32,0x1086048709c300c048870b8380c04887034100c04887038100c048871e8b80c048870180890e40981220200a03012220270c03012220060224400e044881d4b86220762e028142206e2c00011bcb00c050880b8380c04889064200c04889080280c04752e6448f26012063d183224260c02812224742e028122242b0e02812224270c0381222812063c182228190802011c8b8883908a080280c0488a03010e45c080464504a1805024450441407024458280c722e44583e14070244580e0448b064200e0488b),(32,0xfa58060244100c04482118500c04883188800c048830b030100488320cb80c04862e64181c08070244183a1007024418f658070244187e2407024420b63c07024421166013064420f658060244204614060244200c047f2e44202a0c060244203810060244206e2006024428a638060244287a2406023c9632141c08030122147f2e030122140e0403012214150603012214300e040122184c1a43182218361003812218150603812218160603812218070224301c08070244300e04487),(32,0x459700c090fa0682014090fc4697250c10fc4797010090fc0983014090fc258a018090fe038111fc070223f83810070243f92260030243f81a08060243f81e08070244008824070244000e04480244c09004597018091000a03018091000301208b00e04c801cc900e0488101c089021e0801c0910248181204060224081a08060244090a5c060244080c04862e038132046b22040122088b3003012208340e03812208882e24100c04482054180c04882),(32,0x38111d8943023b01608060243b03c20060243b01c0c060243b046248f3043b0f458050243b00a04476248c08ee020111dc170e020121dc0704459821dc030223b9105c030243b8f454050243c02418050243c11860211247980040a0f00685010090f00382010090f2489811e42612018121e40c0a461821e40808010121e4020223d04420020243d00a0c8a2e010131e8903023d83e1c020443d8060847b04418060487d07029286087d238b8060487d),(32,0x50111c8471a050121c89730030121c82f0e048121c87b2a4a18030112661072080201004872020088e41004020090e644160f0610e64a180e0592260c7305818100487320cb00c048730f0600e0487309431246087305c180c0487321cb80c0487305c180c04874258c08e84718018090e80682240c10e81a0b01c090e8080201c090e80b0301c090e80802020090ea4b1811d41406040121d42712040121d41708040121d42c14040121d4080223a81c08080243a93664476),(32,0xa83018090d80702018090d80b85018090d84197018090d80e85018090da1d89018090da0b0401c090da070201c090da038111b410080181230c18da4297018090da0b04018090dc1a08018090dc06031f4b10dc0703018090dc030111b8792c018121b8832e028121b80f06030221bc2d0e038221bc7d2c038221bc0704471821bc8f30048321bc852e030221bc501c040121c4080223891e5c0d04461731c4250a018125cc18e21485020090e24a18068212c60c71040100e04871084201404872),(32,0x240c07024398319c88300281219c1506030121a02c0c030121a0070223410a6005024340280c060243401a0806024340140888303e970f85a0d00702018090d21285018090d2469800c090d23f97014090d20682018090d2030111a4060223500e0446a078200e0486a09c380e047f2e635116603010469800c0a0d4030111a8832e030121a87e2c108621ac2a0e028121ac822e038121ac1606038121ac1f0c038121ac8930010122cc0060506b200b80c0486b090300c0486c108500c0486c074280c0486c),(32,0x240c8fc5c85f22cc0fe5c160e62f9005c020242f86e3002024117317c0f080101218009040181218034160181214b98c00603010090c2481911840502230860280202459800c0a0c2481911880704018121882d120201218802024518020218c4429700c090c40181118c8a3023185020852e43183e1c020243191664464094390a5c864070300808864050180a04866030100a04866240c88cc1005010090cc0b8401009025c05028330661c060243381c08060243380c0446706c200c04867),(32,0x42991164060222c8f060060242c81408060242c82a10793042c8220c050242d02810050242d03014050242d10c6445a1e8c05e30793062d0060445a02c10080485b03818080485b048200a0485b1ccb80a0485b028100a0485b018088b80482010090b8459911700c060201217009040201217004023c171e8c04c2d05c010088ba47991174070401812174040222e90060060441980100a0ba48991178030222f0060445e1ecb8060485e0ec68060485e),(32,0x1ecc808048521c8c004046e306290160c03024290da6003024290ec6003024298fa6445301c1004048531c4c00404853010088a8020111507630020121501408028121541b0a02812154833222a8ee60040242a85420040242a81208040242b01c0c040242b02a10040242b01c0c833242b04a1c030242b0080445702410040485704018060485708430080479300181415c060222c10664458030100a04858044180c04858070280c04858070280e04859080300e04859),(32,0x100888e321900808c664010282383c2c03024238ca64448194c80404848178c0040484806850040484800c108922f1800c10c464c4905c480608849174b0d46484b1a8c8896068500409096098700409096058401009098088600808ca60040282600c0844d1a0c8583084d038280a0884d01818ce6484d01c18080884d1c4c889e04830100909e3819113c08063198213c02022278e6644500101002048501a0c02214653001014140020222881e10030242880604451),(32,0x1008d26884003c200a04840024180a04840024180a0484008038c8648411a4d0100c68346208281403044208120c03044208060844100c108820803014090860281110c68320281210c61300281210c703422202a1005024220140806024220c06004023419164b8a6586732c2201208050242200a044441b8d088a07830100908a3319180c0d064c4500c0888a018111146030018121140a04028121186a3401811a4d00405046190c81a146632020141186130020121186a342238d468447),(32,0x2c100a0483b0e4580a0483b088300a0483b030100c0483b18cc81a0c6532020140ec050221d80a04643241e06628050241e03814050241e0c464050241e00a0443c18cc80a0483c1acd087a16890140907a0b040140907a10870140907a2f9916cc00a04c3d188c80a0483d178c00a0483e09c400a0483e040180a0483e06c300a0483e16cc00a0483e180c80a0483e174c00a0483f084380a0483f028100a0483f054280a0483f180c80a0483f03c200a0483f180c80a0484006c300c04840),(32,0x3c1a10d4290e030220d46e30030220d4060221b8f468437098300a04837150780a048370f4500a04837088280e0483703010e46404023698198b0d6618371e0d0870100501809070270e018090701b8901809070379919cb8e064060281c00c04438068200c048381d4d08720c8401809072238d018090721808018090720d0401809072361901809072098301809072030110e81206030120e84018030120e8290e030120e81306030120e8060221d01808060241d0de6843b),(32,0x60442d12880060482d00c0885c411a10b879323b1804c3185c230f00408f46402028171046842f11070f864010261783218010241782c14020241802e1403024180120803024188261003024188fe6843104c20060483101408864078300c090643e9a10c80f06018120c8511c028120cc0b04030120cc7e34219816087832028130cc3412028120d06224028120d04b1a028120d07e3621a008044340b84008048340b8400e08835170880e08835114600e08835),(32,0x180b0100904e3b980100904e3d990140904e028110a01006028120a02b14030120a01d0c030120a07e32018120a07e32028120a0833421481408040241481408040241484824040241482c14040241481208040241480a0442a014088540f88014090540884200d1054020110a82512028120ac81340e8820ac7932020120ac190e409a20ac7632020120ac833421603e2080344160f664030241600e08030241609c4403024160080442d1d0c0040482d),(32,0xc0442214c880c04822030100c04822218d0da5c87346110f86405024110fc64050241106424060241190064040241189840883441180a0442307028f86403026118f46404024118501c04024120562004024120240c0502412104680302431a30907f3202012090230c02012094260e020120943d1a028120940c0402812094050221283c14060241304218070241310a68030241306e30060241300c04426200c80c0482611c81186882705c200c048270b8511268827064290e68827),(32,0xe85c050240e01408050240e0200c050240e03014060240e0f064040240e01e0c0a0440e8dc58040240e8080441d02810080481d038180a0481d04420fc682d123e9a00c0a83a34950140903c419a0140903c028110781508401a2078080402012078040220f8c65008043d99307c08040201207c7632010120cd183e01811d8c80804c1f220d0840431a1ccc0d85c8534810006044201e4c808048201ecc80804820168900c048211f0c80c04821218d0040488346108f664050241080c044210e4500c04822),(32,0x1410040481105048040467303097404479340101204802022090222002024090040478344098f468020240981c1c02024098f2686b2e3d9a00c120280d0800c11028058600010f468030480a01410030240b00c08030240b02c18030240b012107b340304305806060101205c020220b82414020240b806087f3440c0fa6808063b990141a0300784008110300b04014090343c1800c08f864291080d01808060240d0fc68040240d03614050240d8f460050240d8200c050240d90a68050240d83c18050240d80a0441b054200a0481c),(17,0x2080002400000044010c0d00008802000088081e1a0000900a00820000900c0001101c49340001202051340001202401040001202800022058b86800024060c46800024068000440e1bcd0000480f00c1000046b3201011d0d0020581000808ee68811)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem replay : (A069869Packed.execute P cmds).headD z = (⟨P,10466,131670055546935684197131880⟩ : R) := by decide +kernel
private theorem endpoint : Cert (digits P) 10466 131670055546935684197131880 := by
  have h := A069869Packed.sound P cmds
  rw [replay] at h
  exact h
set_option maxRecDepth 8192 in
theorem use (n : ℕ) (hl : 10466 ≤ n) (hu : n ≤ 131670055546935684197131880) (hr : n%9=8) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  apply endpoint.hasPartitionPrime hl hu (by omega)
  simp only [digits,List.reverse_reverse,Nat.ofDigits_digits]
  have he : P = 8929*2^1966+1 := by decide
  rw [he]
  exact A069869EndpointPrime.p8929_1966
end A069869P8929_1966

namespace A069869Complete
theorem range1 (n : ℕ) (hn : 1<n) (hu : n≤10^26) (hr : n%9=1) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  by_cases h : n < 3304
  · exact A069869Tiny.r1 n hn (by omega) hr
  by_cases h' : n < 6157
  · exact A069869P49563_1224.use n (by omega) (by omega) hr
  · exact A069869P0_2203.use n (by omega) (by omega) hr
theorem range2 (n : ℕ) (hn : 1<n) (hu : n≤10^26) (hr : n%9=2) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  by_cases h : n < 587
  · exact A069869Tiny.r2 n hn (by omega) hr
  by_cases h' : n < 8417
  · exact A069869P301_184.use n (by omega) (by omega) hr
  · exact A069869P54017_2007.use n (by omega) (by omega) hr
theorem range4 (n : ℕ) (hn : 1<n) (hu : n≤10^26) (hr : n%9=4) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  by_cases h : n < 2371
  · exact A069869Tiny.r4 n hn (by omega) hr
  by_cases h' : n < 9492547
  · exact A069869P64083_498.use n (by omega) (by omega) hr
  · exact A069869P3_3168.use n (by omega) (by omega) hr
theorem range5 (n : ℕ) (hn : 1<n) (hu : n≤10^26) (hr : n%9=5) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  by_cases h : n < 923
  · exact A069869Tiny.r5 n hn (by omega) hr
  by_cases h' : n < 16007
  · exact A069869P257_279.use n (by omega) (by omega) hr
  · exact A069869P39623_1977.use n (by omega) (by omega) hr
theorem range7 (n : ℕ) (hn : 1<n) (hu : n≤10^26) (hr : n%9=7) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  by_cases h : n < 772
  · exact A069869Tiny.r7 n hn (by omega) hr
  by_cases h' : n < 205765
  · exact A069869P50811_300.use n (by omega) (by omega) hr
  · exact A069869P3_3189.use n (by omega) (by omega) hr
theorem range8 (n : ℕ) (hn : 1<n) (hu : n≤10^26) (hr : n%9=8) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  by_cases h : n < 1439
  · exact A069869Tiny.r8 n hn (by omega) hr
  by_cases h' : n < 10466
  · exact A069869P469_190.use n (by omega) (by omega) hr
  · exact A069869P8929_1966.use n (by omega) (by omega) hr
theorem existP (n : ℕ) (hn : 1<n) (h : n%3≠0) : OMA.S_oeis_a069869.HasPartitionPrime n := by
  by_cases hu : n≤10^26
  · rcases (show n%9=1 ∨ n%9=2 ∨ n%9=4 ∨ n%9=5 ∨ n%9=7 ∨ n%9=8 by omega) with h|h|h|h|h|h
    · exact range1 n hn hu h
    · exact range2 n hn hu h
    · exact range4 n hn hu h
    · exact range5 n hn hu h
    · exact range7 n hn hu h
    · exact range8 n hn hu h
  · exact A069869Terminal.actual n (by omega) h
end A069869Complete

namespace A069869Negative

open OMA.S_oeis_a069869

/-- Composite `n ≡ 1 (mod 3)` have a partition with prime concatenation. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 3 = 1 → HasPartitionPrime n

/-- Composite `n ≡ 2 (mod 3)` have a partition with prime concatenation. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 3 = 2 → HasPartitionPrime n

theorem concat_cons (a : ℕ) (L : List ℕ) :
    concat10 (a :: L) = concat10 L +
      10 ^ ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse.length) * a := by
  unfold concat10
  rw [List.flatMap_cons, List.reverse_append, List.reverse_reverse, Nat.ofDigits_append,
    Nat.ofDigits_digits]

theorem concat_nil : concat10 [] = 0 := by simp [concat10]

theorem concat_single (n : ℕ) : concat10 [n] = n := by
  rw [concat_cons, concat_nil]; simp

theorem concat_ge (L : List ℕ) : L.sum ≤ concat10 L := by
  induction L with
  | nil => simp [concat_nil]
  | cons a L ih =>
    rw [concat_cons, List.sum_cons]
    have : a ≤ 10 ^ ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse.length) * a :=
      Nat.le_mul_of_pos_left a (Nat.pow_pos (by norm_num))
    omega

theorem concat_mod (L : List ℕ) : concat10 L % 3 = L.sum % 3 := by
  induction L with
  | nil => simp [concat_nil]
  | cons a L ih =>
    rw [concat_cons, List.sum_cons]
    have h10 : 10 ^ ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse.length) % 3 = 1 := by
      rw [Nat.pow_mod]; simp
    have : (10 ^ ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse.length) * a) % 3 =
        a % 3 := by
      rw [Nat.mul_mod, h10, one_mul, Nat.mod_mod]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069869.main := by
  intro h1 h2 n hn
  constructor
  · intro hno
    by_contra hc
    push Not at hc
    obtain ⟨hn1, hk⟩ := hc
    apply hno
    by_cases hp : n.Prime
    · refine ⟨[n], ?_, by simp, by rwa [concat_single]⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
      · exfalso
        have h3 : n ≠ 3 := by rintro rfl; exact hp Nat.prime_three
        exact hk (n / 3) (by omega) (by omega)
      · exact h1 n (by omega) hp h
      · exact h2 n (by omega) hp h
  · rintro (rfl | ⟨k, hk, rfl⟩) ⟨L, hpos, hsum, hprime⟩
    · rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at hsum
      · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        subst hsum
        rw [concat_single] at hprime
        exact Nat.not_prime_one hprime
      · have ha := hpos a (by simp)
        have hb := hpos b (by simp)
        simp only [List.sum_cons] at hsum
        omega
    · have hmod := concat_mod L
      have hge := concat_ge L
      rw [hsum] at hmod hge
      have h3 : 3 ∣ concat10 L := by omega
      rcases Nat.Prime.eq_one_or_self_of_dvd hprime 3 h3 with h | h
      · omega
      · omega

end A069869Negative
theorem OMA.rootSolution_oeis_a069869 : type_of% @OMA.S_oeis_a069869.main := by
  apply A069869Negative.main <;> intro n hn _ hr <;> exact A069869Complete.existP n hn (by omega)

-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied root theorem.
theorem OMA.solution : OMA.R_oeis_a069869_R1.H2 :=
  by
  intro n hn _ h3
  by_contra hc
  rcases (OMA.rootSolution_oeis_a069869 n (by omega)).1 hc with h | ⟨k, _, hk⟩
  · omega
  · omega
