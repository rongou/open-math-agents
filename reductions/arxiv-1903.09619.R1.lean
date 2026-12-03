import OMAStatements.S_arxiv_1903_09619
import Mathlib

namespace OMA.R_arxiv_1903_09619_R1
open Filter
open scoped Topology

private lemma dilation_limit {u c : ℕ → ℝ} {f : ℕ → ℕ} {b : ℝ} (hb : 0<b) (hb1 : b<1)
    (hf : Tendsto f atTop atTop) (hc : Tendsto c atTop (𝓝 b))
    (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hs : Tendsto (fun n => u n+c n*u (f n)) atTop (𝓝 1)) :
    Tendsto u atTop (𝓝 (1/(1+b))) := by
  let a : ℝ := 1/(1+b)
  let r : ℝ := (1+b)/2
  have ha : 0<a := by dsimp [a]; positivity
  have hr : 0≤r := by dsimp [r]; linarith
  have hr1 : r<1 := by dsimp [r]; linarith
  have hcr : ∀ᶠ n in atTop, c n < r := hc.eventually_lt_const (by dsimp [r]; linarith)
  have hcp : ∀ᶠ n in atTop, 0<c n := hc.eventually_const_lt hb
  let err := fun n => u n-a
  have herr : Tendsto (fun n => err n+c n*err (f n)) atTop (𝓝 0) := by
    have hx := hs.sub ((hc.add_const 1).mul_const a)
    have he : 1-(b+1)*a=0 := by dsimp [a]; field_simp; ring
    rw [he] at hx
    apply hx.congr
    intro n; dsimp [err]; ring
  have bounded : ∀ᶠ n in atTop, |err n| ≤ 2+a := by
    filter_upwards [hu,hf.eventually hu,hcp,hs.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with n hn hfn hcn hn2
    have hprod := mul_nonneg hcn.le hfn
    dsimp [err]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have δ : 0 < (1-r)*(ε/2) := mul_pos (by linarith) (by linarith)
  have hsml := Metric.tendsto_nhds.mp herr _ δ
  have shrink (k : ℕ) : ∀ᶠ n in atTop, |err n| ≤ ε/2 + r^k*(2+a) := by
    induction k with
    | zero =>
      filter_upwards [bounded] with n hn
      rw [pow_zero,one_mul]; linarith
    | succ k ih =>
      filter_upwards [hf.eventually ih,hsml,hcr,hcp] with n hn hs' hr' hp'
      rw [Real.dist_eq,sub_zero] at hs'
      have triangle := abs_sub (err n+c n*err (f n)) (c n*err (f n))
      rw [add_sub_cancel_right,abs_mul,abs_of_pos hp'] at triangle
      have hmul := mul_le_mul hr'.le hn (abs_nonneg _) hr
      rw [pow_succ]; nlinarith only [triangle,hs',hmul]
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (2+a)
  rw [zero_mul] at hp
  obtain ⟨k,hk⟩ := (hp.eventually_lt_const (show (0:ℝ)<ε/2 by linarith)).exists
  filter_upwards [shrink k] with n hn
  rw [Real.dist_eq]
  change |err n| < ε
  linarith

private noncomputable def S (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((sInf {j : ℕ | Nat.totient^[j] k = 1} : ℕ) : ℝ)

private noncomputable def G (b : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^2 / S n + (b*n)^2 / S ⌊b*n⌋₊

private noncomputable def m (b : ℝ) (n : ℕ) : ℕ := ⌊b*n⌋₊

private lemma floor_scale {b : ℝ} (hb : 0<b) :
    Tendsto (fun n : ℕ => (m b n:ℝ)/n) atTop (𝓝 b) :=
  (tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop

private lemma floor_top {b : ℝ} (hb : 0<b) : Tendsto (m b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop)

private lemma log_scale {b : ℝ} (hb : 0<b) :
    Tendsto (fun n : ℕ => Real.log (m b n)/Real.log n) atTop (𝓝 1) := by
  have hlog := (floor_scale hb).log hb.ne'
  have h := hlog.div_atTop (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hx := h.add_const 1
  rw [zero_add] at hx
  apply hx.congr'
  filter_upwards [eventually_ge_atTop 2,(floor_top hb).eventually (eventually_ge_atTop 2)] with n hn hm
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  simp only [Function.comp_apply]
  rw [Real.log_div (by exact_mod_cast (show m b n ≠ 0 by omega)) (by exact_mod_cast (show n ≠ 0 by omega))]
  field_simp; ring


private theorem finish {b : ℝ} (hb : 0<b) (hb1 : b<1) (hpnt :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)*Real.log n/n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n-1) : ℝ)/((n:ℝ)*Real.log n)) atTop (𝓝 1))
    (hcount : Tendsto (fun n : ℕ => G b n/(Nat.primeCounting n:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n-1):ℝ)/S n) atTop (𝓝 (1/(1+b))) := by
  let u (n : ℕ) : ℝ := (n:ℝ)*Real.log n/S n
  let c (n : ℕ) : ℝ := b^2/(((m b n:ℝ)/n)*(Real.log (m b n)/Real.log n))
  have hc : Tendsto c atTop (𝓝 b) := by
    have hx := (tendsto_const_nhds (x:=b^2) (f:=atTop (α:=ℕ))).div
      ((floor_scale hb).mul (log_scale hb)) (show b*1≠0 by positivity)
    have he : b^2/(b*1)=b := by field_simp
    rw [he] at hx
    exact hx
  have hS (n : ℕ) : 0 ≤ S n := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hu : ∀ᶠ n in atTop, 0 ≤ u n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega)))) (hS n)
  have hπpos : ∀ᶠ n : ℕ in atTop, 0<Nat.primeCounting n :=
    Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)
  have hs := hcount.mul hpnt.1
  rw [one_mul] at hs
  have hsum : Tendsto (fun n => u n+c n*u (m b n)) atTop (𝓝 1) := by
    apply hs.congr'
    filter_upwards [eventually_ge_atTop 2,(floor_top hb).eventually (eventually_ge_atTop 2),hπpos] with n hn hm hπ
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hm0 : (m b n:ℝ) ≠ 0 := by exact_mod_cast (show m b n ≠ 0 by omega)
    have ln0 : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<n by omega))).ne'
    have lm0 : Real.log (m b n) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < (m b n) by omega))).ne'
    have hπ0 : (Nat.primeCounting n:ℝ)≠0 := by exact_mod_cast hπ.ne'
    change ((n:ℝ)^2 / S n + (b*n)^2 / S (m b n)) / (Nat.primeCounting n:ℝ) *
      ((Nat.primeCounting n:ℝ)*Real.log n/n) = _
    dsimp only [u,c]
    by_cases s1 : S n = 0 <;> by_cases s2 : S (m b n) = 0 <;>
      field_simp [s1,s2,hn0,hm0,ln0,lm0,hπ0]
  have huLim := dilation_limit hb hb1 (floor_top hb) hc hu hsum
  have hfinal := hpnt.2.mul huLim
  rw [one_mul] at hfinal
  apply hfinal.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have ln0 : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<n by omega))).ne'
  change _/((n:ℝ)*Real.log n) * ((n:ℝ)*Real.log n/S n) = _
  exact div_mul_div_cancel₀ (mul_ne_zero hn0 ln0)

/-- The classical prime number theorem, in counting and nth-prime forms. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)*Real.log n/n) atTop (𝓝 1) ∧
  Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n-1) : ℝ)/((n:ℝ)*Real.log n)) atTop (𝓝 1)

/-- Only the counting-function assertion of Bal and Bhatnagar. -/
def H2 : Prop := ∃ b : ℝ, 0<b ∧ b<1 ∧
  Tendsto (fun n : ℕ => G b n/(Nat.primeCounting n:ℝ)) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1903_09619.main := by
  intro hpnt h
  obtain ⟨b,hb,hb1,hcount⟩ := h
  exact ⟨b,hb,hb1,hcount,finish hb hb1 hpnt hcount⟩

end OMA.R_arxiv_1903_09619_R1
