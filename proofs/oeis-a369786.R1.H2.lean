import OMAReductions.R_oeis_a369786_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a369786.lean (author @manolosake)
-- The declarations below are copied verbatim from that merged proof (PR #123293), trimmed to the dependency closure
-- of its lemma SquareRow.intervals; the three SquareCard lemmas that the R1 reduction already declares are omitted.


-- Credit: @manolosake

namespace SquareStructure
open Polynomial OMA.S_oeis_a369786

private lemma rev_one : (1 : Polynomial ℕ).reverse = 1 := by
  simpa only [C_1] using (reverse_C (1:ℕ))

private lemma binomial_degree (k : ℕ) : (1+X^k : Polynomial ℕ).natDegree=k := by
  rw [add_comm,← C_1 (R:=ℕ),natDegree_X_pow_add_C]

private lemma binomial_reverse (k : ℕ) : (1+X^k : Polynomial ℕ).reverse=1+X^k := by
  have h : (X^k : Polynomial ℕ).reverse = 1 := by
    simpa [rev_one] using (reverse_mul_X_pow (1:Polynomial ℕ) k)
  calc
    (1+X^k : Polynomial ℕ).reverse = (C 1+X^k : Polynomial ℕ).reverse := by simp
    _ = _ := by rw [reverse_C_add,h]; simp [add_comm]

private lemma binomial_ne (k : ℕ) : (1+X^k : Polynomial ℕ) ≠ 0 := by
  intro hz
  have h := congrArg (fun f : Polynomial ℕ => f.eval 1) hz
  simpa using h

lemma rows (n : ℕ) : 6*(poly n).natDegree=n*(n+1)*(2*n+1) ∧ (poly n).reverse=poly n := by
  have nz (m : ℕ) : poly m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => binomial_ne (k^2))
  induction n with
  | zero => simp [poly,rev_one]
  | succ n ih =>
    have step : poly (n+1)=poly n*(1+X^((n+1)^2)) := by
      unfold poly
      rw [Finset.prod_Icc_succ_top (by omega)]
    rw [step,natDegree_mul (nz n) (binomial_ne _),binomial_degree,
      reverse_mul_of_domain,ih.2,binomial_reverse]
    constructor
    · nlinarith [ih.1]
    · rfl

end SquareStructure

namespace SquareCard
open OMA.S_oeis_a369786 Polynomial Finset Filter
open scoped Topology Asymptotics

end SquareCard

namespace SquareTilt
open Finset Set

/-- Mean divided by the number of summands. The sign convention uses positive t on the lower half. -/
noncomputable def mean {N : ℕ} (w : Fin N → ℝ) (t : ℝ) : ℝ :=
  (∑ i, w i / (1 + Real.exp (t*w i))) / (N:ℝ)

private lemma single_upper {t : ℝ} (ht : 0 < t) (u : ℝ) :
    u/(1+Real.exp (t*u)) ≤ 1/t := by
  apply (div_le_div_iff₀ (by positivity) ht).mpr
  nlinarith [Real.add_one_le_exp (t*u)]

private lemma single_lower {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u/2 - t/2 ≤ u/(1+Real.exp (t*u)) := by
  have hpos := Real.exp_pos (t*u)
  have hge : 1 ≤ Real.exp (t*u) := Real.one_le_exp (mul_nonneg ht hu)
  have hcmp : u/2*Real.exp (-(t*u)) ≤ u/(1+Real.exp (t*u)) := by
    rw [Real.exp_neg]
    field_simp
    rw [mul_comm u t]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hge)]
  have e := Real.add_one_le_exp (-(t*u))
  have mul := mul_le_mul_of_nonneg_left e (show 0 ≤ u/2 by positivity)
  have uu : u*u ≤ 1 := (mul_le_mul hu' hu' hu (by positivity)).trans_eq (one_mul 1)
  nlinarith [mul_le_mul_of_nonneg_left uu ht]

/-- An explicit compact interval for the exact saddle, uniform over all sample sizes and weights. -/
theorem saddle {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    {δ y : ℝ} (dpos : 0 < δ) (dsmall : δ ≤ 1)
    (low : δ ≤ y) (high : y ≤ mean w 0 - δ) :
    ∃ t ∈ Icc δ (1/δ), mean w t=y := by
  have Npos : (0:ℝ)<N := by exact_mod_cast hN
  have lo : mean w (1/δ) ≤ δ := by
    apply (div_le_iff₀ Npos).mpr
    have h : ∀ i : Fin N, w i / (1+Real.exp (1/δ*w i)) ≤ δ := fun i => by
      simpa using single_upper (one_div_pos.mpr dpos) (w i)
    calc
      _ ≤ ∑ _ : Fin N, δ := sum_le_sum (fun i _ => h i)
      _ = _ := by simp [mul_comm]
  have hi : mean w 0 - δ/2 ≤ mean w δ := by
    unfold mean
    apply (le_div_iff₀ Npos).mpr
    have h := sum_le_sum (s:=(univ : Finset (Fin N))) (fun i _ =>
      single_lower dpos.le (hw i).1 (hw i).2)
    rw [sum_sub_distrib] at h
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    simp only [zero_mul,Real.exp_zero,one_add_one_eq_two]
    field_simp
    linarith
  have d : δ ≤ 1/δ := (le_div_iff₀ dpos).mpr (by nlinarith [mul_le_mul dsmall dsmall dpos.le (by positivity : (0:ℝ)≤1)])
  have cont : Continuous (mean w) := by
    unfold mean
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact continuous_const.div (continuous_const.add (Real.continuous_exp.comp (continuous_id.mul continuous_const))) (fun x => by positivity)
  exact intermediate_value_Icc' d cont.continuousOn ⟨lo.trans low,by linarith⟩

end SquareTilt

namespace SquareFourier
open Real Complex

noncomputable def factor (p t : ℝ) : ℂ :=
  ((1-p : ℝ) : ℂ)+(p:ℂ)*Complex.exp ((t:ℂ)*Complex.I)

lemma norm_identity (p t : ℝ) :
    ‖factor p t‖^2=1-4*p*(1-p)*Real.sin (t/2)^2 := by
  have trig := Real.sin_sq_add_cos_sq t
  have half : Real.cos t = 1-2*Real.sin (t/2)^2 := by
    convert Real.cos_two_mul_eq_one_sub (t/2) using 1 <;> ring_nf
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [factor,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    zero_mul,mul_zero,sub_zero,add_zero,zero_add]
  calc
    _ = (1-p)^2 + 2*p*(1-p)*Real.cos t + p^2*(Real.sin t^2+Real.cos t^2) := by ring
    _ = _ := by rw [trig,half]; ring

lemma norm_bound (p t : ℝ) :
    ‖factor p t‖ ≤ Real.exp (-2*p*(1-p)*Real.sin (t/2)^2) := by
  let v := -2*p*(1-p)*Real.sin (t/2)^2
  have sqbound : ‖factor p t‖^2 ≤ (Real.exp v)^2 := by
    calc
      _ = 1 + 2*v := by rw [norm_identity]; dsimp [v]; ring
      _ ≤ Real.exp (2*v) := by linarith only [Real.add_one_le_exp (2*v)]
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp sqbound

lemma product_bound {I : Type*} (s : Finset I) (p t : I → ℝ) :
    ‖∏ i ∈ s, factor (p i) (t i)‖ ≤
      Real.exp (∑ i ∈ s, -2*p i*(1-p i)*Real.sin (t i/2)^2) := by
  rw [norm_prod,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_bound (p i) (t i))

end SquareFourier

namespace SquareArc

/-- No three consecutive square phases are all close to integral turns, uniformly away
from zero and the parity resonance at pi. -/
lemma separated_triple {δ t : ℝ} (hd : 0 < δ) (ht : δ ≤ t) (ht' : t ≤ Real.pi-δ)
    (x : ℝ) : ∃ j : Fin 3, ∀ m : ℤ, δ/3 ≤ |t*(x+(j.val:ℝ))^2 - 2*Real.pi*m| := by
  by_contra! bad
  obtain ⟨a,ha⟩ := bad (0 : Fin 3)
  obtain ⟨b,hb⟩ := bad (1 : Fin 3)
  obtain ⟨c,hc⟩ := bad (2 : Fin 3)
  norm_num at ha hb hc
  obtain ⟨la,ua⟩ := abs_lt.mp ha
  obtain ⟨lb,ub⟩ := abs_lt.mp hb
  obtain ⟨lc,uc⟩ := abs_lt.mp hc
  let z : ℤ := c-2*b+a
  have id : 2*t-2*Real.pi*(z:ℝ) =
      (t*(x+2)^2-2*Real.pi*c)-2*(t*(x+1)^2-2*Real.pi*b)+(t*x^2-2*Real.pi*a) := by
    dsimp [z]
    push_cast
    ring
  by_cases h : z ≤ 0
  · have zz : (z:ℝ) ≤ 0 := by exact_mod_cast h
    have v := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le zz
    linarith
  · have zz : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    have v := mul_le_mul_of_nonneg_left zz Real.pi_pos.le
    linarith

end SquareArc

namespace SquareArc
open Real Finset

lemma sin_away {x δ : ℝ} (h : ∀ m : ℤ, δ ≤ |x-2*Real.pi*m|) :
    δ/Real.pi ≤ |Real.sin (x/2)| := by
  let m : ℤ := round (x/(2*Real.pi))
  let e := x/2 - (m:ℝ)*Real.pi
  have close : |e| ≤ Real.pi/2 := by
    have a := abs_sub_round (x/(2*Real.pi))
    change |x/(2*Real.pi) - (m:ℝ)| ≤ 1/2 at a
    have scale := mul_le_mul_of_nonneg_right a Real.pi_pos.le
    rw [← abs_of_pos Real.pi_pos] at scale
    rw [← abs_mul] at scale
    rw [abs_of_pos Real.pi_pos] at scale
    have id : (x/(2*Real.pi)-(m:ℝ))*Real.pi=e := by dsimp [e]; field_simp
    rw [id] at scale
    linarith
  have far : δ ≤ 2*|e| := by
    have v := h m
    rwa [show x-2*Real.pi*(m:ℝ) = 2*e by dsimp [e];ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at v
  have e_sin : |Real.sin e| = |Real.sin (x/2)| := by
    dsimp [e]
    rw [Real.sin_sub_int_mul_pi,abs_mul,abs_zpow]
    norm_num
  have jordan := Real.mul_abs_le_abs_sin close
  rw [e_sin] at jordan
  calc
    _ ≤ (2*|e|)/Real.pi := (div_le_div_iff_of_pos_right Real.pi_pos).mpr far
    _ = 2/Real.pi*|e| := by ring
    _ ≤ _ := jordan

lemma triple_energy {δ t : ℝ} (hd : 0 < δ) (ht : δ ≤ t) (ht' : t ≤ Real.pi-δ)
    (x : ℝ) : (δ/(3*Real.pi))^2 ≤ ∑ j : Fin 3, Real.sin (t*(x+(j.val:ℝ))^2/2)^2 := by
  obtain ⟨j,h⟩ := separated_triple hd ht ht' x
  have sep := sin_away h
  have h' : δ/(3*Real.pi) ≤ |Real.sin (t*(x+(j.val:ℝ))^2/2)| := by
    convert sep using 1 <;> ring
  have pos : 0≤δ/(3*Real.pi) := by positivity
  have sq := sq_le_sq₀ pos (abs_nonneg _) |>.mpr h'
  rw [sq_abs] at sq
  exact sq.trans (Finset.single_le_sum (f:=fun j : Fin 3 => Real.sin (t*(x+(j.val:ℝ))^2/2)^2)
    (fun k _ => sq_nonneg _) (mem_univ j))

end SquareArc

namespace SquareArc
open Real Finset

private lemma phase_sq {t : ℝ} (ht : |t| ≤ Real.pi) :
    t^2/Real.pi^2 ≤ Real.sin (t/2)^2 := by
  have h := Real.mul_abs_le_abs_sin (x:=t/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have v : |t|/Real.pi ≤ |Real.sin (t/2)| := by
    calc
      _ = 2/Real.pi*(|t|/2) := by ring
      _ ≤ _ := h
  have vv := (sq_le_sq₀ (show 0≤|t|/Real.pi by positivity) (abs_nonneg _)).mpr v
  simpa [div_pow,sq_abs] using vv

lemma central_envelope {ι : Type*} (s : Finset ι) (p t : ι → ℝ)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) (ht : ∀ i ∈ s, |t i| ≤ Real.pi) :
    ‖∏ i ∈ s, SquareFourier.factor (p i) (t i)‖ ≤
      Real.exp (-(2/Real.pi^2) * (∑ i ∈ s,p i*(1-p i)*(t i)^2)) := by
  apply (SquareFourier.product_bound s p t).trans
  apply Real.exp_le_exp.mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have v := phase_sq (ht i hi)
  have w := mul_le_mul_of_nonneg_left v (mul_nonneg (hp i hi).1 (sub_nonneg.mpr (hp i hi).2))
  calc
    _ = -2 * (p i*(1-p i)*Real.sin (t i/2)^2) := by ring
    _ ≤ -2 * (p i*(1-p i)*((t i)^2/Real.pi^2)) := by linarith only [w]
    _ = _ := by ring

lemma many_triples {δ t : ℝ} (hd : 0 < δ) (ht : δ ≤ t) (ht' : t ≤ Real.pi-δ)
    (x : ℝ) (n : ℕ) : (n:ℝ)*(δ/(3*Real.pi))^2 ≤
      ∑ j ∈ range (3*n), Real.sin (t*(x+(j:ℝ))^2/2)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,Nat.cast_succ,add_mul,one_mul]
    apply add_le_add ih
    have h := triple_energy hd ht ht' (x+(3*n:ℕ))
    have tr := Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.sin (t*(x+((3*n:ℕ):ℝ)+(j:ℝ))^2/2)^2) 3
    rw [tr] at h
    simpa only [Nat.cast_add,add_assoc] using h

lemma middle_energy {δ t : ℝ} (hd : 0 < δ) (ht : δ ≤ t) (ht' : t ≤ Real.pi-δ)
    (x : ℝ) (n : ℕ) : ((n/3:ℕ):ℝ)*(δ/(3*Real.pi))^2 ≤
      ∑ j ∈ range n, Real.sin (t*(x+(j:ℝ))^2/2)^2 := by
  apply (many_triples hd ht ht' x (n/3)).trans
  apply sum_le_sum_of_subset_of_nonneg
  · apply range_mono
    omega
  · intro i _ _
    positivity

end SquareArc

namespace SquareInvert
open Polynomial MeasureTheory AddCircle

private lemma wave_pow {T : ℝ} (x : AddCircle T) (k : ℕ) :
    (fourier 1 x)^k = fourier (k:ℤ) x := by
  induction k with
  | zero => simp only [pow_zero,Nat.cast_zero,fourier_zero]
  | succ k ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]

/-- Exact Fourier extraction on an arbitrary circle for any finite tilted coefficient row. -/
lemma extract {T : ℝ} [Fact (0<T)] (P : Polynomial ℂ) (r : ℂ) (j : ℕ) :
    fourierCoeff (fun x : AddCircle T => P.eval (r*fourier 1 x)) (j:ℤ) =
      P.coeff j * r^j := by
  have integ (Q : Polynomial ℂ) :
      Integrable (fun x : AddCircle T => Q.eval (r*fourier 1 x)) haarAddCircle := by
    have h : Continuous (fun x : AddCircle T => Q.eval (r*fourier 1 x)) :=
      Q.continuous.comp (continuous_const.mul (fourier 1).continuous)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have add := congrFun (fourierCoeff.add (integ P) (integ Q)) (j:ℤ)
    simp only [eval_add,coeff_add,add_mul]
    exact add.trans (congrArg₂ HAdd.hAdd hP hQ)
  | monomial k c =>
    simp only [eval_monomial,mul_pow,wave_pow,←mul_assoc]
    rw [fourierCoeff.const_mul]
    have e := congrFun (fourierCoeff_fourier (T:=T) (k:ℤ)) (j:ℤ)
    rw [e,coeff_monomial]
    by_cases h : k=j
    · subst k
      simp
    · simp [h,Pi.single_apply,Ne.symm h]

end SquareInvert

namespace SquareGaussian
open Finset Complex

noncomputable def quadratic (v : ℝ) : ℂ := 1+(v:ℂ)*I-(v:ℂ)^2/2

noncomputable def centered (p t : ℝ) : ℂ :=
  ((1-p : ℝ):ℂ)*exp (((-p*t:ℝ):ℂ)*I)+(p:ℂ)*exp ((((1-p)*t:ℝ):ℂ)*I)

private lemma quadratic_error {v : ℝ} (h : |v|≤1) :
    ‖exp ((v:ℂ)*I) - quadratic v‖ ≤ |v|^3 := by
  have hv : ‖(v:ℂ)*I‖=|v| := by simp
  have e := Complex.exp_bound (x:=(v:ℂ)*I) (hv.trans_le h) (n:=3) (by decide)
  have hsum : (∑ m ∈ range 3, ((v:ℂ)*I)^m/(m.factorial:ℂ)) = quadratic v := by
    norm_num [sum_range_succ,Nat.factorial,quadratic,mul_pow,Complex.I_sq]
    ring
  rw [hsum,hv] at e
  norm_num [Nat.factorial] at e
  nlinarith [pow_nonneg (abs_nonneg v) 3]

lemma centered_cubic_error {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) :
    ‖centered p t - (1-((p*(1-p)*t^2/2 : ℝ):ℂ))‖ ≤ |t|^3 := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have hq' : 1-p ≤ 1 := by linarith [hp.1]
  have v : |-p*t| ≤ |t| := by
    rw [abs_mul,abs_neg,abs_of_nonneg hp.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hp.2
  have w : |(1-p)*t| ≤ |t| := by
    rw [abs_mul,abs_of_nonneg hq]
    exact mul_le_of_le_one_left (abs_nonneg _) hq'
  have q0 := (quadratic_error (v.trans ht)).trans (pow_le_pow_left₀ (abs_nonneg _) v 3)
  have q1 := (quadratic_error (w.trans ht)).trans (pow_le_pow_left₀ (abs_nonneg _) w 3)
  have id : centered p t - (1-((p*(1-p)*t^2/2 : ℝ):ℂ)) =
      ((1-p:ℝ):ℂ)*(exp (((-p*t:ℝ):ℂ)*I)-quadratic (-p*t)) +
      (p:ℂ)*(exp ((((1-p)*t:ℝ):ℂ)*I)-quadratic ((1-p)*t)) := by
    unfold centered quadratic
    push_cast
    ring
  rw [id]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1,abs_of_nonneg hq]
  nlinarith [mul_le_mul_of_nonneg_left q0 hq,mul_le_mul_of_nonneg_left q1 hp.1]

lemma centered_norm (p t : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : ‖centered p t‖ ≤ 1 := by
  unfold centered
  apply (norm_add_le _ _).trans
  simp [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    abs_of_nonneg hp.1]
  rw [show (1-(p:ℂ)) = ((1-p:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.2)]
  linarith

/-- A telescoping estimate for the error of a finite product of complex contractions. -/
lemma product_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖≤1) (hg : ∀ i, ‖g i‖≤1) :
    ‖(∏ i ∈ s,f i)-(∏ i ∈ s,g i)‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    let F := ∏ i ∈ s, f i
    let G := ∏ i ∈ s, g i
    have id : f a * F - g a * G = (f a-g a)*G + f a*(F-G) := by ring
    change ‖f a * F - g a * G‖ ≤ _
    rw [id]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have hG : ‖G‖ ≤ 1 := by
      rw [show ‖G‖=∏ i ∈ s, ‖g i‖ by simp [G]]
      exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hg i)
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hG)
      ((mul_le_of_le_one_left (norm_nonneg _) (hf a)).trans ih)

/-- Uniform comparison of one centered factor with its Gaussian characteristic function. -/
lemma single_gaussian {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) :
    ‖centered p t-(Real.exp (-(p*(1-p)*t^2/2)):ℂ)‖ ≤ 2*|t|^3 := by
  let v := p*(1-p)*t^2/2
  have hv : 0 ≤ v := by dsimp [v]; positivity [hp.1,sub_nonneg.mpr hp.2]
  have pq : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg p,hp.2]
  have t2 : t^2 ≤ 1 := by nlinarith [sq_abs t,mul_le_mul ht ht (abs_nonneg _) (by positivity : (0:ℝ)≤1)]
  have vbound : v ≤ t^2 := by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_right pq (sq_nonneg t)]
  have v1 := vbound.trans t2
  have q := Real.norm_exp_sub_one_sub_id_le (x:=-v) (by simpa [Real.norm_eq_abs,abs_of_nonneg hv] using v1)
  have er : ‖(1-(v:ℂ))-(Real.exp (-v):ℂ)‖ ≤ v^2 := by
    rw [show 1-(v:ℂ)-(Real.exp (-v):ℂ)=((-(Real.exp (-v)-1- -v):ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,abs_neg]
    simpa [Real.norm_eq_abs,abs_of_nonneg hv] using q
  have v3 : v^2 ≤ |t|^3 := by
    calc
      _ ≤ (t^2)^2 := pow_le_pow_left₀ hv vbound 2
      _ = |t|^3*|t| := by rw [←sq_abs t]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  have h := centered_cubic_error hp ht
  change ‖centered p t-(1-(v:ℂ))‖≤|t|^3 at h
  change ‖centered p t-(Real.exp (-v):ℂ)‖ ≤ _
  have tri := dist_triangle (centered p t) (1-(v:ℂ)) (Real.exp (-v):ℂ)
  simp only [dist_eq_norm] at tri
  linarith [er.trans v3]

lemma product_gaussian {ι : Type*} (s : Finset ι) (p t : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (ht : ∀ i ∈ s, |t i|≤1) :
    ‖(∏ i ∈ s, centered (p i) (t i)) -
      (Real.exp (∑ i ∈ s, -(p i*(1-p i)*(t i)^2/2)) : ℂ)‖ ≤ 2*∑ i ∈ s, |t i|^3 := by
  let g (i : ι) : ℂ := Real.exp (-(p i*(1-p i)*(t i)^2/2))
  have hg (i : ι) : ‖g i‖ ≤ 1 := by
    change ‖((Real.exp (-(p i*(1-p i)*(t i)^2/2)):ℝ):ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)) (sq_nonneg _)) (by norm_num)
  have id : (Real.exp (∑ i ∈ s, -(p i*(1-p i)*(t i)^2/2)) : ℂ) = ∏ i ∈ s,g i := by
    rw [Real.exp_sum]
    exact map_prod Complex.ofRealHom _ _
  rw [id,mul_sum]
  exact (product_error s _ g (fun i => centered_norm _ _ (hp i)) hg).trans
    (sum_le_sum fun i hi => single_gaussian (hp i) (ht i hi))

end SquareGaussian

namespace SquareDistribution
open Polynomial OMA.S_oeis_a369786 AddCircle Finset

private lemma tilt_factor (R : ℝ) (hR : 0 ≤ R) (z : ℂ) :
    (((1-R/(1+R):ℝ):ℂ) + ((R/(1+R):ℝ):ℂ)*z) = (1+(R:ℂ)*z)/(1+(R:ℂ)) := by
  have den : (1+(R:ℂ))≠0 := by exact_mod_cast (show 1+R≠0 by linarith)
  push_cast
  field_simp
  ring

/-- Coefficient extraction for the actual square-subset polynomial under a positive exponential tilt. -/
theorem tilted_masses {T : ℝ} [Fact (0<T)] (n j : ℕ) (r : ℝ) (hr : 0 < r) :
    let Z : ℂ := ∏ k ∈ Icc 1 n, (1+(r:ℂ)^(k^2))
    let p (k : ℕ) := r^(k^2)/(1+r^(k^2))
    fourierCoeff (fun x : AddCircle T => ∏ k ∈ Icc 1 n,
      (((1-p k:ℝ):ℂ)+(p k:ℂ)*(fourier 1 x)^(k^2))) (j:ℤ) =
       ((poly n).coeff j : ℂ)*(r:ℂ)^j/Z := by
  dsimp only
  let P := (poly n).map (Nat.castRingHom ℂ)
  let Z : ℂ := ∏ k ∈ Icc 1 n, (1+(r:ℂ)^(k^2))
  have expr (x : AddCircle T) :
      (∏ k ∈ Icc 1 n, (((1-r^(k^2)/(1+r^(k^2)) : ℝ):ℂ)+
        ((r^(k^2)/(1+r^(k^2)) : ℝ):ℂ)*(fourier 1 x)^(k^2))) =
        Z⁻¹ * P.eval ((r:ℂ)*fourier 1 x) := by
    have h : (∏ k ∈ Icc 1 n, (((1-r^(k^2)/(1+r^(k^2)) : ℝ):ℂ)+
          ((r^(k^2)/(1+r^(k^2)) : ℝ):ℂ)*(fourier 1 x)^(k^2))) =
        ∏ k ∈ Icc 1 n, (1+(r:ℂ)^(k^2)*(fourier 1 x)^(k^2))/(1+(r:ℂ)^(k^2)) := by
      apply prod_congr rfl
      intro k _
      simpa only [Complex.ofReal_pow] using tilt_factor (r^(k^2)) (by positivity) ((fourier 1 x)^(k^2))
    rw [h,prod_div_distrib]
    have ev : P.eval ((r:ℂ)*fourier 1 x) = ∏ k ∈ Icc 1 n, (1+(r:ℂ)^(k^2)*(fourier 1 x)^(k^2)) := by
      simp [P,poly,Polynomial.map_prod,Polynomial.eval_prod,mul_pow]
    rw [ev,div_eq_mul_inv,mul_comm]
  rw [funext expr,fourierCoeff.const_mul,SquareInvert.extract]
  have pc : P.coeff j = ((poly n).coeff j:ℂ) := by simp [P,Polynomial.coeff_map]
  rw [pc]
  change Z⁻¹ * ((((poly n).coeff j:ℕ):ℂ)*(r:ℂ)^j) = ((poly n).coeff j:ℂ)*(r:ℂ)^j/Z
  ring

end SquareDistribution

namespace SquareArc
open Real Finset

noncomputable def energy (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, Real.sin (t*(1+(i:ℝ))^2/2)^2

private lemma block {n m : ℕ} {t b : ℝ} (f : ℕ → ℕ) (inj : Function.Injective f)
    (fits : ∀ i < m, f i < n)
    (each : ∀ i < m, b ≤ Real.sin (t*(1+(f i:ℝ))^2/2)^2) :
    (m:ℝ)*b ≤ energy n t := by
  classical
  let g (i : ℕ) := Real.sin (t*(1+(i:ℝ))^2/2)^2
  calc
    _ = ∑ _i ∈ range m, b := by simp
    _ ≤ ∑ i ∈ range m, g (f i) := sum_le_sum (fun i hi => each i (mem_range.mp hi))
    _ = ∑ j ∈ (range m).image f, g j := (sum_image (fun _ _ _ _ eq => inj eq)).symm
    _ ≤ energy n t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (fits i (mem_range.mp hi))
      · intro i _ _
        dsimp [g]; positivity

private lemma low_phase {v : ℝ} (hv : 1/4 ≤ v) (hv' : v ≤ 1) :
    (1/(4*Real.pi))^2 ≤ Real.sin (v/2)^2 := by
  have vp : 0 ≤ v := by linarith
  have h := Real.mul_abs_le_abs_sin (x:=v/2)
    (by rw [abs_of_nonneg (by positivity : 0 ≤ v/2)]; linarith [Real.pi_gt_three])
  rw [abs_of_nonneg (by positivity : 0 ≤ v/2)] at h
  have h' : 1/(4*Real.pi) ≤ 2/Real.pi*(v/2) := by
    field_simp
    linarith
  simpa only [sq_abs] using (sq_le_sq₀ (show 0 ≤ 1/(4*Real.pi) by positivity)
    (abs_nonneg _)).mpr (h'.trans h)

/-- A block of m consecutive squares with phases between a quarter and one radian. -/
lemma low_energy {n m : ℕ} {t s : ℝ} (hs : 0 < s) (htt : t*s^2=1)
    (hm : 4*(m:ℝ) ≤ s) (hn : s ≤ (n:ℝ)) :
    (m:ℝ)*(1/(4*Real.pi))^2 ≤ energy n t := by
  let a := ⌊s/2⌋₊
  have al : (a:ℝ) ≤ s/2 := Nat.floor_le (by positivity)
  have au : s/2 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have tp : 0 < t := pos_of_mul_pos_left (htt.symm ▸ zero_lt_one) (sq_nonneg _)
  have ks (i : ℕ) (hi : i < m) : s/2 ≤ 1+((a+i:ℕ):ℝ) ∧ 1+((a+i:ℕ):ℝ) ≤ s := by
    have hr : (i:ℝ)+1 ≤ m := by exact_mod_cast (show i+1 ≤ m by omega)
    push_cast
    constructor <;> linarith [show 0 ≤ (i:ℝ) by positivity]
  apply block (fun i => a+i) (fun _ _ h => Nat.add_left_cancel h)
  · intro i hi
    have k := (ks i hi).2.trans hn
    have kr : ((a+i:ℕ):ℝ)+1 ≤ n := by linarith
    have kn : a+i+1 ≤ n := by exact_mod_cast kr
    omega
  · intro i hi
    obtain ⟨kl,ku⟩ := ks i hi
    have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ s/2 by positivity) kl 2) tp.le
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ 1+((a+i:ℕ):ℝ) by positivity) ku 2) tp.le
    apply low_phase <;> nlinarith only [l,u,htt]

private lemma parity_phase (i : ℕ) {t : ℝ}
    (he : (Real.pi-t)*((2*i+1:ℕ):ℝ)^2 ∈ Set.Icc (0:ℝ) 1) :
    (1:ℝ)/2 ≤ Real.sin (t*((2*i+1:ℕ):ℝ)^2/2)^2 := by
  let k := 2*i+1
  let e := (Real.pi-t)*(k:ℝ)^2
  have he' : e ∈ Set.Icc (0:ℝ) 1 := he
  have cp := Real.cos_nonneg_of_mem_Icc (x:=e)
    (show e ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [he'.1, Real.pi_pos], by linarith [he'.2,Real.pi_gt_three]⟩)
  have oddk : Odd k := ⟨i,rfl⟩
  have cosid : Real.cos (t*(k:ℝ)^2) = -Real.cos e := by
    have arg : t*(k:ℝ)^2 = (((k^2:ℕ):ℝ)*Real.pi-e) := by dsimp [e];push_cast;ring
    rw [arg,Real.cos_nat_mul_pi_sub,(oddk.pow (n:=2)).neg_one_pow,neg_one_mul]
  have h := Real.cos_two_mul_eq_one_sub (t*(k:ℝ)^2/2)
  rw [show 2*(t*(k:ℝ)^2/2)=t*(k:ℝ)^2 by ring, cosid] at h
  change 1/2 ≤ Real.sin (t*(k:ℝ)^2/2)^2
  linarith

/-- The odd squares stay near the odd multiples of pi on the parity arc. -/
lemma high_energy {n m : ℕ} {t : ℝ} (hn : 2*m ≤ n) (ht : t ≤ Real.pi)
    (hnarrow : (Real.pi-t)*(2*(m:ℝ))^2 ≤ 1) :
    (m:ℝ)*((1:ℝ)/2) ≤ energy n t := by
  apply block (fun i => 2*i) (fun x y h => by change 2*x=2*y at h; omega)
  · intro i hi; change 2*i<n; omega
  · intro i hi
    have k : ((2*i+1:ℕ):ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show 2*i+1 ≤ 2*m by omega)
    have bound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ ((2*i+1:ℕ):ℝ) by positivity) k 2) (sub_nonneg.mpr ht)
    have res := parity_phase i (t:=t) ⟨mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _),bound.trans hnarrow⟩
    convert res using 1 <;> push_cast <;> ring_nf

end SquareArc

namespace SquareArc
open Real Finset

/-- An explicit minor-arc estimate, uniform from 1/n² up to pi.
Any m with 3m⁵ ≤ n is admissible. -/
theorem tail_energy {n m : ℕ} {t : ℝ} (hm : 1 ≤ m) (hn : 3*m^5 ≤ n)
    (tp : 0 < t) (lo : 1 ≤ t*(n:ℝ)^2) (hi : t ≤ Real.pi) :
    (m:ℝ)/(2304*Real.pi^2) ≤ energy n t := by
  let M : ℝ := m
  let δ : ℝ := 1/(16*M^2)
  have mp : 0 < M := by dsimp [M]; exact_mod_cast (show 0 < m by omega)
  have dp : 0 < δ := by dsimp [δ]; positivity
  have dt : δ*(16*M^2)=1 := by dsimp [δ]; field_simp
  have t4 : 2*m ≤ n := by
    have a : m^1 ≤ m^5 := Nat.pow_le_pow_right (by omega) (by decide)
    simp only [pow_one] at a
    omega
  change M/(2304*Real.pi^2) ≤ _
  by_cases small : t ≤ δ
  · let s := Real.sqrt (1/t)
    have sp : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have st : t*s^2=1 := by dsimp [s]; rw [Real.sq_sqrt (by positivity)]; field_simp
    have sn : s ≤ (n:ℝ) := by
      by_contra! h
      have v := mul_lt_mul_of_pos_left ((sq_lt_sq₀ (by positivity) sp.le).mpr h) tp
      linarith
    have sm : 4*M ≤ s := by
      by_contra! h
      have v := mul_lt_mul_of_pos_left ((sq_lt_sq₀ sp.le (by positivity)).mpr h) tp
      have u := mul_le_mul_of_nonneg_right small (show 0 ≤ 16*M^2 by positivity)
      nlinarith only [v,u,st,dt]
    apply le_trans _ (low_energy sp st sm sn)
    change M/(2304*Real.pi^2) ≤ M*(1/(4*Real.pi))^2
    field_simp
    linarith
  · by_cases mid : t ≤ Real.pi-δ
    · have count : (m:ℝ)^5 ≤ ((n/3:ℕ):ℝ) := by
        exact_mod_cast (show m^5 ≤ n/3 by omega)
      have midb := middle_energy dp (le_of_not_ge small) mid 1 n
      apply le_trans _ midb
      have f := mul_le_mul_of_nonneg_right count (sq_nonneg (δ/(3*Real.pi)))
      change M^5*(δ/(3*Real.pi))^2 ≤ _ at f
      apply le_trans _ f
      dsimp [δ]
      field_simp
      ring_nf
      exact le_rfl
    · have d : Real.pi-t ≤ δ := by linarith
      have w := mul_le_mul_of_nonneg_right d (show 0 ≤ 16*M^2 by positivity)
      have nb : (Real.pi-t)*(2*M)^2 ≤ 1 := by
        have nn := mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg M)
        nlinarith only [w,dt,nn]
      apply le_trans _ (high_energy t4 hi nb)
      change M/(2304*Real.pi^2) ≤ M*(1/2)
      apply (div_le_iff₀ (by positivity)).mpr
      have πsq : (1:ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
      nlinarith only [mul_le_mul_of_nonneg_left πsq mp.le, mp.le]

end SquareArc

namespace SquareArc
open Finset Real Filter
open scoped Topology

def blockSize (n : ℕ) : ℕ := Nat.nthRoot 5 (n/3)

lemma block_fits (n : ℕ) : 3*(blockSize n)^5 ≤ n := by
  have h : (blockSize n)^5 ≤ n/3 := (Nat.le_nthRoot_iff (by decide : (5:ℕ)≠0)).mp
    (show blockSize n ≤ blockSize n from le_rfl)
  omega

lemma block_limit : Tendsto blockSize atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [eventually_ge_atTop (3*x^5)] with n hn
  apply (Nat.le_nthRoot_iff (by decide : (5:ℕ)≠0)).mpr
  omega

lemma row_upper {n : ℕ} (h : 1 ≤ blockSize n) : n ≤ 96*(blockSize n)^5 := by
  let m := blockSize n
  have v : n/3 < (m+1)^5 := (Nat.nthRoot_lt_iff (by decide : (5:ℕ)≠0)).mp
    (show blockSize n < m+1 by dsimp [m];omega)
  have hm : m+1 ≤ 2*m := by change 1 ≤ m at h;omega
  have hp := Nat.pow_le_pow_left hm 5
  rw [mul_pow] at hp
  norm_num only [Nat.reducePow] at hp
  change n ≤ 96*m^5
  omega

/-- Exponential decay in the block size beats every fixed power of the row length. -/
lemma rapid_decay (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n:ℝ)^d * Real.exp (-b*(blockSize n:ℝ))) atTop (𝓝 0) := by
  have bscale : Tendsto (fun n : ℕ => (blockSize n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp block_limit
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((5*d:ℕ):ℝ) b hb).comp bscale
  have hu : Tendsto (fun n : ℕ => (96:ℝ)^d*((blockSize n:ℝ)^(5*d)*Real.exp (-b*(blockSize n:ℝ))))
      atTop (𝓝 0) := by
    have v := hlim.const_mul ((96:ℝ)^d)
    simp only [Function.comp_apply,Real.rpow_natCast,mul_zero] at v
    exact v
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) _ hu
  filter_upwards [(tendsto_atTop.mp block_limit 1)] with n hn
  have r : (n:ℝ) ≤ 96*(blockSize n:ℝ)^5 := by exact_mod_cast row_upper hn
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) r d) (Real.exp_pos (-b*(blockSize n:ℝ))).le
  simpa only [mul_pow,←pow_mul,mul_assoc] using p

lemma energy_even (n : ℕ) (t : ℝ) : energy n |t| = energy n t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht]
    simp [energy,neg_mul,neg_div]

lemma uniform_minor_arc {n : ℕ} (hn : 1 ≤ blockSize n) {t : ℝ}
    (lo : 1 ≤ |t| *(n:ℝ)^2) (hi : |t| ≤ Real.pi) :
    (blockSize n:ℝ)/(2304*Real.pi^2) ≤ energy n t := by
  rw [←energy_even n t]
  apply tail_energy hn (block_fits n) _ lo hi
  by_contra! h
  have z := le_antisymm h (abs_nonneg t)
  rw [z,zero_mul] at lo
  norm_num at lo

/-- Uniform decay for the product of the actual Bernoulli factors. -/
lemma product_minor_arc {n : ℕ} (hn : 1 ≤ blockSize n) (p : ℕ → ℝ)
    {q t : ℝ} (hq : 0 < q) (prob : ∀ i < n, q ≤ p i*(1-p i))
    (lo : 1 ≤ |t| *(n:ℝ)^2) (hi : |t| ≤ Real.pi) :
    ‖∏ i ∈ range n, SquareFourier.factor (p i) (t*(1+(i:ℝ))^2)‖ ≤
      Real.exp (-(2*q/(2304*Real.pi^2))*(blockSize n:ℝ)) := by
  apply (SquareFourier.product_bound _ _ _).trans
  apply Real.exp_le_exp.mpr
  have sum : (∑ i ∈ range n,-2*p i*(1-p i)*Real.sin (t*(1+(i:ℝ))^2/2)^2) ≤
      (-2*q)*energy n t := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have w := mul_le_mul_of_nonneg_right (prob i (mem_range.mp hi)) (sq_nonneg (Real.sin (t*(1+(i:ℝ))^2/2)))
    linarith only [w]
  apply sum.trans
  have e := mul_le_mul_of_nonpos_left (uniform_minor_arc hn lo hi) (show -2*q ≤ 0 by linarith)
  convert e using 1 <;> ring

end SquareArc

namespace SquareIntegral
open Finset Complex Real OMA.S_oeis_a369786 AddCircle MeasureTheory

noncomputable def wave (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*I)

private lemma wave_add (x y : ℝ) : wave (x+y) = wave x*wave y := by
  simp only [wave,Complex.ofReal_add,add_mul,Complex.exp_add]

private lemma wave_nat_mul (x : ℝ) (k : ℕ) : (wave x)^k = wave ((k:ℝ)*x) := by
  induction k with
  | zero => simp [wave]
  | succ k ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,wave_add]

private lemma circle_wave (z : ℤ) (x : ℝ) :
    fourier z (x : AddCircle (2*Real.pi)) = wave ((z:ℝ)*x) := by
  rw [fourier_coe_apply]
  apply congrArg Complex.exp
  push_cast
  field_simp

lemma centered_as_factor (p x : ℝ) :
    SquareGaussian.centered p x = wave (-p*x)*SquareFourier.factor p x := by
  have h : wave ((1-p)*x) = wave (-p*x)*wave x := by
    rw [← wave_add]; congr 1; ring
  change ((1-p:ℝ):ℂ)*wave (-p*x)+(p:ℂ)*wave ((1-p)*x)=
    wave (-p*x)*(((1-p:ℝ):ℂ)+(p:ℂ)*wave x)
  rw [h]; ring

lemma prod_centered {ι : Type*} (s : Finset ι) (p w : ι → ℝ) (t : ℝ) :
    (∏ i ∈ s, SquareGaussian.centered (p i) (t*w i)) =
    wave (-(∑ i ∈ s, p i * w i)*t) * ∏ i ∈ s, SquareFourier.factor (p i) (t*w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wave]
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha,ih,centered_as_factor]
    rw [show -(p a*w a+∑ i ∈ s,p i*w i)*t = -p a*(t*w a)+(-(∑ i ∈ s,p i*w i)*t) by ring,wave_add]
    ring

/-- Fourier inversion on the real frequency interval for the actual OEIS polynomial. -/
theorem masses (n j : ℕ) (r : ℝ) (hr : 0 < r) (p : ℕ → ℝ)
    (hp : ∀ k, p k = r^(k^2)/(1+r^(k^2))) :
    (1/(2*Real.pi) : ℝ) • (∫ θ in -Real.pi..Real.pi,
      wave (-(j:ℝ)*θ)*∏ k ∈ Icc 1 n, SquareFourier.factor (p k) (θ*(k:ℝ)^2)) =
      ((poly n).coeff j:ℂ)*(r:ℂ)^j/∏ k ∈ Icc 1 n, (1+(r:ℂ)^(k^2)) := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  have h := SquareDistribution.tilted_masses (T:=2*Real.pi) n j r hr
  dsimp only at h
  simp_rw [← hp] at h
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),show -Real.pi+2*Real.pi=Real.pi by ring] at h
  refine Eq.trans ?_ h
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [circle_wave]
  simp only [Int.cast_neg,Int.cast_natCast,smul_eq_mul]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [circle_wave]
  simp only [Int.cast_one,one_mul,wave_nat_mul]
  unfold SquareFourier.factor
  change ((1-p k:ℝ):ℂ)+(p k:ℂ)*wave (θ*(k:ℝ)^2) =
    ((1-p k:ℝ):ℂ)+(p k:ℂ)*wave (((k^2:ℕ):ℝ)*θ)
  rw [Nat.cast_pow,mul_comm θ]

end SquareIntegral

namespace SquareRow
open Finset Real Filter Complex
open scoped Topology

noncomputable def w (i : ℕ) : ℝ := (1+(i:ℝ))^2
noncomputable def variance (n : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, p i*(1-p i)*(w i)^2
noncomputable def sigma (n : ℕ) (p : ℕ → ℝ) : ℝ := Real.sqrt (variance n p)
noncomputable def chi (n : ℕ) (p : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∏ i ∈ range n, SquareGaussian.centered (p i) (t*w i)

lemma weight_le {n i : ℕ} (hi : i < n) : w i ≤ (n:ℝ)^2 := by
  have a : 1+(i:ℝ) ≤ n := by exact_mod_cast (show 1+i ≤ n by omega)
  exact pow_le_pow_left₀ (by positivity) a 2

lemma fourth_sum (n : ℕ) : (n:ℝ)^5 ≤ 5*∑ i ∈ range n, (w i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    dsimp [w] at ih ⊢
    nlinarith [sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3,
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4,Nat.cast_nonneg (α:=ℝ) n]

lemma variance_lower (n : ℕ) (p : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hp : ∀ i < n, q ≤ p i*(1-p i)) :
    q*(n:ℝ)^5 ≤ 5*variance n p := by
  have h := mul_le_mul_of_nonneg_left (fourth_sum n) hq
  have s : q*∑ i ∈ range n, (w i)^2 ≤ variance n p := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hp i (mem_range.mp hi)) (sq_nonneg _)
  linarith only [s,h]

lemma variance_upper (n : ℕ) (p : ℕ → ℝ) : variance n p ≤ (n:ℝ)^5 := by
  calc
    _ ≤ ∑ _i ∈ range n, ((n:ℝ)^2)^2 := by
      apply sum_le_sum
      intro i hi
      have pq : p i*(1-p i) ≤ 1 := by nlinarith [sq_nonneg (p i-1/2)]
      apply (mul_le_of_le_one_left (sq_nonneg _) pq).trans
      exact pow_le_pow_left₀ (sq_nonneg _) (weight_le (mem_range.mp hi)) 2
    _ = _ := by simp; ring

lemma sigma_pos {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hp : ∀ i < n, q ≤ p i*(1-p i)) : 0 < sigma n p := by
  apply Real.sqrt_pos.mpr
  have h := variance_lower n p hq.le hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have v : 0 < q*(n:ℝ)^5 := by positivity
  linarith

lemma sigma_sq (n : ℕ) (p : ℕ → ℝ) (hp : 0 ≤ variance n p) :
    (sigma n p)^2=variance n p := Real.sq_sqrt hp

lemma sigma_upper {n : ℕ} (hn : 1 ≤ n) (p : ℕ → ℝ) : sigma n p ≤ (n:ℝ)^3 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply (variance_upper n p).trans
  calc
    _ ≤ (n:ℝ)^6 := pow_le_pow_right₀ hn' (by decide)
    _ = _ := by ring

private lemma wave_norm (x : ℝ) : ‖SquareIntegral.wave x‖=1 := by
  simp [SquareIntegral.wave,Complex.norm_exp,Complex.mul_re]

lemma norm_chi (n : ℕ) (p : ℕ → ℝ) (t : ℝ) :
    ‖chi n p t‖= ‖∏ i ∈ range n, SquareFourier.factor (p i) (t*w i)‖ := by
  simp only [chi,SquareIntegral.prod_centered,norm_mul,wave_norm,one_mul]

lemma central {n : ℕ} (p : ℕ → ℝ) {t : ℝ}
    (hp : ∀ i < n, p i ∈ Set.Icc (0:ℝ) 1) (ht : |t| *(n:ℝ)^2 ≤ 1) :
    ‖chi n p t‖ ≤ Real.exp (-(2/Real.pi^2)*(variance n p*t^2)) := by
  rw [norm_chi]
  have h := SquareArc.central_envelope (range n) p (fun i => t*w i)
    (fun i hi => hp i (mem_range.mp hi)) (fun i hi => by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ w i from sq_nonneg _)]
      have b := mul_le_mul_of_nonneg_left (weight_le (mem_range.mp hi)) (abs_nonneg t)
      linarith [Real.pi_gt_three])
  convert h using 2
  simp only [variance,sum_mul]
  apply congrArg (fun x : ℝ => -(2/Real.pi^2)*x)
  apply sum_congr rfl
  intro i _
  ring

lemma gaussian {n : ℕ} (p : ℕ → ℝ) {t : ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (ht : |t| *(n:ℝ)^2 ≤ 1) :
    ‖chi n p t-(Real.exp (-(variance n p*t^2)/2):ℂ)‖ ≤
      2*(n:ℝ)*(|t| *(n:ℝ)^2)^3 := by
  have phase (i : ℕ) (hi : i ∈ range n) : |t*w i| ≤ |t| *(n:ℝ)^2 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w i from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (weight_le (mem_range.mp hi)) (abs_nonneg t)
  have h := SquareGaussian.product_gaussian (range n) p (fun i => t*w i) hp
    (fun i hi => (phase i hi).trans ht)
  have id : (∑ i ∈ range n,-(p i*(1-p i)*(t*w i)^2/2)) = -(variance n p*t^2)/2 := by
    unfold variance
    rw [sum_mul,←sum_neg_distrib,sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [id] at h
  apply h.trans
  have e := sum_le_sum (s:=range n) (fun i hi => pow_le_pow_left₀ (abs_nonneg _) (phase i hi) 3)
  simp only [sum_const,card_range,nsmul_eq_mul] at e
  linarith only [e]

end SquareRow

namespace SquareRow
open Real Filter
open scoped Topology

noncomputable def scale (n : ℕ) (p : ℕ → ℝ) : ℝ := (n:ℝ)^2/sigma n p

lemma scale_nonneg (n : ℕ) (p : ℕ → ℝ) : 0 ≤ scale n p :=
  div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

lemma scale_bound {n : ℕ} (hn : 1 ≤ n) (p : ℕ → ℝ) {q : ℝ}
    (hq : 0 < q) (hp : ∀ i < n, q ≤ p i*(1-p i)) : (n:ℝ)*(scale n p)^2 ≤ 5/q := by
  have ns : 0 < n := by omega
  have sg := sigma_pos ns p hq hp
  have v := variance_lower n p hq.le hp
  have vp : 0 ≤ variance n p := (Real.sqrt_pos.mp sg).le
  rw [←sigma_sq n p vp] at v
  unfold scale
  rw [div_pow]
  apply (le_div_iff₀ hq).mpr
  rw [mul_div_assoc',div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos sg)).mpr
  nlinarith only [v]

lemma scale_limit (p : ℕ → ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hp : ∀ n i, i < n → q ≤ p n i*(1-p n i)) :
    Tendsto (fun n => scale n (p n)) atTop (𝓝 0) := by
  have upper : Tendsto (fun n : ℕ => Real.sqrt ((5/q)/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (5/q)).sqrt
  apply squeeze_zero' (Eventually.of_forall fun n => scale_nonneg n _) _ upper
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ np).mpr
  simpa [mul_comm] using scale_bound hn (p n) hq (hp n)

/-- The standardized characteristic function converges pointwise for arbitrary bounded tilts. -/
lemma standardized_limit (p : ℕ → ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hp : ∀ n i, p n i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ n i, i < n → q ≤ p n i*(1-p n i))
    (u : ℝ) : Tendsto (fun n => chi n (p n) (u/sigma n (p n))) atTop
      (𝓝 ((Real.exp (-u^2/2):ℝ):ℂ)) := by
  have lim := scale_limit p hq hv
  have small : ∀ᶠ n in atTop, |u| *scale n (p n) ≤ 1 := by
    have z : Tendsto (fun n => |u| *scale n (p n)) atTop (𝓝 0) := by simpa using lim.const_mul |u|
    exact (z.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono (fun _ h => h.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun n => (10/q*|u|^3)*scale n (p n)) atTop (𝓝 0) := by
    simpa using lim.const_mul (10/q*|u|^3)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [small,eventually_ge_atTop (1:ℕ)] with n small hn
  let σ := sigma n (p n)
  have sp : 0 < σ := sigma_pos (by omega) _ hq (hv n)
  have v : σ^2=variance n (p n) := sigma_sq _ _ (Real.sqrt_pos.mp sp).le
  have ph : |u/σ| *(n:ℝ)^2=|u| *scale n (p n) := by
    rw [abs_div,abs_of_pos sp]
    unfold scale
    dsimp [σ]
    ring
  have g := gaussian (p n) (t:=u/σ) (hp n) (ph.trans_le small)
  have vid : variance n (p n)*(u/σ)^2=u^2 := by rw [←v,div_pow];field_simp
  rw [vid,ph] at g
  apply g.trans
  have b := mul_le_mul_of_nonneg_right (scale_bound hn (p n) hq (hv n))
    (mul_nonneg (pow_nonneg (abs_nonneg u) 3) (scale_nonneg n (p n)))
  convert mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

end SquareRow

namespace SquareRow
open Real Filter MeasureTheory
open scoped Topology

noncomputable def cut (n : ℕ) (p : ℕ → ℝ) (u : ℝ) : ℂ :=
  if |u| ≤ Real.pi*sigma n p then chi n p (u/sigma n p) else 0

noncomputable def bound (u : ℝ) : ℝ :=
  (1+|u|)*Real.exp (-(2/Real.pi^2)*u^2) + (1+Real.pi)^3/(1+u^2)

lemma bound_nonneg (u : ℝ) : 0 ≤ bound u := by unfold bound; positivity

lemma bound_integrable : Integrable bound := by
  have bp : 0 < 2/Real.pi^2 := by positivity
  have g := integrable_exp_neg_mul_sq bp
  have w := (integrable_rpow_mul_exp_neg_mul_sq bp (by norm_num : (-1:ℝ)<1)).norm
  have a : Integrable (fun u : ℝ => |u| *Real.exp (-(2/Real.pi^2)*u^2)) := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using w
  have v := integrable_inv_one_add_sq.const_mul ((1+Real.pi)^3)
  apply ((g.add a).add v).congr
  filter_upwards with u
  simp [bound,div_eq_mul_inv,add_mul]

lemma continuous_chi (n : ℕ) (p : ℕ → ℝ) : Continuous (chi n p) := by
  unfold chi SquareGaussian.centered
  fun_prop

lemma cut_measurable (n : ℕ) (p : ℕ → ℝ) : AEStronglyMeasurable (cut n p) volume := by
  let E := {u : ℝ | |u| ≤ Real.pi*sigma n p}
  have em : MeasurableSet E := measurableSet_le continuous_abs.measurable measurable_const
  have h : AEStronglyMeasurable (fun x : ℝ => chi n p (x/sigma n p)) volume := ((continuous_chi n p).comp (continuous_id.div_const (sigma n p))).aestronglyMeasurable
  exact h.indicator em

/-- One integrable function dominates both the standardized characteristic function
and its first absolute moment across every frequency in the inversion interval. -/
theorem dominated (p : ℕ → ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hp : ∀ n i, p n i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ n i, i < n → q ≤ p n i*(1-p n i)) :
    ∀ᶠ n in atTop, ∀ u, (1+|u|)*‖cut n (p n) u‖ ≤ bound u := by
  let b := 2*q/(2304*Real.pi^2)
  have bp : 0 < b := by dsimp [b]; positivity
  have decay := SquareArc.rapid_decay 9 bp
  have small := decay.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  filter_upwards [small, eventually_ge_atTop (1:ℕ),tendsto_atTop.mp SquareArc.block_limit 1]
    with n small hn hblock
  intro u
  let σ := sigma n (p n)
  have sp : 0 < σ := sigma_pos (by omega) _ hq (hv n)
  have pos : 0 ≤ 1+|u| := by positivity
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases mem : |u| ≤ Real.pi*σ
  · rw [cut,if_pos mem]
    have ta : |u/σ| = |u| /σ := by rw [abs_div,abs_of_pos sp]
    by_cases core : |u/σ| *(n:ℝ)^2 ≤ 1
    · have c := central (p n) (t:=u/σ) (fun i _ => hp n i) core
      have id : variance n (p n)*(u/σ)^2 = u^2 := by
        rw [←sigma_sq n (p n) (Real.sqrt_pos.mp sp).le]
        change σ^2*(u/σ)^2=u^2
        field_simp
      rw [id] at c
      exact (mul_le_mul_of_nonneg_left c pos).trans (le_add_of_nonneg_right (by positivity))
    · have phase : |u/σ| ≤ Real.pi := by rw [ta]; exact (div_le_iff₀ sp).mpr mem
      have tail := SquareArc.product_minor_arc hblock (p n) hq (hv n) (le_of_not_ge core) phase
      change ‖∏ i ∈ Finset.range n, SquareFourier.factor (p n i) (u/σ*w i)‖ ≤
          Real.exp (-b*(SquareArc.blockSize n:ℝ)) at tail
      rw [←norm_chi] at tail
      have n3 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ nn
      have nu : 1+|u| ≤ (1+Real.pi)*(n:ℝ)^3 := by
        have su := sigma_upper hn (p n)
        change σ ≤ (n:ℝ)^3 at su
        linarith only [mem,n3,mul_le_mul_of_nonneg_left su Real.pi_pos.le]
      have s2 : 1+u^2 ≤ (1+|u|)^2 := by nlinarith [sq_abs u,abs_nonneg u]
      have weight : (1+|u|)*(1+u^2) ≤ (1+Real.pi)^3*(n:ℝ)^9 := by
        calc
          _ ≤ (1+|u|)^3 := by nlinarith only [mul_le_mul_of_nonneg_left s2 pos]
          _ ≤ ((1+Real.pi)*(n:ℝ)^3)^3 := pow_le_pow_left₀ pos nu 3
          _ = _ := by ring
      have w := mul_le_mul weight tail (norm_nonneg _) (show 0≤(1+Real.pi)^3*(n:ℝ)^9 by positivity)
      have x : (1+|u|)*‖chi n (p n) (u/σ)‖ ≤ (1+Real.pi)^3/(1+u^2) := by
        apply (le_div_iff₀ (by positivity)).mpr
        have fin := mul_le_mul_of_nonneg_left small.le (show 0 ≤ (1+Real.pi)^3 by positivity)
        calc
          _ = ((1+|u|)*(1+u^2))*‖chi n (p n) (u/σ)‖ := by ring
          _ ≤ _ := w
          _ = (1+Real.pi)^3*((n:ℝ)^9*Real.exp (-b*(SquareArc.blockSize n:ℝ))) := by ring
          _ ≤ _ := by simpa only [mul_one] using fin
      exact x.trans (le_add_of_nonneg_left (by positivity))
  · change ¬ |u| ≤ Real.pi*sigma n (p n) at mem
    rw [cut,if_neg mem,norm_zero,mul_zero]
    exact bound_nonneg u

end SquareRow

namespace SquareRow
open Real Filter MeasureTheory Complex
open scoped Topology

noncomputable def zeroth (n : ℕ) (p : ℕ → ℝ) : ℂ := ∫ u : ℝ, cut n p u

noncomputable def neighbor (n : ℕ) (p : ℕ → ℝ) : ℂ :=
  ∫ u : ℝ, ((sigma n p:ℝ):ℂ)*(SquareIntegral.wave (-(u/sigma n p))-1)*cut n p u

lemma lower_cut_limit (p : ℕ → ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hp : ∀ n i, p n i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ n i, i < n → q ≤ p n i*(1-p n i))
    (u : ℝ) : Tendsto (fun n => cut n (p n) u) atTop (𝓝 ((Real.exp (-u^2/2):ℝ):ℂ)) := by
  apply (standardized_limit p hq hp hv u).congr'
  have z : Tendsto (fun n => |u| *scale n (p n)) atTop (𝓝 0) := by
    simpa using (scale_limit p hq hv).const_mul |u|
  filter_upwards [z.eventually_lt_const (by norm_num : (0:ℝ) < 1),eventually_ge_atTop (1:ℕ)]
    with n small hn
  have sp := sigma_pos (by omega : 0 < n) (p n) hq (hv n)
  change |u| *((n:ℝ)^2/sigma n (p n)) < 1 at small
  rw [mul_div_assoc',div_lt_iff₀ sp,one_mul] at small
  have n1 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have mem : |u| ≤ Real.pi*sigma n (p n) := by
    nlinarith only [small,mul_le_mul_of_nonneg_left n1 (abs_nonneg u),
      mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three) sp.le,sp.le]
  rw [cut,if_pos mem]

theorem zeroth_limit (p : ℕ → ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hp : ∀ n i, p n i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ n i, i < n → q ≤ p n i*(1-p n i)) :
    Tendsto (fun n => zeroth n (p n)) atTop (𝓝 ((Real.sqrt (2*Real.pi):ℝ):ℂ)) := by
  have dom : ∀ᶠ n in atTop, ∀ᵐ u : ℝ, ‖cut n (p n) u‖ ≤ bound u := by
    filter_upwards [dominated p hq hp hv] with n h
    filter_upwards with u
    have v := h u
    nlinarith only [v,mul_nonneg (abs_nonneg u) (norm_nonneg (cut n (p n) u))]
  have h := tendsto_integral_filter_of_dominated_convergence (F:=fun n u => cut n (p n) u)
    (f:=fun u : ℝ => ((Real.exp (-u^2/2):ℝ):ℂ)) bound
    (Eventually.of_forall (fun n => cut_measurable n (p n))) dom bound_integrable
    (Eventually.of_forall fun u => lower_cut_limit p hq hp hv u)
  have e : (∫ u : ℝ, ((Real.exp (-u^2/2):ℝ):ℂ))=((Real.sqrt (2*Real.pi):ℝ):ℂ) := by
    rw [integral_complex_ofReal]
    apply congrArg Complex.ofReal
    have eq : (fun u : ℝ => Real.exp (-u^2/2)) = fun u : ℝ => Real.exp (-(1/2)*u^2) := by
      funext u; congr 1;ring
    rw [eq,integral_gaussian]
    congr 1; ring
  rwa [e] at h

lemma neighbor_bounded (p : ℕ → ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hp : ∀ n i, p n i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ n i, i < n → q ≤ p n i*(1-p n i)) :
    ∀ᶠ n in atTop, ‖neighbor n (p n)‖ ≤ ∫ u : ℝ, bound u := by
  filter_upwards [dominated p hq hp hv, eventually_ge_atTop (1:ℕ)] with n dom hn
  apply norm_integral_le_of_norm_le bound_integrable
  filter_upwards with u
  let σ := sigma n (p n)
  have sp : 0 < σ := sigma_pos (by omega) _ hq (hv n)
  have v : ‖SquareIntegral.wave (-(u/σ))-1‖ ≤ |u| /σ := by
    simpa only [SquareIntegral.wave,mul_comm _ Complex.I,Real.norm_eq_abs,abs_neg,abs_div,abs_of_pos sp]
      using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:= -(u/σ)))
  change ‖(σ:ℂ)*(SquareIntegral.wave (-(u/σ))-1)*cut n (p n) u‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
  have a : σ*‖SquareIntegral.wave (-(u/σ))-1‖ ≤ |u| := by
    calc
      _ ≤ σ*(|u| /σ) := mul_le_mul_of_nonneg_left v sp.le
      _ = _ := by field_simp
  apply (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_right (by linarith : |u| ≤ 1+|u|) (norm_nonneg _)).trans (dom u)

end SquareRow

namespace SquareRow
open Real Complex Finset MeasureTheory OMA.S_oeis_a369786

noncomputable def prob (r : ℝ) (i : ℕ) : ℝ := r^((i+1)^2)/(1+r^((i+1)^2))
noncomputable def Z (n : ℕ) (r : ℝ) : ℝ := ∏ k ∈ Icc 1 n, (1+r^(k^2))
noncomputable def mass (n j : ℕ) (r : ℝ) : ℝ := ((poly n).coeff j:ℝ)*r^j/Z n r

noncomputable def raw (n j : ℕ) (r t : ℝ) : ℂ :=
  SquareIntegral.wave (-(j:ℝ)*t) * ∏ i ∈ range n, SquareFourier.factor (prob r i) (t*w i)

lemma Z_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < Z n r := prod_pos fun k _ => by positivity

private lemma prod_one_to {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ k ∈ Icc 1 n, f k) = ∏ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have id : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext x; simp; omega
    rw [id,prod_insert (by simp),ih,prod_range_succ,mul_comm]

lemma raw_mass (n j : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫ θ in -Real.pi..Real.pi, raw n j r θ) = ((2*Real.pi*mass n j r:ℝ):ℂ) := by
  let p (k : ℕ) := r^(k^2)/(1+r^(k^2))
  have h := SquareIntegral.masses n j r hr p (fun _ => rfl)
  have e (θ : ℝ) : (∏ k ∈ Icc 1 n, SquareFourier.factor (p k) (θ*(k:ℝ)^2)) =
      ∏ i ∈ range n, SquareFourier.factor (prob r i) (θ*w i) := by
    rw [prod_one_to]
    apply prod_congr rfl
    intro i _
    simp only [p,prob,Nat.cast_add,Nat.cast_one,w,add_comm (i:ℝ) 1]
  simp_rw [e] at h
  change (1/(2*Real.pi):ℝ) • (∫ θ in -Real.pi..Real.pi, raw n j r θ) = _ at h
  have zc : (Z n r:ℂ) = ∏ k ∈ Icc 1 n, (1+(r:ℂ)^(k^2)) := by simp [Z]
  rw [←zc] at h
  have mc : (mass n j r:ℂ)= ((poly n).coeff j:ℂ)*(r:ℂ)^j/(Z n r:ℂ) := by
    simp [mass]
  rw [←mc] at h
  rw [Complex.real_smul] at h
  push_cast at h ⊢
  have nz : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  linear_combination (norm := (field_simp [nz]; ring)) (2*(Real.pi:ℂ))*h

lemma chi_eq {n j : ℕ} {r : ℝ}
    (center : (∑ i ∈ range n, prob r i*w i)=(j:ℝ)) (t : ℝ) :
    chi n (prob r) t = raw n j r t := by
  simp only [chi,raw,SquareIntegral.prod_centered,center]

private lemma raw_next (n j : ℕ) (r t : ℝ) :
    raw n (j+1) r t-raw n j r t=(SquareIntegral.wave (-t)-1)*raw n j r t := by
  have a : SquareIntegral.wave (-((j+1:ℕ):ℝ)*t) =
      SquareIntegral.wave (-t)*SquareIntegral.wave (-(j:ℝ)*t) := by
    simp only [SquareIntegral.wave,←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [raw,a]
  ring

private lemma raw_cont (n j : ℕ) (r : ℝ) : Continuous (raw n j r) := by
  unfold raw SquareIntegral.wave SquareFourier.factor
  fun_prop

private lemma cut_rescale (f : ℝ → ℂ) {s : ℝ} (hs : 0 < s) :
    (∫ u : ℝ, (if |u| ≤ Real.pi*s then f (u/s) else 0)) =
      s • ∫ t in -Real.pi..Real.pi, f t := by
  let a := -(Real.pi*s)
  let b := Real.pi*s
  have ab : a ≤ b := by dsimp [a,b];linarith [mul_pos Real.pi_pos hs]
  have id : (fun u : ℝ => if |u| ≤ Real.pi*s then f (u/s) else 0) =
    (Set.Icc a b).indicator (fun u : ℝ => f (u/s)) := by
    funext u
    simp only [Set.indicator_apply,Set.mem_Icc,a,b,abs_le]
  rw [id,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_comp_div f hs.ne']
  congr 2 <;> dsimp [a,b] <;> field_simp

/-- Both standardized integrals correspond to the actual adjacent coefficients. -/
theorem exact_moments {n j : ℕ} {r : ℝ} (hr : 0 < r) (hs : 0 < sigma n (prob r))
    (hc : (∑ i ∈ range n, prob r i*w i)=(j:ℝ)) :
    zeroth n (prob r)=((sigma n (prob r)*(2*Real.pi)*mass n j r:ℝ):ℂ) ∧
    neighbor n (prob r)=(((sigma n (prob r))^2*(2*Real.pi)*
      (mass n (j+1) r-mass n j r):ℝ):ℂ) := by
  let s := sigma n (prob r)
  have mean := chi_eq hc
  have g : (∫ t in -Real.pi..Real.pi, (SquareIntegral.wave (-t)-1)*chi n (prob r) t) =
      ((2*Real.pi*(mass n (j+1) r-mass n j r):ℝ):ℂ) := by
    simp_rw [mean,←raw_next]
    rw [intervalIntegral.integral_sub ((raw_cont n (j+1) r).intervalIntegrable _ _)
        ((raw_cont n j r).intervalIntegrable _ _),raw_mass n (j+1) r hr,raw_mass n j r hr]
    push_cast; ring
  constructor
  · unfold zeroth cut
    rw [cut_rescale _ hs]
    simp_rw [mean]
    rw [raw_mass n j r hr,Complex.real_smul]
    push_cast; ring
  · have id (u : ℝ) : (s:ℂ)*(SquareIntegral.wave (-(u/s))-1)*cut n (prob r) u =
        (s:ℂ)*(if |u| ≤ Real.pi*s then
          (SquareIntegral.wave (-(u/s))-1)*chi n (prob r) (u/s) else 0) := by
      unfold cut
      change _*_* (if |u| ≤ Real.pi*s then _ else _) = _
      split_ifs <;> ring
    change (∫ u : ℝ, (s:ℂ)*(SquareIntegral.wave (-(u/s))-1)*cut n (prob r) u) = _
    simp_rw [id]
    rw [integral_const_mul,cut_rescale (fun t => (SquareIntegral.wave (-t)-1)*chi n (prob r) t) hs,g,Complex.real_smul]
    push_cast
    change _ = (s:ℂ)^2*(2*(Real.pi:ℂ))*_
    ring

end SquareRow

namespace SquareRow
open Real Complex Filter MeasureTheory
open scoped Topology

noncomputable def L : ℝ := Real.sqrt (2*Real.pi)/2
noncomputable def A : ℝ := ∫ u : ℝ, bound u

lemma L_pos : 0 < L := by unfold L; positivity
lemma A_nonneg : 0 ≤ A := integral_nonneg bound_nonneg

theorem all_estimates {q ε : ℝ} (hq : 0 < q) (qsmall : q ≤ 1/4) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ → ℝ, (∀ i, p i ∈ Set.Icc (0:ℝ) 1) →
      (∀ i < n, q ≤ p i*(1-p i)) →
      L ≤ (zeroth n p).re ∧ ‖neighbor n p‖ ≤ A ∧ scale n p < ε := by
  classical
  let good (n : ℕ) (p : ℕ → ℝ) := (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ i < n, q ≤ p i*(1-p i))
  let want (n : ℕ) (p : ℕ → ℝ) := L ≤ (zeroth n p).re ∧ ‖neighbor n p‖ ≤ A ∧ scale n p < ε
  let bad (n : ℕ) := ∃ p, good n p ∧ ¬want n p
  let P (n : ℕ) : ℕ → ℝ := if h : bad n then h.choose else fun _ => 1/2
  have g (n : ℕ) : good n (P n) := by
    by_cases h : bad n
    · simpa only [P,dif_pos h] using h.choose_spec.1
    · simp only [P,dif_neg h]
      refine ⟨fun _ => ⟨by norm_num,by norm_num⟩,fun _ _ => ?_⟩
      linarith
  have hp := fun n => (g n).1
  have hv := fun n => (g n).2
  have zl := (Complex.continuous_re.tendsto _).comp (zeroth_limit P hq hp hv)
  have zr : Tendsto (fun n => (zeroth n (P n)).re) atTop (𝓝 (Real.sqrt (2*Real.pi))) := zl
  have ll : L < Real.sqrt (2*Real.pi) := by have v := L_pos; unfold L at v ⊢; linarith
  have lo := zr.eventually_const_lt ll
  have nb := neighbor_bounded P hq hp hv
  have sc := (scale_limit P hq hv).eventually_lt_const he
  filter_upwards [lo,nb,sc] with n hl hn hs
  intro p hg1 hg2
  by_contra fail
  have hb : bad n := ⟨p,⟨hg1,hg2⟩,fail⟩
  have yes : want n (P n) := ⟨hl.le,hn,hs⟩
  apply hb.choose_spec.2
  simpa only [P,dif_pos hb] using yes

end SquareRow

namespace SquareRow
open Finset Real

noncomputable def tiltR (n : ℕ) (t : ℝ) := Real.exp (-t/(n:ℝ)^2)
noncomputable def lowerQ (δ : ℝ) := 1/(2*(1+Real.exp (1/δ)))

lemma lowerQ_pos (δ : ℝ) : 0 < lowerQ δ := by unfold lowerQ; positivity

lemma lowerQ_le {δ : ℝ} (hd : 0 < δ) : lowerQ δ ≤ 1/4 := by
  unfold lowerQ
  have h := Real.one_le_exp (by positivity : 0 ≤ 1/δ)
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith

lemma pr_formula (n i : ℕ) (t : ℝ) :
    prob (tiltR n t) i = 1/(1+Real.exp (t*w i/(n:ℝ)^2)) := by
  have e : (tiltR n t)^((i+1)^2)= Real.exp (-(t*w i/(n:ℝ)^2)) := by
    unfold tiltR w
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold prob
  rw [e,Real.exp_neg]
  have pos := Real.exp_pos (t*w i/(n:ℝ)^2)
  field_simp; ring

lemma prob_unit {r : ℝ} (hr : 0 < r) (i : ℕ) : prob r i ∈ Set.Icc (0:ℝ) 1 := by
  unfold prob
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    linarith

lemma tilt_q {δ t : ℝ} {n : ℕ} (hn : 0 < n) (hd : 0 < δ)
    (tlo : 0 ≤ t) (thi : t ≤ 1/δ) (i : ℕ) (hi : i < n) :
    lowerQ δ ≤ prob (tiltR n t) i*(1-prob (tiltR n t) i) := by
  let x := t*w i/(n:ℝ)^2
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have xp : 0 ≤ x := div_nonneg (mul_nonneg tlo (sq_nonneg _)) (sq_nonneg _)
  have xu : x ≤ 1/δ := by
    apply le_trans _ thi
    apply (div_le_iff₀ (sq_pos_of_pos np)).mpr
    exact mul_le_mul_of_nonneg_left (weight_le hi) tlo
  have v := Real.exp_le_exp.mpr xu
  have p0 : 1/(1+Real.exp (1/δ)) ≤ 1/(1+Real.exp x) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have p1 : 1/(1+Real.exp x) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.one_le_exp xp]
  rw [pr_formula]
  change lowerQ δ ≤ (1/(1+Real.exp x))*(1-1/(1+Real.exp x))
  have prod := mul_le_mul p0 (show (1:ℝ)/2 ≤ 1-1/(1+Real.exp x) by linarith)
    (by norm_num) (by positivity)
  calc
    lowerQ δ = 1/(1+Real.exp (1/δ))*(1/2) := by unfold lowerQ; field_simp
    _ ≤ _ := prod

private lemma square_sum (n : ℕ) : (n:ℝ)^3 ≤ 3*∑ i ∈ range n, w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    change _ ≤ 3*((∑ i ∈ range n,w i)+(1+(n:ℝ))^2)
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

private lemma mean_formula (n : ℕ) (t : ℝ) :
    SquareTilt.mean (fun i : Fin n => w i/(n:ℝ)^2) t =
      (∑ i ∈ range n, prob (tiltR n t) i*w i)/(n:ℝ)^3 := by
  unfold SquareTilt.mean
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (w i/(n:ℝ)^2)/(1+Real.exp (t*(w i/(n:ℝ)^2)))) n]
  have sum : (∑ i ∈ range n, (w i/(n:ℝ)^2)/(1+Real.exp (t*(w i/(n:ℝ)^2)))) =
      (∑ i ∈ range n, prob (tiltR n t) i*w i)/(n:ℝ)^2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [pr_formula,mul_div_assoc]
    ring
  rw [sum]
  ring

private lemma gap_at_tilt {n : ℕ} {δ t : ℝ} (hn : 0 < n) (hd : 0 < δ)
    (tlo : δ ≤ t) (thi : t ≤ (n:ℝ)^2) : δ ≤ 2*(1-tiltR n t)*(n:ℝ)^2 := by
  let x := t/(n:ℝ)^2
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have xp : 0 ≤ x := by dsimp [x]; positivity [hd.le.trans tlo]
  have xu : x ≤ 1 := (div_le_one (sq_pos_of_pos np)).mpr thi
  have xx : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [Real.add_one_le_exp x]
  have xr : x ≤ 2*(1-1/(1+x)) := by
    field_simp
    nlinarith [mul_nonneg xp (sub_nonneg.mpr xu)]
  have z : x ≤ 2*(1-Real.exp (-x)) := by linarith
  apply tlo.trans
  have h := mul_le_mul_of_nonneg_right z (sq_nonneg (n:ℝ))
  dsimp [x,tiltR] at h ⊢
  rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos np))] at h
  simpa [neg_div] using h

/-- A positive radius for every coefficient in the bulk, with uniform variance and drift. -/
theorem choose_saddle {n j : ℕ} {δ : ℝ} (hn : 0 < n) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (big : 1/δ ≤ (n:ℝ)^2) (lo : δ*(n:ℝ)^3 ≤ j)
    (hi : (j:ℝ) ≤ (1/6-δ)*(n:ℝ)^3) :
    ∃ r : ℝ, 0 < r ∧ (∑ i ∈ range n, prob r i*w i)=(j:ℝ) ∧
      (∀ i < n, lowerQ δ ≤ prob r i*(1-prob r i)) ∧ δ ≤ 2*(1-r)*(n:ℝ)^2 := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have hw (i : Fin n) : w i/(n:ℝ)^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),(div_le_one (sq_pos_of_pos np)).mpr (weight_le i.isLt)⟩
  have mid : (1:ℝ)/6 ≤ SquareTilt.mean (fun i : Fin n => w i/(n:ℝ)^2) 0 := by
    rw [mean_formula]
    simp_rw [pr_formula]
    simp only [zero_mul,zero_div,Real.exp_zero,one_add_one_eq_two,←mul_sum]
    apply (le_div_iff₀ (pow_pos np 3)).mpr
    linarith only [square_sum n]
  have a : δ ≤ (j:ℝ)/(n:ℝ)^3 := (le_div_iff₀ (pow_pos np 3)).mpr lo
  have b := (div_le_iff₀ (pow_pos np 3)).mpr hi
  obtain ⟨t,ht,eq⟩ := SquareTilt.saddle hn (fun i : Fin n => w i/(n:ℝ)^2) hw hd hd1 a (by linarith only [b,mid])
  refine ⟨tiltR n t,Real.exp_pos _,?_,tilt_q hn hd (hd.le.trans ht.1) ht.2,gap_at_tilt hn hd ht.1 (ht.2.trans big)⟩
  rw [mean_formula] at eq
  exact (div_left_inj' (ne_of_gt (pow_pos np 3))).mp eq

end SquareRow

namespace SquareRow
open Real Complex Finset Filter OMA.S_oeis_a369786

private lemma failed_drift {n j : ℕ} {r : ℝ} (hr : 0 < r) (hs : 0 < sigma n (prob r))
    (hc : (∑ i ∈ range n, prob r i*w i)=(j:ℝ))
    (failed : (poly n).coeff (j+1) ≤ (poly n).coeff j) :
    (1-r)*sigma n (prob r)*(zeroth n (prob r)).re ≤ ‖neighbor n (prob r)‖ := by
  let s := sigma n (prob r)
  have mf : mass n (j+1) r ≤ r*mass n j r := by
    unfold mass
    rw [pow_succ]
    calc
      _ ≤ ((poly n).coeff j:ℝ)*(r^j*r)/Z n r := by
        apply div_le_div_of_nonneg_right _ (Z_pos n hr).le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast failed
      _ = _ := by ring
  obtain ⟨zm,nm⟩ := exact_moments hr hs hc
  have nr : -(neighbor n (prob r)).re ≤ ‖neighbor n (prob r)‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  apply le_trans _ nr
  rw [zm,nm,Complex.ofReal_re,Complex.ofReal_re]
  change (1-r)*s*(s*(2*Real.pi)*mass n j r) ≤ -(s^2*(2*Real.pi)*(mass n (j+1) r-mass n j r))
  have h := mul_le_mul_of_nonneg_left mf (show 0 ≤ s^2*(2*Real.pi) by positivity)
  linarith only [h]

theorem strict_bulk {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, δ*(n:ℝ)^3 ≤ j → (j:ℝ) ≤ (1/6-δ)*(n:ℝ)^3 →
    (poly n).coeff j < (poly n).coeff (j+1) := by
  let ε := δ*L/(2*(A+1))
  have ap : 0 < A+1 := by linarith [A_nonneg]
  have ep : 0 < ε := div_pos (mul_pos hd L_pos) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  filter_upwards [all_estimates (lowerQ_pos δ) (lowerQ_le hd) ep,
    eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n estimates hn hn1
  intro j lo hi
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have big : 1/δ ≤ (n:ℝ)^2 := by
    have nN : (N:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hN,nN,nr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr nr)]
  obtain ⟨r,hr,hc,hv,gap⟩ := choose_saddle (by omega) hd hd1 big lo hi
  obtain ⟨zl,nb,small⟩ := estimates (prob r) (prob_unit hr) hv
  let s := sigma n (prob r)
  let k := scale n (prob r)
  have sp : 0 < s := sigma_pos (by omega) _ (lowerQ_pos δ) hv
  have kn : 0 ≤ k := scale_nonneg n _
  have sk : s*k=(n:ℝ)^2 := by
    change s*((n:ℝ)^2/s)=(n:ℝ)^2
    field_simp
  have drum : 0 ≤ 1-r := by
    by_contra! h
    have v := mul_nonpos_of_nonpos_of_nonneg (show 2*(1-r) ≤ 0 by linarith) (sq_nonneg (n:ℝ))
    linarith
  by_contra! failed
  have bad : (1-r)*s*(zeroth n (prob r)).re ≤ A := (failed_drift hr sp hc failed).trans nb
  have bottom : (1-r)*s*L ≤ A := (mul_le_mul_of_nonneg_left zl (mul_nonneg drum sp.le)).trans bad
  have a : δ*L ≤ 2*A*k := by
    calc
      _ ≤ (2*(1-r)*(n:ℝ)^2)*L := mul_le_mul_of_nonneg_right gap L_pos.le
      _ = 2*((1-r)*s*L)*k := by rw [←sk]; ring
      _ ≤ 2*A*k := by
        have u := mul_le_mul_of_nonneg_right bottom kn
        linarith only [u]
  change k < δ*L/(2*(A+1)) at small
  have b := (lt_div_iff₀ (show 0 < 2*(A+1) by positivity)).mp small
  nlinarith only [a,b,kn]

end SquareRow

namespace SquareRow
open Real Filter OMA.S_oeis_a369786

theorem intervals (c : ℝ) (hc : 0 < c) (hc' : c < 1/6) :
    ∀ᶠ n : ℕ in atTop, ∃ l r : ℕ,
      r ≤ (poly n).natDegree ∧ c*(n:ℝ)^3 ≤ ((r+1-l:ℕ):ℝ) ∧
      StrictMonoOn (poly n).coeff (Set.Icc l r) := by
  let δ := (1/6-c)/4
  have dp : 0 < δ := by dsimp [δ];linarith
  have du : δ ≤ 1 := by dsimp [δ];linarith
  have dr : 0 ≤ 1/6-δ := by dsimp [δ];linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  filter_upwards [strict_bulk dp du,eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n st hn hn1
  let l := ⌈δ*(n:ℝ)^3⌉₊
  let r := ⌊(1/6-δ)*(n:ℝ)^3⌋₊
  have ll : δ*(n:ℝ)^3 ≤ l := Nat.le_ceil _
  have lu : (l:ℝ) < δ*(n:ℝ)^3+1 := Nat.ceil_lt_add_one (by positivity)
  have ru : (r:ℝ) ≤ (1/6-δ)*(n:ℝ)^3 := Nat.floor_le (mul_nonneg dr (by positivity))
  have rl : (1/6-δ)*(n:ℝ)^3 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have dim : 1 ≤ δ*(n:ℝ)^3 := by
    have nN : (N:ℝ) ≤ n := by exact_mod_cast hn
    have b : 1/δ < (n:ℝ) := hN.trans_le nN
    have u := (div_lt_iff₀ dp).mp b
    have grow : (n:ℝ) ≤ (n:ℝ)^3 := by
      simpa using (pow_le_pow_right₀ n1 (show (1:ℕ) ≤ 3 by decide))
    linarith only [u,mul_le_mul_of_nonneg_left grow dp.le]
  have len : c*(n:ℝ)^3 ≤ (r:ℝ)+1-(l:ℝ) := by
    have cform : c = 1/6-4*δ := by dsimp [δ];ring
    rw [cform]
    nlinarith only [lu,rl,dim]
  have ln : l ≤ r+1 := by
    have a : (l:ℝ) ≤ (r:ℝ)+1 := by linarith [mul_nonneg hc.le (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]
    exact_mod_cast a
  have d := (SquareStructure.rows n).1
  have d' : 6*((poly n).natDegree:ℝ)=(n:ℝ)*(n+1)*(2*n+1) := by exact_mod_cast d
  refine ⟨l,r,?_,?_,?_⟩
  · have v : (r:ℝ) ≤ (poly n).natDegree := by
      nlinarith only [ru,d',mul_nonneg dp.le (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3),
        pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3,sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast v
  · simpa only [Nat.cast_sub ln,Nat.cast_add,Nat.cast_one] using len
  · apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
    intro j _ jmem _
    have jlo : (l:ℝ) ≤ j := by exact_mod_cast jmem.1
    have jhi : (j:ℝ) ≤ r := by exact_mod_cast jmem.2
    exact st j (ll.trans jlo) (jhi.trans ru)

end SquareRow

-- Step proof (proverF2s for @YevhenDiachenko0): H2 is exactly the copied lemma SquareRow.intervals.
theorem OMA.solution : OMA.R_oeis_a369786_R1.H2 := SquareRow.intervals
