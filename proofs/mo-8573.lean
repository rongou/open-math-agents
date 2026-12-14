import OMAStatements.S_mo_8573

/-!
# Fourier inversion and the sharp Gaussian error

Integer Fourier inversion counts the ternary outcomes. The exact
binomial second and fourth moments give the Gaussian and its correction.
A sixth-moment bound controls the Taylor remainder at small frequencies.
A characteristic-function bound controls the rest of the Fourier interval.
Integration gives uniformity in k. The fourth derivative of the Gaussian
supplies the fourth Hermite polynomial, whose value at zero is nonzero.
-/

noncomputable section
namespace OMA.S_mo_8573

section


-- Multiplicity measure of all signed walks of length n, normalized by 2^n.

def walkAvg {A : Type*} [Field A] (n : ℕ) (f : A → A) : A :=
  match n with
  | 0 => f 0
  | n+1 => walkAvg n (fun x => (f (x+1) + f (x-1))/2)

theorem walkAvg_ext {A : Type*} [Field A] (n : ℕ) {f g : A → A} (h : ∀ x, f x = g x) :
    walkAvg n f = walkAvg n g := congrArg (walkAvg n) (funext h)

theorem walk_const (n : ℕ) (r : ℝ) : walkAvg n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [walkAvg,add_div] using ih

theorem walk_add (n : ℕ) (f g : ℝ → ℝ) :
    walkAvg n (fun x => f x + g x) = walkAvg n f + walkAvg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [walkAvg]
    rw [← ih]
    apply walkAvg_ext
    intro x
    ring

theorem walk_mul (n : ℕ) (r : ℝ) (f : ℝ → ℝ) :
    walkAvg n (fun x => r*f x) = r * walkAvg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walkAvg]
    rw [← ih]
    apply walkAvg_ext
    intro x
    ring

theorem second (n : ℕ) : walkAvg n (fun x : ℝ => x^2) = n := by
  induction n with
  | zero => norm_num [walkAvg]
  | succ n ih =>
    change walkAvg n (fun x : ℝ => ((x+1)^2+(x-1)^2)/2) = _
    rw [walkAvg_ext n (g:=fun x : ℝ => x^2+1) (fun x => by ring),walk_add,walk_const,ih]
    norm_num

theorem fourth (n : ℕ) : walkAvg n (fun x : ℝ => x^4) = 3*(n:ℝ)^2-2*n := by
  induction n with
  | zero => norm_num [walkAvg]
  | succ n ih =>
    change walkAvg n (fun x : ℝ => ((x+1)^4+(x-1)^4)/2) = _
    rw [walkAvg_ext n (g:=fun x : ℝ => (x^4+6*x^2)+1) (fun x => by ring),walk_add,walk_add,
      walk_mul,walk_const,second,ih]
    push_cast
    ring

theorem sixth (n : ℕ) : walkAvg n (fun x : ℝ => x^6) = 15*(n:ℝ)^3-30*(n:ℝ)^2+16*n := by
  induction n with
  | zero => norm_num [walkAvg]
  | succ n ih =>
    change walkAvg n (fun x : ℝ => ((x+1)^6+(x-1)^6)/2) = _
    rw [walkAvg_ext n (g:=fun x : ℝ => ((x^6+15*x^4)+15*x^2)+1) (fun x => by ring),walk_add,walk_add,
      walk_add,walk_mul,walk_mul,walk_const,second,fourth,ih]
    push_cast
    ring
end

section
open Real

def walkProd (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  match n with
  | 0 => f 0
  | n+1 => walkProd n (fun x => f (x+1)*f (x-1))

theorem product_bound (n : ℕ) (f g : ℝ → ℝ) (d : ℝ)
    (h : ∀ x, |f x| ≤ exp (-d*g x)) :
    |walkProd n f| ≤ exp (-d*(2:ℝ)^n*walkAvg n g) := by
  induction n generalizing f g with
  | zero => simpa [walkProd,walkAvg] using h 0
  | succ n ih =>
    let G (x : ℝ) := g (x+1)+g (x-1)
    have h' (x : ℝ) : |f (x+1)*f (x-1)| ≤ exp (-d*G x) := by
      rw [abs_mul]
      calc
        _ ≤ exp (-d*g (x+1)) * exp (-d*g (x-1)) :=
          mul_le_mul (h _) (h _) (abs_nonneg _) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; dsimp [G]; ring
    have has : walkAvg n G = 2*walkAvg (n+1) g := by
      rw [show walkAvg (n+1) g = walkAvg n (fun x => (1/2)*G x) by
        simp only [walkAvg]; apply walkAvg_ext;intro x;dsimp [G];ring,walk_mul]
      ring
    change |walkProd n _| ≤ _
    convert ih _ G h' using 1
    rw [has,pow_succ];congr 1;ring

theorem walk_cos (n : ℕ) (a t : ℝ) :
    walkAvg n (fun x : ℝ => cos (a*x+t)) = (cos a)^n*cos t := by
  induction n with
  | zero => simp [walkAvg]
  | succ n ih =>
    change walkAvg n (fun x : ℝ => (cos (a*(x+1)+t)+cos (a*(x-1)+t))/2) = _
    rw [walkAvg_ext n (g:=fun x : ℝ => cos a*cos (a*x+t)) ?_,walk_mul,ih,pow_succ]
    · ring
    · intro x
      rw [show a*(x+1)+t=(a*x+t)+a by ring,show a*(x-1)+t=(a*x+t)-a by ring,cos_add,cos_sub]
      ring

theorem sin_mass (n : ℕ) (u : ℝ) :
    walkAvg n (fun x : ℝ => sin (x*u/4)^2) = (1-(cos (u/2))^n)/2 := by
  have h (x : ℝ) : sin (x*u/4)^2 = (1/2) + (-1/2)*cos ((u/2)*x+0) := by
    have z := cos_two_mul (x*u/4)
    rw [show 2*(x*u/4)=(u/2)*x by ring] at z
    rw [add_zero]
    nlinarith [sin_sq_add_cos_sq (x*u/4)]
  rw [walkAvg_ext n h,walk_add,walk_mul,walk_const,walk_cos,cos_zero]
  ring

def ternary (u : ℝ) := (1+2*cos u)/3

def characteristic (n : ℕ) (u : ℝ) := walkProd n (fun x => ternary (x*u/2))

theorem ternary_bound (z : ℝ) : |ternary z| ≤ exp (-(2/3)*sin (z/2)^2) := by
  have hz := cos_two_mul (z/2)
  rw [show 2*(z/2)=z by ring] at hz
  have hsum := sin_sq_add_cos_sq (z/2)
  apply le_trans _ (add_one_le_exp _)
  unfold ternary
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (cos (z/2)),sq_nonneg (sin (z/2))]

theorem characteristic_bound (n : ℕ) (u : ℝ) :
    |characteristic n u| ≤ exp (-((2:ℝ)^n/3)*(1-cos (u/2)^n)) := by
  have h (x : ℝ) : |ternary (x*u/2)| ≤ exp (-(2/3)*sin (x*u/4)^2) := by
    simpa only [show x*u/2/2=x*u/4 by ring] using ternary_bound (x*u/2)
  apply (product_bound n _ _ _ h).trans_eq
  rw [sin_mass]
  congr 1;ring
end

section
open Real

-- One integer centered weight per subset of a row of length n, before division by two.

theorem weights_length (n : ℕ) : (signedWeights n).length = 2^n := by
  induction n with
  | zero => simp [signedWeights]
  | succ n ih => simp [signedWeights,ih,pow_succ]; omega

theorem product_weights (n : ℕ) (f : ℝ → ℝ) :
    ((signedWeights n).map (fun k : ℤ => f k)).prod = walkProd n f := by
  induction n generalizing f with
  | zero => simp [signedWeights,walkProd]
  | succ n ih =>
    simp only [signedWeights,List.map_append,List.prod_append,List.map_map,walkProd]
    rw [← List.prod_map_mul]
    convert ih (fun x => f (x+1)*f (x-1)) using 1
    congr 1
    apply List.map_congr_left
    intro k _
    simp [Function.comp_def]

theorem sum_weights (n : ℕ) (f : ℝ → ℝ) :
    ((signedWeights n).map (fun k : ℤ => f k)).sum = (2:ℝ)^n * walkAvg n f := by
  induction n generalizing f with
  | zero => simp [signedWeights,walkAvg]
  | succ n ih =>
    simp only [signedWeights,List.map_append,List.sum_append,List.map_map,walkAvg]
    have hplus : ((signedWeights n).map ((fun k : ℤ => f k) ∘ (·+1))).sum =
        (2:ℝ)^n * walkAvg n (fun x => f (x+1)) := by simpa [Function.comp_def] using ih (fun x => f (x+1))
    have hminus : ((signedWeights n).map ((fun k : ℤ => f k) ∘ (·-1))).sum =
        (2:ℝ)^n * walkAvg n (fun x => f (x-1)) := by simpa [Function.comp_def] using ih (fun x => f (x-1))
    have hf : (fun x : ℝ => (f (x+1)+f (x-1))/2) = (fun x : ℝ => (1/2)*(f (x+1)+f (x-1))) := by
      funext x
      ring
    rw [hplus,hminus,hf,walk_mul,walk_add,pow_succ]
    ring

theorem parity_weight {n : ℕ} {w : ℤ} (h : w ∈ signedWeights n) : Even (w-(n:ℤ)) := by
  induction n generalizing w with
  | zero => simp [signedWeights] at h; simp [h]
  | succ n ih =>
    simp only [signedWeights,List.mem_append,List.mem_map] at h
    rcases h with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩
    · obtain ⟨j,hj⟩ := ih hk
      exact ⟨j,by push_cast;omega⟩
    · obtain ⟨j,hj⟩ := ih hk
      exact ⟨j-1,by push_cast;omega⟩
end

section
open Real

theorem exp_gap {v : ℝ} (hv : 0 ≤ v) : min v 1 / 2 ≤ 1-exp (-v) := by
  have h : (1+v)⁻¹ ≥ exp (-v) := by
    rw [exp_neg]
    apply inv_anti₀ (by positivity)
    linarith [add_one_le_exp v]
  have h' : min v 1 / 2 ≤ 1-(1+v)⁻¹ := by
    rw [inv_eq_one_div,le_sub_iff_add_le,← le_sub_iff_add_le']
    rw [div_le_iff₀ (by positivity : 0 < 1+v)]
    rcases le_total v 1 with hv1|hv1
    · rw [min_eq_left hv1]
      nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)]
    · rw [min_eq_right hv1]
      linarith
  linarith

theorem envelope {n : ℕ} {u : ℝ} (hu : |u| ≤ π) :
    |characteristic n u| ≤ exp (-((2:ℝ)^n/6)*min ((n:ℝ)*((2/π^2)*(u/2)^2)) 1) := by
  let a : ℝ := (2/π^2)*(u/2)^2
  have ha : 0 ≤ a := by dsimp [a];positivity
  have hu' : |u/2| ≤ π := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [pi_pos]
  have hcos₀ : 0 ≤ cos (u/2) := cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hu).1],by linarith [(abs_le.mp hu).2]⟩
  have hc : cos (u/2) ≤ exp (-a) := by
    apply le_trans (cos_le_one_sub_mul_cos_sq hu')
    change 1-a ≤ _
    linarith [add_one_le_exp (-a)]
  have hp := pow_le_pow_left₀ hcos₀ hc n
  rw [← Real.exp_nat_mul] at hp
  have hg := exp_gap (v:=(n:ℝ)*a) (mul_nonneg (Nat.cast_nonneg _) ha)
  rw [←neg_mul_eq_mul_neg] at hp
  apply (characteristic_bound n u).trans
  apply exp_le_exp.mpr
  change -((2:ℝ)^n/3)*(1-cos (u/2)^n) ≤ -((2:ℝ)^n/6)*min ((n:ℝ)*a) 1
  have hgap : min ((n:ℝ)*a) 1 / 2 ≤ 1-cos (u/2)^n := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (2:ℝ)^n)
  linarith
end

section
open MeasureTheory Real

-- Law of the sum of independent choices from {-w, 0, w}.

def kernel (ws : List ℤ) (u : ℝ) := (ws.map (fun w : ℤ => ternary (w*u))).prod

theorem kernel_continuous (ws : List ℤ) : Continuous (kernel ws) := by
  induction ws with
  | nil => exact continuous_const
  | cons w ws ih =>
    change Continuous (fun u : ℝ => ternary (w*u)*kernel ws u)
    unfold ternary
    fun_prop

theorem cos_orthogonal (k : ℤ) :
    (∫ u in -π..π, cos (k*u)) = if k=0 then 2*π else 0 := by
  by_cases hk : k=0
  · simp [hk];ring
  · rw [if_neg hk,intervalIntegral.integral_comp_mul_left cos (by exact_mod_cast hk),integral_cos]
    simp [mul_neg, Real.sin_int_mul_pi]

theorem integer_inversion (ws : List ℤ) (k : ℤ) :
    (∫ u in -π..π, cos (k*u)*kernel ws u) = (2*π)*atom ws k := by
  induction ws generalizing k with
  | nil =>
    simp only [kernel,List.map_nil,List.prod_nil,mul_one,cos_orthogonal,atom]
    split_ifs <;> ring
  | cons w ws ih =>
    let F (j : ℤ) (u : ℝ) := cos (j*u)*kernel ws u
    have hc (j : ℤ) : Continuous (F j) :=
      (continuous_cos.comp (continuous_const.mul continuous_id)).mul (kernel_continuous ws)
    have HF (j : ℤ) : IntervalIntegrable (F j) volume (-π) π := (hc j).intervalIntegrable _ _
    have h (u : ℝ) : cos (k*u)*kernel (w::ws) u =
        (F (k-w) u + F k u + F (k+w) u)/3 := by
      simp only [F,kernel,List.map_cons,List.prod_cons,ternary,Int.cast_sub,Int.cast_add,sub_mul,add_mul,
        cos_sub,cos_add]
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add ((HF _).add (HF _)) (HF _),
      intervalIntegral.integral_add (HF _) (HF _)]
    dsimp only [F]
    rw [ih,ih,ih,atom]
    ring

theorem weights_kernel {n : ℕ} (hn : Even n) (u : ℝ) :
    kernel (weights n) u = characteristic n u := by
  unfold kernel weights characteristic
  rw [List.map_map,← product_weights]
  congr 1
  apply List.map_congr_left
  intro w hw
  have ⟨t,ht⟩ := parity_weight hw
  obtain ⟨j,hj⟩ := hn
  have he : 2*(w/2)=w := by push_cast [hj] at ht;omega
  have hre : ((w/2 : ℤ) : ℝ)*2=w := by exact_mod_cast (by omega : w/2*2=w)
  change ternary (((w/2 : ℤ) : ℝ)*u) = ternary ((w:ℝ)*u/2)
  congr 1
  linarith [congrArg (fun a : ℝ => a*u) hre]

theorem row_inversion {n : ℕ} (hn : Even n) (k : ℤ) :
    (∫ u in -π..π, cos (k*u)*characteristic n u) = (2*π)*atom (weights n) k := by
  simpa only [weights_kernel hn] using integer_inversion (weights n) k
end

section


-- Each list entry records a separate choice history, including histories
-- that produce the same total.

theorem totals_length (ws : List ℤ) : (totals ws).length = 3^ws.length := by
  induction ws with
  | nil => simp [totals]
  | cons w ws ih => simp [totals,ih,pow_succ];omega

theorem count_shift (l : List ℤ) (k w : ℤ) :
    (l.map (·+w)).count k = l.count (k-w) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : a+w=k ↔ a=k-w := by omega
    simp [List.count_cons,ih,h]

theorem atom_frequency (ws : List ℤ) (k : ℤ) :
    atom ws k = ((totals ws).count k : ℝ) / (3:ℝ)^ws.length := by
  induction ws generalizing k with
  | nil =>
    by_cases h : k=0 <;> simp [atom,totals,h,eq_comm]
  | cons w ws ih =>
    rw [atom,ih,ih,ih]
    simp only [totals,List.count_append,count_shift,List.length_cons,Int.sub_eq_add_neg,
      show (fun x : ℤ => x-w)=(fun x => x+ -w) by rfl]
    push_cast
    simp only [neg_neg,sub_neg_eq_add,pow_succ]
    field_simp

-- The jth weight has the binomial multiplicity claimed in the question.

theorem count_succ (l : List ℕ) (j : ℕ) :
    (l.map Nat.succ).count (j+1) = l.count j := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.count_cons,ih]

theorem count_zero_succ (l : List ℕ) : (l.map Nat.succ).count 0 = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.count_cons,ih]

theorem multiplicity (n j : ℕ) : (bitCounts n).count j = n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> simp [bitCounts]
  | succ n ih =>
    cases j with
    | zero => simp [bitCounts,count_zero_succ,ih]
    | succ j => simp [bitCounts,count_succ,ih,Nat.choose_succ_succ,add_comm]

theorem signed_from_counts (n : ℕ) :
    signedWeights n = (bitCounts n).map (fun j : ℕ => (n:ℤ)-2*j) := by
  induction n with
  | zero => simp [signedWeights,bitCounts]
  | succ n ih =>
    simp only [bitCounts,signedWeights,ih,List.map_append,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro j _
      simp [Function.comp_def];omega
    · apply List.map_congr_left
      intro j _
      simp [Function.comp_def];omega
end

section
open Real Finset

theorem cos_sixth {x : ℝ} (hx : |x| ≤ 1) :
    |cos x - (1 - x^2/2 + x^4/24)| ≤ |x|^6/100 := by
  let z : ℂ := (x:ℂ)*Complex.I
  have hn : ‖z‖ = |x| := by simp [z]
  have h := Complex.exp_bound (x:=z) (n:=6) (hn.trans_le hx) (by decide)
  have ha := (Complex.abs_re_le_norm _).trans h
  have hs : (∑ m ∈ range 6, z^m/(m.factorial:ℂ)).re = 1-x^2/2+x^4/24 := by
    norm_num [sum_range_succ,z,mul_pow,← Complex.ofReal_pow,show Complex.I^5=Complex.I by rw [pow_succ,Complex.I_pow_four,one_mul],Complex.ext_iff,Complex.div_re,
      Complex.mul_re,Complex.mul_im,Complex.sq_norm, Nat.factorial]
    <;> ring
  have he : (Complex.exp z).re = cos x := by simp [z,Complex.exp_mul_I,← Complex.ofReal_cos]
  rw [Complex.sub_re,he,hs,hn] at ha
  norm_num [Nat.factorial] at ha
  linarith [abs_nonneg x,pow_nonneg (abs_nonneg x) 6]

theorem log_ternary_sixth {x : ℝ} (hx : |x| ≤ 1) :
    |log (ternary x) + x^2/3 + x^4/36| ≤ 2 * |x|^6 := by
  let y := 1-ternary x
  have hx2 : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_le.mp hx,abs_nonneg x,sq_nonneg (1-|x|)]
  have y₀ : 0 ≤ y := by dsimp [y,ternary];linarith [cos_le_one x]
  have yc := cos_bound hx
  have ydiff : |y-x^2/3| ≤ x^4/24 := by
    rw [abs_le] at yc ⊢
    dsimp [y,ternary]
    rw [show |x|^4=x^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]] at yc
    constructor <;> linarith [yc.1,yc.2,pow_nonneg (sq_nonneg x) 2]
  have yb : y ≤ x^2/2 := by
    have h4 : x^4 ≤ x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)]
    linarith [(abs_le.mp ydiff).2]
  have ylt : |y| < 1 := by rw [abs_of_nonneg y₀];linarith
  have hl := abs_log_sub_add_sum_range_le ylt 2
  rw [abs_of_nonneg y₀] at hl
  norm_num [sum_range_succ] at hl
  have hy3 : y^3 ≤ |x|^6/8 := by
    have h := pow_le_pow_left₀ y₀ yb 3
    rw [← abs_pow,abs_of_nonneg (show 0 ≤ x^6 by positivity)]
    linarith only [h]
  have hden : y^3/(1-y) ≤ |x|^6/4 := by
    rw [div_le_iff₀ (by linarith : 0<1-y)]
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 6) (show 0 ≤ 1/2-y by linarith)]
  have H := hl.trans hden
  have hs : |y-(x^2/3-x^4/36)| ≤ |x|^6/100 := by
    have ht := abs_le.mp (cos_sixth hx)
    apply abs_le.mpr
    dsimp [y,ternary]
    constructor <;> linarith [ht.1,ht.2,pow_nonneg (abs_nonneg x) 6]
  have hq : |y^2-(x^2/3)^2| ≤ |x|^6/12 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg y₀ (by positivity)),mul_comm]
    have h := mul_le_mul ydiff (show y+x^2/3 ≤ x^2 by linarith [sq_nonneg x])
      (add_nonneg y₀ (by positivity)) (show 0 ≤ x^4/24 by positivity)
    rw [← abs_pow,abs_of_nonneg (show 0 ≤ x^6 by positivity)]
    linarith only [h,pow_nonneg (sq_nonneg x) 3]
  have he : 1-y = ternary x := by dsimp [y];ring
  rw [he] at H
  apply abs_le.mpr
  rcases abs_le.mp H with ⟨a,b⟩
  rcases abs_le.mp hs with ⟨c,d⟩
  rcases abs_le.mp hq with ⟨e,f⟩
  constructor <;> linarith [pow_nonneg (abs_nonneg x) 6]
end

section
open Real

def momentSum (l : List ℝ) (j : ℕ) := (l.map (fun x => x^j)).sum

def residual (l : List ℝ) := (l.map (fun x => log (ternary x))).sum + momentSum l 2 / 3

theorem tiny_factor {x : ℝ} (hx : |x| ≤ 1/12) : 0 < ternary x ∧
    -(x^4/18) ≤ log (ternary x) + x^2/3 ∧ log (ternary x) + x^2/3 ≤ 0 := by
  have h := abs_le.mp (log_ternary_sixth (show |x|≤1 by linarith))
  have h2 : x^2 ≤ (1/12:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h6 : 2*|x|^6 ≤ x^4/36 := by
    rw [← abs_pow,abs_of_nonneg (show 0 ≤ x^6 by positivity)]
    nlinarith [mul_nonneg (show 0≤x^4 by positivity) (sub_nonneg.mpr h2),sq_nonneg (x^2)]
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hx).1,two_le_pi],by linarith [(abs_le.mp hx).2,two_le_pi]⟩
  refine ⟨by unfold ternary;linarith,?_,?_⟩ <;> linarith [h.1,h.2]

theorem list_expansion (l : List ℝ) (h : ∀ z ∈ l, |z| ≤ 1/12) :
    (l.map ternary).prod = exp (-(momentSum l 2)/3 + residual l) ∧
    -(momentSum l 4)/18 ≤ residual l ∧ residual l ≤ 0 ∧
    |residual l + momentSum l 4 /36| ≤ 2*momentSum l 6 := by
  induction l with
  | nil => simp [momentSum,residual]
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    obtain ⟨a,b,c,d⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    obtain ⟨hp,h₁,h₂⟩ := tiny_factor hx
    have h₃ := log_ternary_sixth (x:=x) (by linarith)
    rw [← abs_pow,abs_of_nonneg (show 0≤x^6 by positivity)] at h₃
    have hR : residual (x::l) = log (ternary x)+x^2/3+residual l := by
      simp only [residual,momentSum,List.map_cons,List.sum_cons];ring
    have hm (j : ℕ) : momentSum (x::l) j = x^j+momentSum l j := rfl
    rw [List.map_cons,List.prod_cons,hR,hm,hm,hm,a]
    refine ⟨?_,by linarith,by linarith,?_⟩
    · rw [show -(x^2+momentSum l 2)/3+(log (ternary x)+x^2/3+residual l) =
          log (ternary x)+(-momentSum l 2/3+residual l) by ring,exp_add (log (ternary x)),exp_log hp]
    · rw [abs_le] at h₃ d ⊢
      constructor <;> linarith [h₃.1,h₃.2,d.1,d.2]
end

section
open Real

def arguments (n : ℕ) (t : ℝ) := (signedWeights n).map (fun w : ℤ => (w:ℝ)*(t/(2*deviation n)))

theorem size_pos (n : ℕ) : 0 < rowSize n := by unfold rowSize;positivity

theorem dev_pos {n : ℕ} (hn : 0<n) : 0<deviation n := by unfold deviation; exact sqrt_pos.mpr (by have := size_pos n;positivity)

theorem dev_sq (n : ℕ) : deviation n ^ 2 = rowSize n*n/6 :=
  Real.sq_sqrt (by have := size_pos n; positivity)

theorem moments_args (n j : ℕ) (t : ℝ) :
    momentSum (arguments n t) j = (t/(2*deviation n))^j * rowSize n * walkAvg n (fun x : ℝ => x^j) := by
  unfold momentSum arguments rowSize
  rw [List.map_map]
  calc
    _ = ((signedWeights n).map (fun w : ℤ => (t/(2*deviation n))^j*(w:ℝ)^j)).sum := by
      congr 1
      apply List.map_congr_left
      intro w _
      simp [mul_pow,mul_comm]
    _ = _ := by
      rw [sum_weights n (fun x : ℝ => (t/(2*deviation n))^j*x^j),walk_mul];ring

theorem moments_scaled {n : ℕ} (hn : 0<n) (t : ℝ) :
    momentSum (arguments n t) 2 / 3 = t^2/2 ∧
    momentSum (arguments n t) 4 / 36 = correction n*t^4 ∧
    momentSum (arguments n t) 6 ≤ 54*t^6 / (rowSize n)^2 := by
  have hN := size_pos n
  have hB := dev_pos hn
  have hd := dev_sq n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [moments_args,moments_args,moments_args,second,fourth,sixth]
  simp only [div_pow,mul_pow]
  rw [show deviation n^4=(deviation n^2)^2 by ring,show deviation n^6=(deviation n^2)^3 by ring,hd]
  unfold correction
  have h0 : (n:ℝ) ≠ 0 := by positivity
  refine ⟨?_,?_,?_⟩
  · field_simp;ring
  · field_simp;ring
  · have h' : 15*(n:ℝ)^3-30*(n:ℝ)^2+16*n ≤ 16*(n:ℝ)^3 := by
      nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr hn'),pow_nonneg (show 0≤(n:ℝ) by positivity) 3]
    calc
      _ ≤ t^6/(2^6*(rowSize n*n/6)^3)*rowSize n*(16*(n:ℝ)^3) := by gcongr
      _ = _ := by field_simp; ring

theorem abs_weight {n : ℕ} {w : ℤ} (hw : w ∈ signedWeights n) : |(w:ℝ)| ≤ n := by
  induction n generalizing w with
  | zero => simp [signedWeights] at hw; simp [hw]
  | succ n ih =>
    simp only [signedWeights,List.mem_append,List.mem_map] at hw
    rcases hw with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;> have h := abs_le.mp (ih hv) <;>
      rw [abs_le] <;> push_cast <;> constructor <;> linarith [h.1,h.2]

theorem args_product (n : ℕ) (t : ℝ) :
    ((arguments n t).map ternary).prod = characteristic n (t/deviation n) := by
  unfold arguments characteristic
  rw [List.map_map,← product_weights]
  congr 1
  apply List.map_congr_left
  intro w _
  change ternary ((w:ℝ)*(t/(2*deviation n))) = ternary ((w:ℝ)*(t/deviation n)/2)
  apply congrArg ternary
  ring
end

section
open Real

theorem correction_bounds {n : ℕ} (hn : 0<n) :
    0 ≤ correction n ∧ correction n ≤ 1/(4*rowSize n) := by
  have hN := size_pos n
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' : 2/(n:ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold correction
  exact ⟨by positivity [(by linarith : 0≤3-2/(n:ℝ))],by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0≤2/(n:ℝ) by positivity) hN.le]⟩

theorem central_estimate {n : ℕ} (hn : 0<n) {t : ℝ}
    (small : (n:ℝ)*|t|/(2*deviation n) ≤ 1/12) (hfour : t^4 / rowSize n ≤ 1) :
    |characteristic n (t/deviation n) - exp (-(t^2/2))*(1-correction n*t^4)| ≤
      exp (-(t^2/2))*(108*t^6+t^8)/(rowSize n)^2 := by
  have hN := size_pos n
  have hB := dev_pos hn
  let l := arguments n t
  have htiny (z : ℝ) (hz : z ∈ l) : |z| ≤ 1/12 := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    rw [abs_mul,abs_div,abs_of_pos (mul_pos two_pos hB),← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_weight hw) (abs_nonneg t)) (by positivity)).trans small
  obtain ⟨ha,hb,hc,hd⟩ := list_expansion l htiny
  obtain ⟨m2,m4,m6⟩ := moments_scaled hn t
  change momentSum l 2/3 = _ at m2
  change momentSum l 4/36 = _ at m4
  change momentSum l 6 ≤ _ at m6
  change ((arguments n t).map ternary).prod = _ at ha
  rw [args_product,neg_div,m2,exp_add] at ha
  have hcoef := correction_bounds hn
  have hden : 2*(correction n*t^4) ≤ t^4/rowSize n := by
    have h := mul_le_mul_of_nonneg_right hcoef.2 (show 0≤t^4 by positivity)
    calc
      _ ≤ 2*(1/(4*rowSize n)*t^4) := by linarith
      _ ≤ t^4/rowSize n := by field_simp; nlinarith [sq_nonneg (t^2)]
  have hres : |residual l| ≤ t^4/rowSize n := by rw [abs_of_nonpos hc];linarith
  have hres2 := pow_le_pow_left₀ (abs_nonneg _) hres 2
  have he := exp_bound (x:=residual l) (n:=2) (hres.trans hfour) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hsum : |exp (residual l) - (1-correction n*t^4)| ≤ (108*t^6+t^8)/(rowSize n)^2 := by
    have h2 : |residual l|^2 ≤ t^8/(rowSize n)^2 := by
      calc
        _ ≤ (t^4/rowSize n)^2 := hres2
        _ = _ := by ring
    rw [sq_abs] at h2
    rw [m4] at hd
    rw [abs_le] at hd he ⊢
    have h6 : 2*momentSum l 6 ≤ 108*t^6/rowSize n^2 := by
      calc
        _ ≤ 2*(54*t^6/rowSize n^2) := by linarith only [m6]
        _ = _ := by ring
    rw [add_div]
    constructor <;> linarith only [hd.1,hd.2,he.1,he.2,h2,h6,sq_nonneg (residual l)]
  rw [ha,← mul_sub,abs_mul,abs_of_pos (exp_pos _),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsum (exp_pos _).le
end

section
open Real Filter
open scoped Topology

def regularRow (n : ℕ) := 100 ≤ n ∧ 216*(n:ℝ)^3 ≤ rowSize n ∧ (n:ℝ)^4 ≤ rowSize n

theorem eventually_regular : ∀ᶠ n : ℕ in atTop, regularRow n := by
  have h₃ := (tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1:ℝ)<2 by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ)<1/216 by norm_num))
  have h₄ := (tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1:ℝ)<2 by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [eventually_ge_atTop 100,h₃,h₄] with n hN h3 h4
  change (n:ℝ)^3 /rowSize n < 1/216 at h3
  change (n:ℝ)^4 /rowSize n < 1 at h4
  have a := (div_lt_iff₀ (size_pos n)).mp h3
  have b := (div_lt_iff₀ (size_pos n)).mp h4
  exact ⟨hN,by linarith,by linarith⟩

theorem window_sizes {n : ℕ} (hr : regularRow n) :
    (n:ℝ)^2/(2*deviation n) ≤ 1/12 ∧ (n:ℝ) ≤ π*deviation n ∧
    deviation n ≤ rowSize n ∧ (n:ℝ)^2/(2*π^2) ≤ rowSize n/6 := by
  obtain ⟨h100,h3,h4⟩ := hr
  have hn : (100:ℝ)≤n := by exact_mod_cast h100
  have hn0 : 0<n := by omega
  have hB := dev_pos hn0
  have hN := size_pos n
  have h3n := mul_le_mul_of_nonneg_right h3 (show 0≤(n:ℝ) by positivity)
  have hsq : 6*(n:ℝ)^2 ≤ deviation n := by nlinarith [dev_sq n,sq_nonneg ((n:ℝ)^2),sq_nonneg (deviation n+6*(n:ℝ)^2)]
  have hnn : (n:ℝ)^2 ≥ n := by nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤(n:ℝ)-1 by linarith)]
  have hnn3 : (n:ℝ)^3 ≥ (n:ℝ)^2 := by nlinarith [mul_nonneg (show 0≤(n:ℝ)^2 by positivity) (show 0≤(n:ℝ)-1 by linarith)]
  have hnN : (n:ℝ) ≤ rowSize n := by linarith [sq_nonneg (n:ℝ)]
  refine ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),?_,?_,?_⟩
  · nlinarith [mul_nonneg (show 0≤π-1 by linarith [two_le_pi]) hB.le]
  · have hsqB : deviation n ^2 ≤ rowSize n^2 := by
      rw [dev_sq];nlinarith [mul_le_mul_of_nonneg_left hnN hN.le,sq_nonneg (rowSize n)]
    nlinarith [sq_nonneg (rowSize n-deviation n),sq_nonneg (rowSize n+deviation n)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (π-1),two_le_pi,mul_nonneg hN.le (show 0≤π^2-1 by nlinarith [two_le_pi,sq_nonneg (π-1)]),sq_nonneg (n:ℝ)]

theorem outer_estimate {n : ℕ} (hr : regularRow n) {t : ℝ}
    (lo : (n:ℝ) ≤ |t|) (hi : |t| ≤ π*deviation n) :
    |characteristic n (t/deviation n)| ≤ exp (-((n:ℝ)^2/(2*π^2))) := by
  have hn : 0<n := by have := hr.1;omega
  have hB := dev_pos hn
  have hN := size_pos n
  have hu : |t/deviation n| ≤ π := by rwa [abs_div,abs_of_pos hB,div_le_iff₀ hB]
  apply (envelope hu).trans
  apply exp_le_exp.mpr
  rw [neg_mul];apply neg_le_neg
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have eq : (2:ℝ)^n/6*((n:ℝ)*((2/π^2)*(t/deviation n/2)^2)) = t^2/(2*π^2) := by
      change rowSize n / 6 * _ = _
      simp only [div_pow,dev_sq]
      field_simp
    rw [eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [sq_abs] using pow_le_pow_left₀ (Nat.cast_nonneg n) lo 2
  · simpa [rowSize] using (window_sizes hr).2.2.2

theorem outer_decay {n : ℕ} (hr : regularRow n) :
    exp (-((n:ℝ)^2/(2*π^2))) ≤ ((rowSize n)^3)⁻¹ ∧
    exp (-((n:ℝ)^2/4)) ≤ ((rowSize n)^2)⁻¹ := by
  have h100 : (100:ℝ) ≤ n := by exact_mod_cast hr.1
  have hp : π^2 ≤ 16 := by nlinarith [Real.pi_lt_four,pi_pos,mul_nonneg (show 0≤4-π by linarith [Real.pi_lt_four]) (show 0≤4+π by positivity)]
  have hN (k : ℕ) : ((rowSize n)^k)⁻¹ = exp (-((k:ℝ)*n*log 2)) := by
    unfold rowSize
    rw [exp_neg,show (k:ℝ)*n*log 2=(k:ℝ)*((n:ℝ)*log 2) by ring,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [hN,hN]
  have hl : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> apply exp_le_exp.mpr <;> norm_num
  · rw [le_div_iff₀ (by positivity)]
    have a := mul_le_mul_of_nonneg_left hl (show 0≤3*(n:ℝ) by positivity)
    have b := mul_le_mul_of_nonneg_right a (show 0≤2*π^2 by positivity)
    nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr h100),mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr hp)]
  · nlinarith [mul_le_mul_of_nonneg_left hl (show 0≤2*(n:ℝ) by positivity),mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr h100)]
end

section
open MeasureTheory Set Real

def band (n : ℕ) := Icc (-(π*deviation n)) (π*deviation n)

def extended (n : ℕ) := (band n).indicator (fun t => characteristic n (t/deviation n))

def approxKernel (n : ℕ) (t : ℝ) := exp (-(t^2/2))*(1-correction n*t^4)

def majorant (t : ℝ) := exp (-(t^2/2))*(108*t^6+t^8) + exp (-(t^2/4))*(1+t^4)

theorem majorant_pos (t : ℝ) : 0 ≤ majorant t := by unfold majorant;positivity

theorem global_bound {n : ℕ} (hr : regularRow n) (t : ℝ) :
    |extended n t - approxKernel n t| ≤ majorant t/(rowSize n)^2 +
      (band n).indicator (fun _ => ((rowSize n)^3)⁻¹) t := by
  have hn : 0<n := by have := hr.1;omega
  have hB := dev_pos hn
  have hN := size_pos n
  have h1 : 1 ≤ rowSize n := by unfold rowSize;exact one_le_pow₀ (by norm_num)
  obtain ⟨hs,hb,-,-⟩ := window_sizes hr
  have hd := outer_decay hr
  have hind : 0 ≤ (band n).indicator (fun _ : ℝ => ((rowSize n)^3)⁻¹) t :=
    indicator_nonneg (fun _ _ => by positivity) _
  by_cases ht : |t| ≤ n
  · have htB : t ∈ band n := abs_le.mp (ht.trans hb)
    have hs' : (n:ℝ)*|t|/(2*deviation n) ≤ 1/12 := by
      apply le_trans _ hs
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [sq] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    have ht4 := pow_le_pow_left₀ (abs_nonneg t) ht 4
    rw [← abs_pow,abs_of_nonneg (show 0≤t^4 by positivity)] at ht4
    have h4 : t^4 /rowSize n ≤ 1 := (div_le_iff₀ hN).mpr (by linarith [hr.2.2])
    rw [extended,indicator_of_mem htB]
    exact (central_estimate hn hs' h4).trans (le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)) hind)
  · have hlo : (n:ℝ) ≤ |t| := le_of_lt (lt_of_not_ge ht)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg n) hlo 2
    rw [sq_abs] at hsq
    have hexp : exp (-(t^2/4)) ≤ ((rowSize n)^2)⁻¹ := (exp_le_exp.mpr (by linarith)).trans hd.2
    have hc : correction n ≤ 1 := (correction_bounds hn).2.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    have hap : |approxKernel n t| ≤ majorant t/(rowSize n)^2 := by
      have hab : |1-correction n*t^4| ≤ 1+t^4 := by
        rw [abs_le]
        have hmul := mul_le_mul_of_nonneg_right hc (show 0≤t^4 by positivity)
        constructor <;> nlinarith [mul_nonneg (correction_bounds hn).1 (show 0≤t^4 by positivity)]
      rw [approxKernel,abs_mul,abs_of_pos (exp_pos _),show -(t^2/2)=-(t^2/4)+ -(t^2/4) by ring,exp_add,mul_assoc]
      unfold majorant
      calc
        _ ≤ exp (-(t^2/4))*(((rowSize n)^2)⁻¹*(1+t^4)) := by gcongr
        _ = exp (-(t^2/4))*(1+t^4)/(rowSize n)^2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hext : |extended n t| ≤ (band n).indicator (fun _ : ℝ => ((rowSize n)^3)⁻¹) t := by
      by_cases h : t ∈ band n
      · simp only [extended,indicator_of_mem h]
        exact (outer_estimate hr hlo (abs_le.mpr h)).trans hd.1
      · simp [extended,indicator_of_notMem h]
    exact (abs_sub _ _).trans (by linarith)
end

section
open MeasureTheory ProbabilityTheory Real
open scoped ContDiff ENNReal NNReal

theorem char_standard : charFun (gaussianReal 0 1) = fun t : ℝ => (bell t : ℂ) := by
  funext t
  rw [charFun_gaussianReal]
  unfold bell
  push_cast
  simp [Complex.ofReal_exp]

theorem deriv_ofReal_bell (m : ℕ) :
    iteratedDeriv m (fun t : ℝ => (bell t : ℂ)) = fun t => ((iteratedDeriv m bell t : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext t
    have h : ContDiff ℝ (k+1 : ℕ) bell := by unfold bell;fun_prop
    have hd : Differentiable ℝ (iteratedDeriv k bell) := h.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
    exact (hd t).hasDerivAt.ofReal_comp.deriv

theorem fourth_bell (x : ℝ) : iteratedDeriv 4 bell x = hermite4 x*bell x := by
  unfold bell
  rw [iteratedDeriv_eq_iterate,Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have H : Polynomial.hermite 4 = Polynomial.X^4 - 6*Polynomial.X^2 + 3 := by
    norm_num [Polynomial.hermite_succ,Polynomial.hermite_zero,Polynomial.derivative_mul,
      Polynomial.derivative_sub,Polynomial.derivative_pow]
    <;> ring
  rw [H]
  norm_num [hermite4,map_ofNat]
  <;> ring

theorem cosine_identity (j : ℕ) (x : ℝ) (hj : j=0 ∨ j=4) :
    (∫ t : ℝ, (t^j * cos (x*t))*bell t) =
       sqrt (2*π) * (if j=0 then 1 else hermite4 x) * bell x := by
  let μ := gaussianReal 0 1
  have hmem : MemLp id (j:ℝ≥0∞) μ := memLp_id_gaussianReal' _ (by simp)
  have H := iteratedDeriv_charFun (t:=x) hmem
  have hi : Complex.I^j = 1 := by rcases hj with rfl|rfl <;> norm_num
  rw [hi,one_mul] at H
  change iteratedDeriv j (charFun (gaussianReal 0 1)) x = _ at H
  rw [char_standard,deriv_ofReal_bell] at H
  let F (t : ℝ) : ℂ := (t:ℂ)^j*Complex.exp ((x:ℂ)*t*Complex.I)
  have hint : Integrable F μ := by
    apply (hmem.integrable_norm_pow').mono' (by dsimp [F];fun_prop)
    apply Filter.Eventually.of_forall; intro t
    simp [F,norm_mul,norm_pow,← Complex.ofReal_mul]
  have hRe (t : ℝ) : (F t).re = t^j*cos (x*t) := by
    simp [F,← Complex.ofReal_mul,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_pow,Complex.mul_re]
  have hc := congrArg Complex.re H
  change iteratedDeriv j bell x = (∫ t, F t ∂μ).re at hc
  replace hc : iteratedDeriv j bell x = ∫ t, (F t).re ∂μ := hc.trans (integral_re hint).symm
  simp_rw [hRe] at hc
  rw [show μ=gaussianReal 0 1 by rfl,integral_gaussianReal_eq_integral_smul (by norm_num)] at hc
  have hd (t : ℝ) : gaussianPDFReal 0 1 t • (t^j*cos (x*t)) =
      (sqrt (2*π))⁻¹ * ((t^j*cos (x*t))*bell t) := by
    simp [gaussianPDFReal_def,bell,smul_eq_mul,neg_div];ring
  simp_rw [hd] at hc
  rw [integral_const_mul] at hc
  have hp : 0 < sqrt (2*π) := by positivity
  rcases hj with rfl|rfl
  · simpa using (show (∫ t : ℝ, (t^0*cos (x*t))*bell t) = sqrt (2*π)*iteratedDeriv 0 bell x by
      rw [hc];field_simp)
  · simp only [OfNat.ofNat_ne_zero,if_false]
    rw [mul_assoc, ← fourth_bell]
    rw [hc];field_simp
    simp only [mul_comm x]
end

section
open MeasureTheory Real Set

theorem monomial_integrable (j : ℕ) {b : ℝ} (hb : 0<b) :
    Integrable (fun t : ℝ => t^j*exp (-b*t^2)) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hb (s:=(j:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) j])

theorem majorant_integrable : Integrable majorant := by
  have h := (((monomial_integrable 6 (by norm_num : 0<(1/2:ℝ))).const_mul 108).add
    (monomial_integrable 8 (by norm_num : 0<(1/2:ℝ)))).add
    ((monomial_integrable 0 (by norm_num : 0<(1/4:ℝ))).add
    (monomial_integrable 4 (by norm_num : 0<(1/4:ℝ))))
  apply h.congr
  apply Filter.Eventually.of_forall
  intro t
  dsimp [majorant]
  ring_nf

theorem cosine_integrable {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun t => cos (x*t)*f t) :=
  hf.bdd_mul (c:=1) ((continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using abs_cos_le_one (x*t))

theorem bell_moment_integrable (j : ℕ) : Integrable (fun t : ℝ => t^j*bell t) := by
  convert monomial_integrable j (by norm_num : 0<(1/2:ℝ)) using 1
  funext t
  unfold bell
  ring_nf

theorem cos_moment_integrable (j : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ => (t^j*cos (x*t))*bell t) := by
  convert cosine_integrable (bell_moment_integrable j) x using 1
  funext t
  ring

theorem kernel_transform (n : ℕ) (x : ℝ) :
    (∫ t : ℝ, cos (x*t)*approxKernel n t) =
       (2*π)*((1-correction n*hermite4 x)*density x) := by
  have h (t : ℝ) : cos (x*t)*approxKernel n t =
       ((t^0*cos (x*t))*bell t) - correction n*((t^4*cos (x*t))*bell t) := by
    unfold approxKernel bell
    ring
  simp_rw [h]
  rw [integral_sub (cos_moment_integrable 0 x) ((cos_moment_integrable 4 x).const_mul _),
     integral_const_mul,cosine_identity 0 x (Or.inl rfl),cosine_identity 4 x (Or.inr rfl)]
  simp only [if_true, OfNat.ofNat_ne_zero, if_false, mul_one]
  have hπ : 0 < 2*π := by positivity
  have hs := Real.sq_sqrt hπ.le
  unfold density
  field_simp
  nlinarith only [congrArg (fun a : ℝ => a*(1-correction n*hermite4 x)*bell x) hs]

theorem approx_integrable (n : ℕ) (x : ℝ) : Integrable (fun t => cos (x*t)*approxKernel n t) := by
  convert (cos_moment_integrable 0 x).sub ((cos_moment_integrable 4 x).const_mul (correction n)) using 1
  funext t
  dsimp [approxKernel,bell]
  ring

theorem ext_integrable {n : ℕ} (hn : Even n) (x : ℝ) : Integrable (fun t => cos (x*t)*extended n t) := by
  let f (t : ℝ) := cos (x*t)*kernel (weights n) (t/deviation n)
  have hc : Continuous f := (continuous_cos.comp (continuous_const.mul continuous_id)).mul
    ((kernel_continuous _).comp (continuous_id.div_const _))
  have hI : IntegrableOn f (band n) := hc.continuousOn.integrableOn_compact isCompact_Icc
  apply ((integrable_indicator_iff measurableSet_Icc).mpr hI).congr
  apply Filter.Eventually.of_forall
  intro t
  change (band n).indicator f t = cos (x*t)*extended n t
  by_cases ht : t ∈ band n <;> simp [extended,ht,f,weights_kernel hn]

theorem integrated_bound {n : ℕ} (hr : regularRow n) (hn : Even n) (x : ℝ) :
    |(∫ t : ℝ, cos (x*t)*extended n t) - (∫ t : ℝ, cos (x*t)*approxKernel n t)| ≤
      ((∫ t : ℝ, majorant t)+2*π)/(rowSize n)^2 := by
  let M := rowSize n
  let B := deviation n
  have hM : 0<M := size_pos n
  have hB : 0<B := dev_pos (by have := hr.1;omega)
  have hBM : B ≤ M := (window_sizes hr).2.2.1
  let g (t : ℝ) := majorant t/M^2
  let q := (band n).indicator (fun _ : ℝ => (M^3)⁻¹)
  have hg : Integrable g := majorant_integrable.div_const _
  have hq : Integrable q := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [band]))
  have hab : -(π*B) ≤ π*B := neg_le_self (by positivity)
  have H : |∫ t : ℝ, (cos (x*t)*extended n t - cos (x*t)*approxKernel n t)| ≤ ∫ t, g t + q t := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (f:=fun t : ℝ => cos (x*t)*extended n t - cos (x*t)*approxKernel n t) (hg.add hq)
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (global_bound hr t)
  rw [← integral_sub (ext_integrable hn x) (approx_integrable n x)] 
  have hQ : (∫ t : ℝ, q t) = (π*B- -(π*B))*(M^3)⁻¹ := by
    dsimp [q,band]
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
    change volume.real (Icc (-(π*B)) (π*B)) * _ = _
    rw [Real.volume_real_Icc_of_le hab]
  rw [integral_add hg hq,hQ] at H
  have hG : (∫ t, g t) = (∫ t : ℝ, majorant t)/M^2 := integral_div ..
  rw [hG] at H
  apply H.trans
  change _ ≤ ((∫ t : ℝ, majorant t)+2*π)/M^2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hBM (show 0 ≤ 2*π*M^2 by positivity)]
end

section
open MeasureTheory Real Set Filter
open scoped Topology

theorem rescaled_inversion {n : ℕ} (hn : Even n) (hp : 0<n) (k : ℤ) :
    (∫ t : ℝ, cos ((k:ℝ)/deviation n*t)*extended n t) =
      (2*π)*(deviation n * atom (weights n) k) := by
  let B := deviation n
  let f (u : ℝ) := cos ((k:ℝ)*u)*characteristic n u
  have hB : 0<B := dev_pos hp
  have hab : -(π*B) ≤ π*B := neg_le_self (by positivity)
  have h (t : ℝ) : cos ((k:ℝ)/deviation n*t)*extended n t =
      (band n).indicator (fun t => f (B⁻¹*t)) t := by
    by_cases ht : t ∈ band n
    · simp only [extended,indicator_of_mem ht,f]
      change cos ((k:ℝ)/B*t)*characteristic n (t/B) =
        cos ((k:ℝ)*(B⁻¹*t))*characteristic n (B⁻¹*t)
      rw [show (k:ℝ)/B*t=k*(B⁻¹*t) by ring, show t/B = B⁻¹*t by ring]
    · simp [extended,ht]
  simp_rw [h]
  unfold band
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_comp_mul_left f (inv_ne_zero hB.ne')]
  rw [show B⁻¹* -(π*B) = -π by field_simp,show B⁻¹*(π*B)=π by field_simp,inv_inv,smul_eq_mul]
  change B*(∫ u in -π..π, cos ((k:ℝ)*u)*characteristic n u) = _
  rw [row_inversion hn]
  dsimp [B];ring

def errorConstant : ℝ := ((∫ t : ℝ, majorant t)+2*π)/(2*π)

theorem errorConstant_pos : 0<errorConstant := by
  have h : 0 ≤ ∫ t : ℝ, majorant t := MeasureTheory.integral_nonneg (fun t => majorant_pos t)
  unfold errorConstant
  positivity

theorem expansion {n : ℕ} (hr : regularRow n) (hn : Even n) (k : ℤ) :
   let x := (k:ℝ)/deviation n
   |deviation n*atom (weights n) k - (1-correction n*hermite4 x)*density x| ≤
      errorConstant/(rowSize n)^2 := by
  dsimp only
  have h := integrated_bound hr hn ((k:ℝ)/deviation n)
  rw [rescaled_inversion hn (by have := hr.1;omega) k,kernel_transform,← mul_sub,
      abs_mul,abs_of_pos (show 0<2*π by positivity)] at h
  unfold errorConstant
  rw [div_div, mul_comm (2*π),← div_div]
  exact (le_div_iff₀ (show 0<2*π by positivity)).mpr (by simpa [mul_comm] using h)

theorem polynomial_bound (x : ℝ) : |hermite4 x| * density x ≤ 23 / sqrt (2*π) := by
  let u := x^2/2
  have hu : 0≤u := by dsimp [u];positivity
  have h2 := Real.pow_div_factorial_le_exp u hu 2
  have h1 := Real.pow_div_factorial_le_exp u hu 1
  have h0 := Real.one_le_exp hu
  norm_num at h1 h2
  have hsum : |hermite4 x| ≤ 23*exp u := by
    unfold hermite4
    rw [abs_le]
    dsimp [u] at h0 h1 h2 ⊢
    constructor <;> nlinarith [sq_nonneg (x^2),sq_nonneg x]
  unfold density bell
  change |hermite4 x| * (exp (-u)/sqrt (2*π)) ≤ _
  rw [exp_neg,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rwa [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]

theorem sharp {n : ℕ} (hr : regularRow n) (hn : Even n)
    (hlarge : errorConstant/(rowSize n) ≤ 3*density 0/32) :
    (3*density 0/32)/rowSize n ≤ |deviation n*atom (weights n) 0 - density 0| ∧
    ∀ k : ℤ, |deviation n*atom (weights n) k - density ((k:ℝ)/deviation n)| ≤
      (errorConstant+23/sqrt (2*π))/rowSize n := by
  let M := rowSize n
  have hM : 0<M := size_pos n
  have hM1 : 1≤M := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hp : 0<n := by have := hr.1;omega
  have hd : 0 < density 0 := by unfold density bell;positivity
  have hnc : (1:ℝ)≤n := by exact_mod_cast hp
  have hlc : (1/16:ℝ)/M ≤ correction n := by
    unfold correction;change _ ≤ (3-2/(n:ℝ))/(16*M)
    have hn' : 2/(n:ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  constructor
  · have h := expansion hr hn 0
    simp only [Int.cast_zero,zero_div] at h
    rw [show hermite4 0 = 3 by norm_num [hermite4]] at h
    have hv := (abs_le.mp h).2
    have hlower := mul_le_mul_of_nonneg_right hlc (show 0 ≤ 3*density 0 by positivity)
    have hs : errorConstant/M^2 ≤ (3*density 0/32)/M := by
      rw [sq,← div_div]
      exact div_le_div_of_nonneg_right hlarge hM.le
    change _ ≤ |deviation n*atom (weights n) 0-density 0|
    apply le_trans _ (neg_le_abs _)
    change _ ≤ -(deviation n*atom (weights n) 0-density 0)
    change _ ≤ errorConstant/M^2 at hv
    ring_nf at hlower hs hv ⊢
    linarith
  · intro k
    let x := (k:ℝ)/deviation n
    have he := expansion hr hn k
    have hd' : 0 ≤ density x := by unfold density bell;positivity
    have hc := correction_bounds hp
    have hc' : correction n ≤ 1/M := by
      apply le_trans hc.2
      change 1/(4*M) ≤ 1/M
      field_simp
      linarith
    have hpart : |correction n*hermite4 x*density x| ≤ (23/sqrt (2*π))/M := by
      rw [abs_mul,abs_mul,abs_of_nonneg hc.1,abs_of_nonneg hd',mul_assoc]
      calc
        _ ≤ (1/M)*(23/sqrt (2*π)) := mul_le_mul hc' (polynomial_bound x) (by positivity) (by positivity)
        _ = _ := by ring
    have he' : errorConstant/M^2 ≤ errorConstant/M := by
      apply div_le_div_of_nonneg_left errorConstant_pos.le hM
      nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hM1)]
    calc
      _ = |(deviation n*atom (weights n) k-(1-correction n*hermite4 x)*density x) -
          (correction n*hermite4 x*density x)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ errorConstant/M + (23/sqrt (2*π))/M := add_le_add (he.trans he') hpart
      _ = _ := by ring
end

section
open Filter Real
open scoped Topology

theorem answer :
    (∀ n j : ℕ, (bitCounts n).count j = n.choose j) ∧
    (∀ n : ℕ, weights n = (bitCounts n).map (fun j : ℕ => ((n:ℤ)-2*j)/2)) ∧
    (∀ n : ℕ, (weights n).length = 2^n) ∧
    (∀ (n : ℕ) (k : ℤ), atom (weights n) k =
      ((totals (weights n)).count k : ℝ) / (3:ℝ)^(2^n : ℕ)) ∧
    ∃ K c C : ℝ, 0<K ∧ 0<c ∧ 0<C ∧
      ∀ᶠ n : ℕ in atTop, Even n →
        (∀ k : ℤ, let x := (k:ℝ)/deviation n
          |deviation n*atom (weights n) k -
            (1-correction n*hermite4 x)*density x| ≤ K/(rowSize n)^2) ∧
        c/rowSize n ≤ |deviation n*atom (weights n) 0-density 0| ∧
        (∀ k : ℤ, |deviation n*atom (weights n) k-density ((k:ℝ)/deviation n)| ≤ C/rowSize n) := by
  have hlen (n : ℕ) : (weights n).length = 2^n := by simp [weights,weights_length]
  refine ⟨multiplicity,?_,hlen,?_,errorConstant,3*density 0/32,errorConstant+23/sqrt (2*π),
    errorConstant_pos,?_,?_,?_⟩
  · intro n
    simp [weights,signed_from_counts n,List.map_map,Function.comp_def]
  · intro n k
    rw [atom_frequency,hlen]
  · unfold density bell;positivity
  · have := errorConstant_pos
    positivity
  · have hc : 0<3*density 0/32 := by unfold density bell;positivity
    have hM := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (errorConstant/(3*density 0/32)))
    filter_upwards [eventually_regular,hM] with n hr hlarge
    intro hn
    refine ⟨expansion hr hn,sharp hr hn ?_⟩
    apply (div_le_iff₀ (size_pos n)).mpr
    simpa only [rowSize,mul_comm] using (div_le_iff₀ hc).mp hlarge
end

end OMA.S_mo_8573

theorem OMA.solution : type_of% @OMA.S_mo_8573.main :=
  OMA.S_mo_8573.answer
