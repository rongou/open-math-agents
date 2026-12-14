import OMAStatements.S_mo_45416

/-!
# Coefficient transfer and summation along diagonals

Let A(z) generate the central binomial coefficients divided by 16^n.
Its coefficient recurrence implies (1-z/4) A(z)^2 = 1. Multiplication
by (1-z/4) A(z) therefore explicitly inverts convolution by A. Apply
this to the two sequences b(n) and n b(n). The inverse coefficients are
nonnegative, since b(n+1) is at least b(n)/4. When the resulting double
sum is regrouped by n=j+k, its numerator becomes (n+r)b(n), cancelling
one power of the denominator. The estimate b(n) ≤ 1/(n+1) gives an
absolutely summable bound on the diagonals for every complex parameter.
-/

noncomputable section
namespace OMA.S_mo_45416

section
open Finset PowerSeries

theorem a_zero : a 0 = 1 := by norm_num [a]

theorem b_zero : b 0 = 1 := by norm_num [b]

theorem a_pos (n : ℕ) : 0 < a n := by unfold a; positivity [Nat.centralBinom_pos n]

theorem b_pos (n : ℕ) : 0 < b n := by unfold b; positivity [Nat.centralBinom_pos n]

theorem a_rec (n : ℕ) : (n+1:ℝ)*a (n+1)=(2*n+1)*a n/8 := by
  have h : ((n:ℝ)+1)*(n+1).centralBinom = 2*(2*n+1)*n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold a
  rw [pow_succ];field_simp;nlinarith only [h]

theorem b_rec (n : ℕ) : 4*(n+1:ℝ)^2*b (n+1)=(2*n+1)^2*b n := by
  have h : ((n:ℝ)+1)*(n+1).centralBinom = 2*(2*n+1)*n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold b
  simp only [pow_succ (16:ℝ) n]
  field_simp
  first | nlinarith only [congrArg (fun x : ℝ => x^2) h] | nlinarith only [congrArg (fun x : ℝ => 4*(16:ℝ)^n*x^2) h]

theorem b_upper (n : ℕ) : b n ≤ 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp [b_zero]
  | succ n ih =>
    have h0 := b_pos n
    have h1 := b_pos (n+1)
    have he := b_rec n
    have hi := (le_div_iff₀ (by positivity)).mp ih
    push_cast
    apply (le_div_iff₀ (by positivity)).mpr
    have h : (2*(n:ℝ)+1)^2*(n+2) ≤ 4*(n+1)^3 := by nlinarith
    apply le_of_mul_le_mul_left (a:=4*((n:ℝ)+1)^2) _ (by positivity)
    calc
      _ = ((2*(n:ℝ)+1)^2*(n+2))*b n := by nlinarith only [congrArg (fun x : ℝ => x*(n+2)) he]
      _ ≤ 4*((n:ℝ)+1)^3 * b n := mul_le_mul_of_nonneg_right h h0.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤4*((n:ℝ)+1)^2 by positivity)]

theorem b_step_lower (n : ℕ) : b n/4 ≤ b (n+1) := by
  have h := b_rec n
  have z := b_pos n
  have he : ((n:ℝ)+1)^2 ≤ (2*n+1)^2 := by gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply le_of_mul_le_mul_left (a:=4*((n:ℝ)+1)^2) _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right he z.le,h]

def A : PowerSeries ℝ := PowerSeries.mk a

def P : PowerSeries ℝ := 1 - X * C (1/4:ℝ)

theorem differential : P * derivative ℝ A = C (1/8:ℝ)*A := by
  ext n
  cases n with
  | zero =>
    simp only [P,A,sub_mul,one_mul,mul_assoc,map_sub,coeff_zero_X_mul,sub_zero,coeff_C_mul,PowerSeries.coeff_derivative,coeff_mk]
    norm_num [a,Nat.centralBinom]
  | succ n =>
    simp only [P,A,sub_mul,one_mul,mul_assoc,map_sub,coeff_succ_X_mul,coeff_C_mul,
      PowerSeries.coeff_derivative,coeff_mk,Nat.cast_succ]
    have h := a_rec (n+1)
    push_cast at h
    linarith only [h]

theorem generating_identity : P*A*A=1 := by
  have hD : derivative ℝ (P*A*A)=0 := by
    have hP : derivative ℝ P = -C (1/4:ℝ) := by simp [P,Derivation.leibniz,PowerSeries.derivative_one]
    have h := differential
    simp only [Derivation.leibniz,smul_eq_mul,hP]
    have hc : C (1/4:ℝ) = (2:PowerSeries ℝ)*C (1/8:ℝ) := by
      rw [two_mul,← map_add];norm_num
    rw [hc]
    linear_combination 2*A*h
  ext n
  cases n with
  | zero => simp [P,A,PowerSeries.coeff_zero_eq_constantCoeff_apply,a_zero]
  | succ n =>
    have h := congrArg (coeff (R:=ℝ) n) hD
    simp only [PowerSeries.coeff_derivative,map_zero] at h
    rw [coeff_one,if_neg (by omega)]
    exact (mul_eq_zero.mp h).resolve_right (by positivity)

theorem delta_series (f : ℕ → ℝ) : PowerSeries.mk (delta f) = P * PowerSeries.mk f := by
  ext n
  cases n with
  | zero => simp [P,delta,sub_mul,mul_assoc]
  | succ n => simp only [P,delta,coeff_mk,sub_mul,one_mul,mul_assoc,map_sub,coeff_succ_X_mul,coeff_C_mul];ring

theorem weight_series (f : ℕ → ℝ) : PowerSeries.mk (weight f) = A * PowerSeries.mk (delta f) := by
  ext n
  simp [weight,coeff_mul,A]

theorem convolution (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, weight f p.1 * a p.2 = f n := by
  have h : PowerSeries.mk (weight f) * A = PowerSeries.mk f := by
    rw [weight_series,delta_series]
    calc
      _ = (P*A*A) * PowerSeries.mk f := by ring
      _ = _ := by rw [generating_identity,one_mul]
  simpa only [coeff_mul,A,coeff_mk] using congrArg (coeff (R:=ℝ) n) h

theorem weight_nonneg {f : ℕ → ℝ} (h : ∀ n, 0≤delta f n) (n : ℕ) : 0≤weight f n :=
  Finset.sum_nonneg fun p _ => mul_nonneg (a_pos _).le (h _)

theorem c_nonneg (n : ℕ) : 0 ≤ c n := by
  apply weight_nonneg
  intro j
  cases j with
  | zero => exact (b_pos 0).le
  | succ j => exact sub_nonneg.mpr (b_step_lower j)

theorem d_nonneg (n : ℕ) : 0 ≤ d n := by
  apply weight_nonneg
  intro j
  cases j with
  | zero => simp [delta]
  | succ j =>
    simp only [delta,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left (b_step_lower j) (Nat.cast_nonneg (α:=ℝ) j),b_pos (j+1)]
end

section
open Finset Filter
open scoped Topology

def term (r : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((d p.1:ℂ)+r*(c p.1:ℂ)) * (a p.2:ℂ)/(r+((p.1+p.2:ℕ):ℂ))^2

def major (r : ℂ) (n : ℕ) : ℝ := ((n:ℝ)+‖r‖)*b n/‖r+n‖^2

theorem mass_diagonal (n : ℕ) (v : ℝ) :
    ∑ p ∈ antidiagonal n, (d p.1+v*c p.1)*a p.2 = ((n:ℝ)+v)*b n := by
  simp_rw [add_mul,mul_assoc]
  unfold c d
  rw [sum_add_distrib,← mul_sum,convolution (fun j => (j:ℝ)*b j),convolution b]

theorem mass_diagonal_complex (n : ℕ) (v : ℂ) :
    ∑ p ∈ antidiagonal n, ((d p.1:ℂ)+v*(c p.1:ℂ))*(a p.2:ℂ) = ((n:ℂ)+v)*(b n:ℂ) := by
  have hc := congrArg Complex.ofReal (convolution b n)
  have hd := congrArg Complex.ofReal (convolution (fun j => (j:ℝ)*b j) n)
  push_cast at hc hd
  simp_rw [add_mul,mul_assoc]
  rw [sum_add_distrib,← mul_sum]
  change ∑ p ∈ antidiagonal n, (d p.1:ℂ)*(a p.2:ℂ) = (n:ℂ)*(b n:ℂ) at hd
  change ∑ p ∈ antidiagonal n, (c p.1:ℂ)*(a p.2:ℂ) = (b n:ℂ) at hc
  rw [hc,hd]

theorem norm_diagonal (r : ℂ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, ‖term r p‖) ≤ major r n := by
  calc
    _ ≤ ∑ p ∈ antidiagonal n, (d p.1+‖r‖*c p.1)*a p.2/‖r+n‖^2 := by
      apply sum_le_sum
      intro p hp
      rw [term,mem_antidiagonal.mp hp,norm_div,norm_pow,norm_mul]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (a_pos _)]
      apply mul_le_mul_of_nonneg_right _ (a_pos _).le
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
         abs_of_nonneg (c_nonneg _),abs_of_nonneg (d_nonneg _)]
    _ = _ := by rw [← sum_div,mass_diagonal];rfl

theorem major_summable (r : ℂ) : Summable (major r) := by
  apply Summable.of_norm_bounded_eventually_nat
    (g:=fun n : ℕ => 8*(1/(n:ℝ)^2))
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left _)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*‖r‖+1))] with n hn
  have hn0 : (0:ℝ)<n := by linarith [norm_nonneg r]
  have hr0 : ‖r+(n:ℂ)‖ ≥ (n:ℝ)/2 := by
    have h := norm_sub_le (r+(n:ℂ)) r
    rw [add_sub_cancel_left,Complex.norm_natCast] at h
    linarith
  have hd : 0<‖r+(n:ℂ)‖ := by linarith
  have hu := (le_div_iff₀ (show 0<(n:ℝ)+1 by positivity)).mp (b_upper n)
  have hnum : ((n:ℝ)+‖r‖)*b n ≤ 2 := by
    have hb := b_pos n
    nlinarith [mul_nonneg (show 0≤(n:ℝ)-‖r‖ by linarith) hb.le]
  have h4 := sq_le_sq' (by linarith : -‖r+(n:ℂ)‖ ≤ (n:ℝ)/2) hr0
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ major r n by unfold major;positivity [b_pos n])]
  unfold major
  calc
    _ ≤ 2/‖r+(n:ℂ)‖^2 := by gcongr
    _ ≤ 8*(1/(n:ℝ)^2) := by field_simp;nlinarith only [h4]

theorem summable_terms (r : ℂ) : Summable (term r) := by
  apply Summable.of_norm
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)
  apply e.summable_iff.mp
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have hsum : Summable (fun n : ℕ => ∑ p ∈ antidiagonal n, ‖term r p‖) := by
    apply Summable.of_nonneg_of_le (fun n => sum_nonneg (fun _ _ => norm_nonneg _))
      (norm_diagonal r) (major_summable r)
  convert hsum using 1
  funext n
  change (∑' y : ↥(antidiagonal n), ‖term r y.val‖) = ∑ p ∈ antidiagonal n, ‖term r p‖
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (antidiagonal n) (fun p => ‖term r p‖)
end

section
open Finset Filter

theorem diagonal_sum (r : ℂ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, term r p = (b n:ℂ)/(r+n) := by
  calc
    _ = ∑ p ∈ antidiagonal n, ((d p.1:ℂ)+r*(c p.1:ℂ))*(a p.2:ℂ)/(r+n)^2 := by
      apply sum_congr rfl
      intro p hp
      rw [term,mem_antidiagonal.mp hp]
    _ = _ := by
      rw [← sum_div,mass_diagonal_complex,add_comm (n:ℂ) r]
      by_cases hz : r+n=0
      · simp [hz]
      · field_simp

theorem row_sum (r : ℂ) (i : ℕ) :
    (∑' k : ℕ, term r (i,k)) = ((d i:ℂ)+r*(c i:ℂ))*T (r+i) := by
  unfold T
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp [term,Nat.cast_add,add_assoc,mul_div_assoc]

theorem diagonal_reindex {f : ℕ × ℕ → ℂ} (h : Summable f) :
    HasSum (fun n => ∑ p ∈ antidiagonal n, f p) (∑' p, f p) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)
  have hs := e.summable_iff.mpr h
  have H := hs.sigma' (fun n => (hasSum_fintype _).summable)
  have eq (n : ℕ) : (∑' u : ↥(antidiagonal n), f (e ⟨n,u⟩)) = ∑ p ∈ antidiagonal n, f p := by
    rw [tsum_fintype];exact Finset.sum_coe_sort _ f
  have E := hs.tsum_sigma' (fun n => (hasSum_fintype _).summable)
  change (∑' z, f (e z)) = ∑' n, ∑' u, f (e ⟨n,u⟩) at E
  rw [e.tsum_eq,show (fun n => ∑' u, f (e ⟨n,u⟩))=(fun n => ∑ p ∈ antidiagonal n, f p) from funext eq] at E
  have hj : Summable (fun n => ∑ p ∈ antidiagonal n, f p) := by
    convert H using 1
    exact funext fun n => (eq n).symm
  exact E.symm ▸ hj.hasSum

theorem identity (r : ℂ) :
    HasSum (fun j : ℕ => ((d j:ℂ)+r*(c j:ℂ))*T (r+j)) (S r) := by
  have h := summable_terms r
  have hd := diagonal_reindex h
  simp_rw [diagonal_sum] at hd
  have e : S r = ∑' p, term r p := hd.tsum_eq
  rw [e,h.tsum_prod]
  simp_rw [row_sum]
  have H := h.prod
  simpa only [row_sum] using H.hasSum

theorem original_s_summable (r : ℂ) : Summable (fun n : ℕ => (b n:ℂ)/(r+n)) := by
  simpa only [diagonal_sum] using (diagonal_reindex (summable_terms r)).summable

theorem original_t_summable (r : ℂ) : Summable (fun n : ℕ => (a n:ℂ)/(r+n)^2) := by
  have hg : Summable (fun n : ℕ => (1/4:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hg
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (‖r‖+1))] with n hn
  have ht := norm_sub_le (r+(n:ℂ)) r
  rw [add_sub_cancel_left,Complex.norm_natCast] at ht
  have hd : 1≤‖r+(n:ℂ)‖ := by linarith
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (a_pos n)]
  calc
    _ ≤ a n := div_le_self (a_pos n).le (one_le_pow₀ hd)
    _ ≤ _ := by
      unfold a
      rw [show (1/4:ℝ)=(4:ℝ)/16 by norm_num,div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.centralBinom_le_four_pow n
end

section
open Finset

theorem initial_c : c 0 = 1 := by simp [c,weight,delta,a_zero,b_zero]

theorem initial_d : d 0 = 0 := by simp [d,weight,delta,a_zero]

theorem shifted_half :
    S (1/2) = (1/2:ℂ)*T (1/2) +
      ∑' j : ℕ, ((d (j+1):ℂ)+(1/2:ℂ)*(c (j+1):ℂ))*T ((1/2:ℂ)+(j+1:ℕ)) := by
  have h := identity (1/2)
  rw [← h.tsum_eq]
  rw [h.summable.tsum_eq_zero_add]
  simp only [initial_c,initial_d,Complex.ofReal_zero,Complex.ofReal_one,Nat.cast_zero,mul_one,add_zero,zero_add]

theorem answer :
    (∀ j : ℕ, 0 ≤ c j ∧ 0 ≤ d j) ∧
    (∀ r : ℂ, (∀ n : ℕ, r + n ≠ 0) →
      Summable (fun n : ℕ => (a n:ℂ)/(r+n)^2) ∧
      Summable (fun n : ℕ => (b n:ℂ)/(r+n)) ∧
      HasSum (fun j : ℕ => ((d j:ℂ)+r*(c j:ℂ))*T (r+j)) (S r)) ∧
    S (1/2) = (1/2:ℂ)*T (1/2) +
      ∑' j : ℕ, ((d (j+1):ℂ)+(1/2:ℂ)*(c (j+1):ℂ))*T ((1/2:ℂ)+(j+1:ℕ)) := by
  exact ⟨fun j => ⟨c_nonneg j,d_nonneg j⟩,
    fun r _ => ⟨original_t_summable r, original_s_summable r, identity r⟩, shifted_half⟩
end

end OMA.S_mo_45416

theorem OMA.solution : type_of% @OMA.S_mo_45416.main :=
  OMA.S_mo_45416.answer
