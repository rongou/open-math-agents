import OMAReductions.R_mo_198423_R1
import Mathlib

/-! The finite orthogonal expansion in the balanced case of Kashyap's
binomial matrix inequality (MathOverflow 198423). -/

namespace Kashyap

open Finset

section Expansion
variable {E : Type*} [Fintype E] [DecidableEq E] {X D : E → Type*}
variable [∀ e, Fintype (X e)] [∀ e, Fintype (D e)]

/-- The coefficient of a product of edge polynomials in a joint law. -/
def moment (law : (∀ e, X e) → ℚ) (p : ∀ e, D e → X e → ℚ) (d : ∀ e, D e) : ℚ :=
  ∑ x, law x * ∏ e, p e (d e) (x e)

private theorem expand_product {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (g : ∀ i, κ i → ℚ) : ∏ i, ∑ j, g i j = ∑ x : ∀ i, κ i, ∏ i, g i (x i) := by
  classical
  simpa using prod_univ_sum (fun i => (univ : Finset (κ i))) g

/-- Expand independent kernels on every edge, then interchange the finite sums. -/
theorem expand_kernels (row col : (∀ e, X e) → ℚ) (p : ∀ e, D e → X e → ℚ)
    (c : ∀ e, D e → ℚ) (K : ∀ e, X e → X e → ℚ)
    (expansion : ∀ e x y, K e x y = ∑ l, c e l * (p e l x * p e l y)) :
    (∑ x, ∑ y, row x * col y * ∏ e, K e (x e) (y e)) =
      ∑ d, (∏ e, c e (d e)) * moment row p d * moment col p d := by
  classical
  simp_rw [expansion,expand_product,prod_mul_distrib,mul_sum]
  conv_lhs => arg 2; intro x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  unfold moment
  conv_rhs => rw [mul_assoc,Fintype.sum_mul_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

/-- Reproduction of the diagonal from a finite rational orthogonal basis. -/
theorem diagonal_of_basis {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    (basis : Module.Basis J ℚ (ι → ℚ)) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (norm : J → ℚ) (hn : ∀ j, norm j ≠ 0)
    (orth : ∀ i j, (∑ x, w x * basis i x * basis j x) = if i=j then norm i else 0)
    (x y : ι) :
    (if x=y then (w x)⁻¹ else 0) = ∑ j, (norm j)⁻¹ * (basis j x * basis j y) := by
  classical
  let f (z : ι) : ℚ := if z=x then (w x)⁻¹ else 0
  let a := basis.repr f
  have repr (z : ι) : ∑ j, a j * basis j z = f z := by
    simpa [a] using congrFun (basis.sum_repr f) z
  have coeff (j : J) : a j * norm j = basis j x := by
    calc
      _ = ∑ i, a i * (if i=j then norm i else 0) := by simp
      _ = ∑ i, ∑ z, a i * (w z*basis i z*basis j z) := by simp_rw [←orth,mul_sum]
      _ = ∑ z, w z * (∑ i, a i*basis i z) * basis j z := by
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      _ = ∑ z, w z * f z * basis j z := by simp_rw [repr]
      _ = basis j x := by simp [f,mul_ite,ite_mul,hw]
  calc
    _ = f y := by simp [f,eq_comm]
    _ = ∑ j, a j*basis j y := (repr y).symm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [←coeff j]
      field_simp [hn j]

theorem collision_ge_one [∀ e, DecidableEq (X e)]
    (row col : (∀ e, X e) → ℚ) (h : ∀ e, X e → ℚ) (p : ∀ e, D e → X e → ℚ)
    (c : ∀ e, D e → ℚ) (cpos : ∀ e l, 0 ≤ c e l) (d0 : ∀ e, D e)
    (normRow : ∑ x, row x = 1) (normCol : ∑ x, col x = 1)
    (c0 : ∀ e, c e (d0 e) = 1) (p0 : ∀ e x, p e (d0 e) x = 1)
    (diag : ∀ e x y, (if x=y then (h e x)⁻¹ else 0) = ∑ l, c e l*(p e l x*p e l y))
    (sign : ∀ d, 0 ≤ moment row p d * moment col p d) :
    1 ≤ ∑ x, row x * col x * ∏ e, (h e (x e))⁻¹ := by
  classical
  let K := fun (e:E) (x y:X e) => if x=y then (h e x)⁻¹ else (0:ℚ)
  have kprod (x y : ∀ e, X e) : (∏ e, K e (x e) (y e)) =
      if x=y then ∏ e, (h e (x e))⁻¹ else 0 := by
    split_ifs with eq
    · subst y; simp [K]
    · obtain ⟨e,he⟩ : ∃ e, x e ≠ y e := by simpa [funext_iff] using eq
      exact prod_eq_zero (mem_univ e) (by simp [K,he])
  have combined := expand_kernels row col p c K diag
  simp_rw [kprod,mul_ite,mul_zero] at combined
  simp at combined
  simp only [prod_inv_distrib] at *
  rw [combined]
  have term (d : ∀ e, D e) : 0 ≤ (∏ e, c e (d e))*moment row p d*moment col p d := by
    rw [mul_assoc]
    exact mul_nonneg (prod_nonneg fun _ _ => cpos ..) (sign d)
  have lower := single_le_sum (f:=fun d => (∏ e, c e (d e))*moment row p d*moment col p d)
    (fun d _ => term d) (mem_univ d0)
  simpa [moment,c0,p0,normRow,normCol] using lower

end Expansion
end Kashyap

/-! Exact generating functions for the local sampling recurrence in Kashyap's
balanced-margin inequality. Binomial counts are encoded as coefficients,
so taking a fixed-size sample is a coefficient extraction. -/

namespace Kashyap.Sampling
open Finset Polynomial

/-- Count assignments of b binary slots, weighting those with x ones by f(x). -/
noncomputable def W (b : ℕ) (f : ℕ → ℚ) : ℚ[X] :=
  ∑ x ∈ range (b+1), monomial x ((b.choose x:ℚ)*f x)

@[simp] theorem coeff_W (b : ℕ) (f : ℕ → ℚ) (x : ℕ) :
    (W b f).coeff x = (b.choose x:ℚ)*f x := by
  classical
  rw [W,finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases h : x ≤ b
  · simp [show x < b+1 by omega]
  · simp [Nat.choose_eq_zero_of_lt (show b < x by omega),show ¬x < b+1 by omega]

theorem W_sub (b : ℕ) (f g : ℕ → ℚ) :
    W b (fun x => f x - g x) = W b f - W b g := by
  ext x
  simp [mul_sub]

theorem W_succ (b : ℕ) (f : ℕ → ℚ) :
    W (b+1) f = W b f + X * W b (fun x => f (x+1)) := by
  ext x
  cases x with
  | zero => simp
  | succ x => simp [Nat.choose_succ_succ,add_mul,add_comm]

theorem W_derivative (b : ℕ) (f : ℕ → ℚ) :
    (W (b+1) f).derivative = C ((b:ℚ)+1)*W b (fun x => f (x+1)) := by
  ext x
  simp only [coeff_derivative,coeff_W,coeff_C_mul]
  have h : ((b:ℚ)+1)*(b.choose x:ℚ) = ((b+1).choose (x+1):ℚ)*((x:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq b x
  nlinarith only [congrArg (fun y : ℚ => y*f (x+1)) h]

/-- The operator induced by removing one marked slot from an exterior block. -/
theorem exterior_difference (b : ℕ) (f : ℕ → ℚ) :
    C ((b:ℚ)+1)*W (b+1) f - (1+X)*(W (b+1) f).derivative =
      -C ((b:ℚ)+1)*W b (fun x => f (x+1)-f x) := by
  rw [W_derivative,W_succ,W_sub]
  ring

private theorem coeff_euler (U : ℚ[X]) (x : ℕ) : (X*U.derivative).coeff x = x*U.coeff x := by
  cases x <;> simp [coeff_derivative,mul_comm]

/-- The polynomial adjoint of the forward difference on a balanced slice. -/
def raise (m a : ℕ) (f : ℕ → ℚ) (x : ℕ) : ℚ :=
  x*((m:ℚ)-a+x)*f (x-1) - ((a:ℚ)-x)*((m:ℚ)-x)*f x

private theorem choose_gap (b x : ℕ) :
    ((b+1).choose x:ℚ)*((b:ℚ)+1-x) = ((b:ℚ)+1)*(b.choose x:ℚ) := by
  by_cases hx : x ≤ b+1
  · have h := Nat.choose_mul_succ_eq b x
    have h' : (b.choose x:ℚ)*((b+1:ℕ):ℚ) = ((b+1).choose x:ℚ)*((b+1-x:ℕ):ℚ) := by exact_mod_cast h
    rw [Nat.cast_sub hx,Nat.cast_add_one] at h'
    linarith only [h']
  · rw [Nat.choose_eq_zero_of_lt (show b+1<x by omega),Nat.choose_eq_zero_of_lt (show b<x by omega)]
    simp

theorem W_raise (m a : ℕ) (f : ℕ → ℚ) :
    W (a+1) (raise m (a+1) f) = C ((a:ℚ)+1)*
      ((C ((m:ℚ)-a)*X - C (m:ℚ))*W a f + (1+X)*(X*(W a f).derivative)) := by
  let U := W a f
  have eq : (C ((m:ℚ)-a)*X-C (m:ℚ))*U + (1+X)*(X*U.derivative) =
      C ((m:ℚ)-a)*(X*U)-C (m:ℚ)*U + (X*U.derivative + X*(X*U.derivative)) := by ring
  change _ = C ((a:ℚ)+1)*((C ((m:ℚ)-a)*X-C (m:ℚ))*U+(1+X)*(X*U.derivative))
  rw [eq]
  ext x
  simp only [coeff_W,coeff_C_mul,coeff_add,coeff_sub,coeff_euler]
  cases x with
  | zero => simp [U,raise]; ring
  | succ x =>
    have h : ((a:ℚ)+1)*(a.choose x:ℚ) = ((a+1).choose (x+1):ℚ)*((x:ℚ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq a x
    have g := choose_gap a (x+1)
    simp only [U,coeff_X_mul,coeff_euler,coeff_W,raise,Nat.add_sub_cancel,Nat.cast_succ] at *
    linear_combination (norm := ring_nf) (-(m:ℚ)+a-x)*f x*h + (-(m:ℚ)+x+1)*f (x+1)*g

/-- Integration by parts on a fixed coefficient of a product. -/
theorem coefficient_transfer (m a : ℕ) (U V : ℚ[X]) :
    (((C ((m:ℚ)+1-a)*X - C ((m:ℚ)+1))*U + (1+X)*(X*U.derivative))*V).coeff (m+1) =
    (U*(C (2*((m:ℚ)+1)-((a:ℚ)+1))*V - (1+X)*V.derivative)).coeff m := by
  have identity : ((C ((m:ℚ)+1-a)*X-C ((m:ℚ)+1))*U+(1+X)*(X*U.derivative))*V =
      C ((m:ℚ)+1-a)*(X*(U*V)) - C ((m:ℚ)+1)*(U*V) +
      (X*(U*V).derivative + X*(X*(U*V).derivative)) - X*(U*((1+X)*V.derivative)) := by
    rw [derivative_mul]; ring
  rw [identity,show U*(C (2*((m:ℚ)+1)-((a:ℚ)+1))*V-(1+X)*V.derivative)=
      C (2*((m:ℚ)+1)-((a:ℚ)+1))*(U*V)-U*((1+X)*V.derivative) by ring]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_euler,coeff_derivative]
  ring

private theorem exterior_all (b : ℕ) (f : ℕ → ℚ) :
    C (b:ℚ)*W b f - (1+X)*(W b f).derivative = -C (b:ℚ)*W (b-1) (fun x => f (x+1)-f x) := by
  cases b with
  | zero => simp [W]
  | succ b => simpa using exterior_difference b f

/-- Select the block in which the partner of a removed slot lies. -/
theorem exterior_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (f : ι → ℕ → ℚ) :
    C (∑ i, (b i:ℚ))*(∏ i, W (b i) (f i)) - (1+X)*(∏ i, W (b i) (f i)).derivative =
      ∑ i, -C (b i:ℚ)*W (b i-1) (fun x => f i (x+1)-f i x)*∏ j ∈ univ.erase i, W (b j) (f j) := by
  classical
  rw [map_sum,sum_mul,derivative_prod_finset,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  let T := ∏ j ∈ univ.erase i, W (b j) (f j)
  have fac : (∏ j, W (b j) (f j)) = W (b i) (f i)*T := (mul_prod_erase _ _ (mem_univ i)).symm
  rw [fac,←exterior_all]
  dsimp only [T]
  ring

/-- Mixed-moment recursion for the unnormalized balanced hypergeometric law.
Each summand removes one slot from the distinguished block and its chosen
partner block, and transfers a forward difference to the partner's value. -/
theorem balanced_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m a : ℕ) (b : ι → ℕ) (Q : ℕ → ℚ) (f : ι → ℕ → ℚ)
    (capacity : a+1+∑ i, b i=2*(m+1)) :
    (W (a+1) (raise (m+1) (a+1) Q) * ∏ i, W (b i) (f i)).coeff (m+1) =
      -((a:ℚ)+1)*∑ i, (b i:ℚ)*(W a Q * W (b i-1) (fun x => f i (x+1)-f i x)*
        ∏ j ∈ univ.erase i, W (b j) (f j)).coeff m := by
  have cap : ((a:ℚ)+1)+∑ i, (b i:ℚ) = 2*((m:ℚ)+1) := by exact_mod_cast capacity
  rw [W_raise,mul_assoc,coeff_C_mul,Nat.cast_add_one,coefficient_transfer,
    show 2*((m:ℚ)+1)-((a:ℚ)+1)=∑ i, (b i:ℚ) by linarith only [cap],exterior_product,mul_sum,finsetSum_coeff]
  rw [neg_mul,←mul_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show W a Q * (-C (b i:ℚ)*W (b i-1) (fun x => f i (x+1)-f i x)*
      ∏ j ∈ univ.erase i, W (b j) (f j)) = - (C (b i:ℚ)*(W a Q*W (b i-1) (fun x => f i (x+1)-f i x)*
      ∏ j ∈ univ.erase i, W (b j) (f j))) by ring]
  simp

end Kashyap.Sampling

/-! Unnormalized symmetric Hahn polynomials for the hypergeometric law on a
balanced sample of m of 2m slots. Parameters are rational so the polynomial
identities also hold at the ends of the discrete supports. -/
namespace Kashyap.Hahn

def raise (m b : ℚ) (f : ℚ → ℚ) (x : ℚ) : ℚ :=
  x*(m-b+x)*f (x-1) - (b-x)*(m-x)*f x

def H : ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, _ => 1
  | l+1, m, b, x => raise m b (H l (m-1) (b-1)) x

private theorem commutator (m b : ℚ) (f : ℚ → ℚ) (x : ℚ) :
    raise m b f (x+1) - raise m b f x =
    raise (m-1) (b-1) (fun y => f (y+1)-f y) x + 2*m*f x := by
  simp only [raise,add_sub_cancel_right,sub_add_cancel]
  ring

/-- Taking a forward difference lowers degree and removes one slot from
both the block and its complement. -/
theorem difference (l : ℕ) (m b x : ℚ) :
    H (l+1) m b (x+1)-H (l+1) m b x = ((l:ℚ)+1)*(2*m-l)*H l (m-1) (b-1) x := by
  induction l generalizing m b x with
  | zero => simp [H,raise]; ring
  | succ l ih =>
    change raise m b (H (l+1) (m-1) (b-1)) (x+1)-raise m b _ x = _
    rw [commutator]
    simp_rw [ih]
    simp only [H,raise,Nat.cast_succ]
    ring

/-- Looking at the complementary block multiplies degree l by (-1)^l. -/
theorem complement (l : ℕ) (m b x : ℚ) :
    H l m (2*m-b) (m-x) = (-1:ℚ)^l * H l m b x := by
  induction l generalizing m b x with
  | zero => simp [H]
  | succ l ih =>
    simp only [H,raise]
    rw [show 2*m-b-1=2*(m-1)-(b-1) by ring,show m-x-1=(m-1)-x by ring,
      ih (m-1) (b-1) x,show m-x=(m-1)-(x-1) by ring,ih (m-1) (b-1) (x-1),pow_succ]
    ring

/-- Falling factorial in a rational parameter, for the endpoint value. -/
def fall : ℕ → ℚ → ℚ
  | 0, _ => 1
  | l+1, x => x*fall l (x-1)

theorem at_zero (l : ℕ) (m b : ℚ) : H l m b 0 = (-1:ℚ)^l*fall l b*fall l m := by
  induction l generalizing m b with
  | zero => simp [H,fall]
  | succ l ih => simp [H,raise,fall,ih,pow_succ]; ring

private theorem fall_last (l : ℕ) (x : ℚ) : fall (l+1) x = fall l x*(x-l) := by
  induction l generalizing x with
  | zero => simp [fall]
  | succ l ih =>
    change x*fall (l+1) (x-1) = (x*fall l (x-1))*(x-(l+1:ℕ))
    rw [ih]; push_cast; ring

/-- The coefficient of degree l when two slots are removed outside the block. -/
def top (l m : ℚ) := (2*m-l+1)*(2*m-l) / ((2*m-2*l+1)*(2*m-2*l))

/-- The magnitude of the coefficient of degree l-2 in the same change. -/
def lower (l m b : ℚ) := (b-l+2)*(b-l+1)*(m-l+1)*l*(l-1)/(2*(2*m-2*l+1))

private theorem zero_connection (r : ℕ) (m b : ℚ) (hm : (r:ℚ)+2 < m) :
    H (r+2) m b 0 = top (r+2) m*H (r+2) (m-1) b 0-
      lower (r+2) m b*H r (m-1) b 0 := by
  simp only [at_zero]
  have fb := fall_last (r+1) b
  have fm := fall_last (r+1) (m-1)
  have fm' : fall (r+2) m = m*fall (r+1) (m-1) := rfl
  rw [fb,fm',fm,fall_last r b,fall_last r (m-1)]
  simp only [top,lower,Nat.cast_succ,pow_add,pow_two,neg_one_mul]
  field_simp (disch := first | positivity | linarith only [hm])
  ring

def rate (l m : ℚ) := l*(2*m-l+1)

theorem difference_all (l : ℕ) (m b x : ℚ) :
    H l m b (x+1)-H l m b x = rate l m*H (l-1) (m-1) (b-1) x := by
  cases l with
  | zero => simp [H,rate]
  | succ l =>
    rw [difference]
    simp only [Nat.add_sub_cancel,rate,Nat.cast_succ]
    ring

private theorem top_rate (l m : ℚ) (_hm : l < m) :
    top l m*rate l (m-1) = rate l m * top (l-1) (m-1) := by
  unfold top rate
  rw [show 2*(m-1)-2*(l-1) = 2*m-2*l by ring]
  field_simp [show 2*m-2*l+1 ≠ 0 by linarith only [_hm],show 2*m-2*l ≠ 0 by linarith only [_hm]]
  ring

private theorem lower_rate (l m b : ℚ) (_hm : l < m) :
    lower l m b*rate (l-2) (m-1) = rate l m*lower (l-1) (m-1) (b-1) := by
  unfold lower rate
  rw [show 2*(m-1)-2*(l-1) = 2*m-2*l by ring]
  field_simp [show 2*m-2*l+1 ≠ 0 by linarith only [_hm]]
  ring

/-- On an exterior deletion the two degrees have opposite coefficients. -/
theorem connection (l : ℕ) (m b : ℚ) (hm : (l:ℚ) < m) (x : ℕ) :
    H l m b x = top l m*H l (m-1) b x - lower l m b*H (l-2) (m-1) b x := by
  induction l using Nat.strong_induction_on generalizing m b x with
  | h l ih =>
    rcases l with _|l
    · simp [H,top,lower,show 2*m+1 ≠ 0 by linarith,show m ≠ 0 by exact ne_of_gt hm]
    rcases l with _|r
    · norm_num at hm
      change H 1 m b x = top 1 m*H 1 (m-1) b x-lower 1 m b*H 0 (m-1) b x
      norm_num [H,raise,top,lower]
      field_simp (disch := first | positivity | linarith only [hm]); ring
    · change H (r+2) m b x = top ((r+2:ℕ):ℚ) m * H (r+2) (m-1) b x - lower ((r+2:ℕ):ℚ) m b * H (r+2-2) (m-1) b x
      rw [Nat.add_sub_cancel]
      push_cast
      have hr : (r:ℚ)+2 < m := by push_cast at hm; linarith only [hm]
      induction x with
      | zero => simpa using zero_connection r m b hr
      | succ x prev =>
        let L : ℚ := (r:ℚ)+2
        have back := ih (r+1) (by omega) (m-1) (b-1) (by push_cast; linarith only [hr]) x
        have d0 := difference_all (r+2) m b x
        have d1 := difference_all (r+2) (m-1) b x
        have d2 := difference_all r (m-1) b x
        have ir : r+1-2=r-1 := by omega
        simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show r+2-1=r+1 by omega,ir] at d0 d1 back
        rw [Nat.cast_succ]
        change H (r+2) m b ((x:ℚ)+1) = top L m*H (r+2) (m-1) b ((x:ℚ)+1)-lower L m b*H r (m-1) b ((x:ℚ)+1)
        have htop := top_rate L m hr
        have hlower := lower_rate L m b hr
        rw [show L-1=(r:ℚ)+1 by dsimp [L]; ring] at htop hlower
        rw [show L-2=(r:ℚ) by dsimp [L]; ring] at hlower
        have rr : rate L m * H (r+1) (m-1) (b-1) x =
            (top L m*rate L (m-1))*H (r+1) (m-1-1) (b-1) x -
            (lower L m b*rate r (m-1))*H (r-1) (m-1-1) (b-1) x := by
          rw [back,htop,hlower]
          ring
        dsimp only [L] at rr ⊢
        linear_combination (norm := ring_nf) prev + d0 - (top ((r:ℚ)+2) m)*d1 + (lower ((r:ℚ)+2) m b)*d2 + rr

theorem top_pos {l m : ℚ} (hl : 0 ≤ l) (hm : l < m) : 0 < top l m := by
  unfold top
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem lower_nonneg {l : ℕ} {m b : ℚ} (hl : (l:ℚ) ≤ b) (hm : (l:ℚ) < m) :
    0 ≤ lower l m b := by
  cases l with
  | zero => simp [lower]
  | succ l =>
    unfold lower
    push_cast at *
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by positivity)) (by linarith [Nat.cast_nonneg (α:=ℚ) l])) (by linarith)

end Kashyap.Hahn

/-! Fixed-size sampling as a sum over the possible block counts. -/

namespace Kashyap.Counts

open Finset Polynomial Sampling

/-- Positions in the support of the count in a block of size `b`. -/
abbrev Index (m b : ℕ) := Fin (min b (2*m-b)+1)

/-- Number of selected slots represented by a support position. -/
def count (m b : ℕ) (x : Index m b) : ℕ := b-m+x.val

private theorem coeff_prod_W_fin {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ) :
    (∏ i, W (b i) (f i)).coeff m =
      ∑ x : ∀ i, Fin (b i+1), if (∑ i, (x i).val) = m then
        ∏ i, (((b i).choose (x i).val : ℚ) * f i (x i).val) else 0 := by
  have single (i : V) : W (b i) (f i) =
      ∑ x : Fin (b i+1), monomial x.val (((b i).choose x.val : ℚ) * f i x.val) := by
    rw [W]
    exact (Fin.sum_univ_eq_sum_range
      (fun x => monomial x (((b i).choose x : ℚ) * f i x)) (b i+1)).symm
  simp_rw [single, Fintype.prod_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro x _
  simp_rw [← C_mul_X_pow_eq_monomial]
  rw [prod_mul_distrib, ← map_prod C, prod_pow_eq_pow_sum,
    C_mul_X_pow_eq_monomial, coeff_monomial]

/-- The coefficient of the product counts exactly those block allocations with total `m`. -/
theorem coeff_prod_W {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ) (cap : ∑ i, b i = 2*m) :
    (∏ i, W (b i) (f i)).coeff m =
      ∑ x : ∀ i, Index m (b i), if (∑ i, count m (b i) (x i)) = m then
        ∏ i, (((b i).choose (count m (b i) (x i)) : ℚ) * f i (count m (b i) (x i)))
      else 0 := by
  rw [coeff_prod_W_fin, ← sum_filter, ← sum_filter]
  have cap_le (i : V) : b i ≤ 2*m := by
    rw [← cap]
    exact single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i)
  have support (x : ∀ i, Fin (b i+1)) (hx : (∑ i, (x i).val) = m) (i : V) :
      b i-m ≤ (x i).val ∧ (x i).val ≤ m := by
    have hb := sum_erase_add univ b (mem_univ i)
    have hx' := sum_erase_add univ (fun j => (x j).val) (mem_univ i)
    have le : (∑ j ∈ univ.erase i, (x j).val) ≤ ∑ j ∈ univ.erase i, b j :=
      sum_le_sum (fun j _ => Nat.le_of_lt_succ (x j).isLt)
    omega
  have emb (x : ∀ i, Index m (b i)) (i : V) : count m (b i) (x i) < b i+1 := by
    have h := (x i).isLt
    have hb := cap_le i
    unfold count
    omega
  have inv (x : ∀ i, Fin (b i+1)) (hx : (∑ i, (x i).val) = m) (i : V) :
      (x i).val - (b i-m) < min (b i) (2*m-b i)+1 := by
    have h := (x i).isLt
    have hb := cap_le i
    have hs := support x hx i
    omega
  symm
  refine sum_bij' (fun x _ i => ⟨count m (b i) (x i), emb x i⟩)
    (fun x hx i => ⟨(x i).val - (b i-m), inv x (mem_filter.mp hx).2 i⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and] using hx
  · intro x hx
    simp only [mem_filter, mem_univ, true_and]
    convert (mem_filter.mp hx).2 using 2 with i
    have h := (support x (mem_filter.mp hx).2 i).1
    exact Nat.add_sub_of_le h
  · intro x hx
    funext i
    apply Fin.ext
    simp [count]
  · intro x hx
    funext i
    apply Fin.ext
    have h := (support x (mem_filter.mp hx).2 i).1
    unfold count
    simp only
    omega
  · intro x hx
    rfl

theorem W_one (b : ℕ) : W b (fun _ => 1) = (1 + X)^b := by
  ext x
  simp [coeff_one_add_X_pow]

/-- The total number of size-`m` samples is the central binomial coefficient. -/
theorem coeff_prod_W_one {V : Type*} [Fintype V] (m : ℕ) (b : V → ℕ)
    (cap : ∑ i, b i = 2*m) :
    (∏ i, W (b i) (fun _ => 1)).coeff m = ((2*m).choose m : ℚ) := by
  simp_rw [W_one, prod_pow_eq_pow_sum, cap, coeff_one_add_X_pow]

end Kashyap.Counts

/-! Orthogonality and diagonal reproduction for the symmetric Hahn polynomials. -/
namespace Kashyap.Orthogonal

open Polynomial Finset Hahn Sampling

private noncomputable def pair (m b c i j : ℕ) : ℚ :=
  (W b (fun x => H i m b x) * W c (fun x => H j m c x)).coeff m

private theorem W_scale (b : ℕ) (s : ℚ) (f : ℕ → ℚ) :
    W b (fun x => s * f x) = C s * W b f := by
  ext x
  simp [coeff_W]
  ring

private theorem raise_nat (m b i x : ℕ) :
    H (i+1) (m+1:ℕ) (b+1:ℕ) x =
      Sampling.raise (m+1) (b+1) (fun y => H i m b y) x := by
  cases x <;> simp [H,Hahn.raise,Sampling.raise]

private theorem pair_step (m b c i j : ℕ) (cap : b+1+(c+1)=2*(m+1)) :
    pair (m+1) (b+1) (c+1) (i+1) j =
      -((b:ℚ)+1)*((c:ℚ)+1)*rate j ((m:ℚ)+1)*pair m b c i (j-1) := by
  have h := balanced_recurrence (ι:=Unit) m b (fun _ => c+1) (fun x => H i m b x)
    (fun _ x => H j (m+1:ℕ) (c+1:ℕ) x) (by simpa using cap)
  have d (x : ℕ) : H j (m+1:ℕ) (c+1:ℕ) (x+1:ℕ) - H j (m+1:ℕ) (c+1:ℕ) x =
      rate j ((m:ℚ)+1)*H (j-1) m c x := by simpa using difference_all j (m+1:ℕ) (c+1:ℕ) x
  simp only [Finset.univ_unique,Finset.prod_singleton,Finset.sum_singleton,
    Finset.erase_singleton,Finset.prod_empty,mul_one,Nat.add_sub_cancel] at h
  simp_rw [d] at h
  rw [W_scale,show W b (fun x => H i m b x)*(C (rate j ((m:ℚ)+1))*W c (fun x => H (j-1) m c x)) =
      C (rate j ((m:ℚ)+1))*(W b (fun x => H i m b x)*W c (fun x => H (j-1) m c x)) by ring,
    coeff_C_mul] at h
  simp only [pair,raise_nat]
  simp only [Nat.cast_add_one] at h ⊢
  linear_combination h

private theorem pair_lt (m b c i j : ℕ) (cap : b+c=2*m) (hi : i ≤ min b c) (hlt : j < i) :
    pair m b c i j = 0 := by
  induction i generalizing m b c j with
  | zero => omega
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c≠0 by omega)
    rw [pair_step m b c i j cap]
    cases j with
    | zero => simp [rate]
    | succ j => simp [ih m b c j (by omega) (by omega) (by omega)]

private theorem pair_zero_zero (m b c : ℕ) (cap : b+c=2*m) :
    pair m b c 0 0 = ((2*m).choose m : ℚ) := by
  rw [pair,coeff_mul,←cap,Nat.add_choose_eq]
  push_cast
  simp [H]

private theorem pair_sign (m b c i : ℕ) (cap : b+c=2*m) (hi : i ≤ min b c) :
    0 < (-1:ℚ)^i * pair m b c i i := by
  induction i generalizing m b c with
  | zero => simp [pair_zero_zero m b c cap, Nat.choose_pos (show m ≤ 2*m by omega)]
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c≠0 by omega)
    rw [pair_step m b c i (i+1) cap,pow_succ,Nat.add_sub_cancel]
    have pos := ih m b c (by omega) (by omega)
    have im : (i:ℚ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
    have pos' : 0 < rate (i+1:ℕ) ((m:ℚ)+1) := by
      unfold rate
      push_cast
      exact mul_pos (by positivity) (by linarith)
    calc
      0 < (((b:ℚ)+1)*((c:ℚ)+1)*rate (i+1:ℕ) ((m:ℚ)+1))*((-1)^i*pair m b c i i) := by positivity
      _ = _ := by ring

/-- Degree labels and support positions have the same finite cardinality. -/
abbrev Index (m b : ℕ) := Fin (min b (2*m-b)+1)

/-- Number of selected slots represented by a support index. -/
def count (m b : ℕ) (x : Index m b) : ℕ := b-m+x.val

theorem count_bounds (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) :
    count m b x ≤ b ∧ count m b x ≤ m ∧ m-count m b x ≤ 2*m-b := by
  have := x.isLt
  unfold count
  omega

/-- Hypergeometric probability of a count. -/
def weight (m b : ℕ) (x : Index m b) : ℚ :=
  (b.choose (count m b x):ℚ)*((2*m-b).choose (m-count m b x):ℚ)/((2*m).choose m:ℚ)

def poly (m b : ℕ) (i x : Index m b) : ℚ := H i.val m b (count m b x)

def norm (m b : ℕ) (i : Index m b) : ℚ := ∑ x, weight m b x * poly m b i x * poly m b i x

theorem weight_pos (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) : 0 < weight m b x := by
  obtain ⟨h₁,_,h₂⟩ := count_bounds m b hb x
  unfold weight
  exact div_pos (mul_pos (by exact_mod_cast Nat.choose_pos h₁) (by exact_mod_cast Nat.choose_pos h₂))
    (by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega))

/-- Every feasible count occurs at exactly one support position. -/
theorem exists_count (m b z : ℕ) (hb : b ≤ 2*m) (h₁ : z ≤ b) (h₂ : z ≤ m)
    (h₃ : m-z ≤ 2*m-b) : ∃ x : Index m b, count m b x = z :=
  ⟨⟨z-(b-m),by omega⟩,by change b-m+(z-(b-m)) = z; omega⟩

theorem count_injective (m b : ℕ) : Function.Injective (count m b) := by
  intro x y eq
  exact Fin.ext (Nat.add_left_cancel eq)

theorem coefficient_on_support (m b : ℕ) (hb : b ≤ 2*m) (f g : ℕ → ℚ) :
    (W b f * W (2*m-b) g).coeff m =
    ∑ x : Index m b, (b.choose (count m b x):ℚ)*f (count m b x)*
      (((2*m-b).choose (m-count m b x):ℚ)*g (m-count m b x)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_W]
  symm
  apply sum_of_injOn (count m b) (count_injective m b).injOn
  · intro x _
    exact mem_range.mpr (by have := (count_bounds m b hb x).2.1; omega)
  · intro z hz missing
    rw [mem_range] at hz
    by_cases h₁ : z ≤ b
    · by_cases h₃ : m-z ≤ 2*m-b
      · obtain ⟨x,hx⟩ := exists_count m b z hb h₁ (by omega) h₃
        exact (missing ⟨x,mem_univ _,hx⟩).elim
      · simp [Nat.choose_eq_zero_of_lt (show 2*m-b < m-z by omega)]
    · simp [Nat.choose_eq_zero_of_lt (show b < z by omega)]
  · intros; rfl

private theorem mass_pos (m : ℕ) : (0:ℚ) < (2*m).choose m := by
  exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)

private theorem pair_reflect (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) :
    pair m b (2*m-b) i j = (-1:ℚ)^j.val*((2*m).choose m:ℚ)*
      ∑ x, weight m b x*poly m b i x*poly m b j x := by
  rw [pair,coefficient_on_support m b hb,mul_sum]
  apply sum_congr rfl
  intro x _
  have hx := (count_bounds m b hb x).2.1
  simp only [poly,weight,Nat.cast_sub hb,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hx,Hahn.complement]
  field_simp [(mass_pos m).ne']

theorem norm_pos (m b : ℕ) (hb : b ≤ 2*m) (i : Index m b) : 0 < norm m b i := by
  have pos := pair_sign m b (2*m-b) i.val (by omega) (by have := i.isLt; omega)
  rw [pair_reflect m b hb i i,← mul_assoc,← mul_assoc,← mul_pow] at pos
  simp only [neg_mul_neg,one_mul,one_pow] at pos
  exact pos_of_mul_pos_right pos (mass_pos m).le

@[simp] theorem poly_zero (m b : ℕ) (x : Index m b) : poly m b 0 x = 1 := rfl

@[simp] theorem norm_zero (m b : ℕ) (hb : b ≤ 2*m) : norm m b 0 = 1 := by
  have eq := pair_reflect m b hb 0 0
  rw [show (0 : Index m b).val = 0 by rfl,pair_zero_zero m b _ (by omega)] at eq
  change _ = (-1:ℚ)^0*_ * norm m b 0 at eq
  simp only [pow_zero,one_mul] at eq
  exact (mul_left_cancel₀ (mass_pos m).ne' ((mul_one _).trans eq)).symm

private theorem orth_lt (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) (hlt : j < i) :
    ∑ x, weight m b x*poly m b i x*poly m b j x = 0 := by
  have hi := i.isLt
  have z := pair_lt m b (2*m-b) i j (by omega) (by omega) hlt
  rw [pair_reflect m b hb i j] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mass_pos m).ne')

theorem orthogonal (m b : ℕ) (hb : b ≤ 2*m) (i j : Index m b) :
    (∑ x, weight m b x*poly m b i x*poly m b j x) = if i=j then norm m b i else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne,← orth_lt m b hb j i h]
    apply sum_congr rfl
    intros; ring
  · simp [norm]
  · rw [if_neg h.ne',orth_lt m b hb i j h]

theorem independent (m b : ℕ) (hb : b ≤ 2*m) : LinearIndependent ℚ (poly m b) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have eq (x : Index m b) : ∑ i, a i * poly m b i x = 0 := by
    simpa [Finset.sum_apply] using congrFun ha x
  have coeff : a j*norm m b j = 0 := by
    calc
      _ = ∑ i, a i*(if i=j then norm m b i else 0) := by simp
      _ = ∑ i, ∑ x, a i*(weight m b x*poly m b i x*poly m b j x) := by
        simp_rw [←orthogonal m b hb,mul_sum]
      _ = ∑ x, weight m b x*(∑ i, a i*poly m b i x)*poly m b j x := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intros; ring
      _ = 0 := by simp [eq]
  exact (mul_eq_zero.mp coeff).resolve_right (norm_pos m b hb j).ne'

/-- The normalized equality kernel for a single cell. -/
theorem diagonal (m b : ℕ) (hb : b ≤ 2*m) (x y : Index m b) :
    (if x=y then (weight m b x)⁻¹ else 0) =
      ∑ i, (norm m b i)⁻¹ * (poly m b i x * poly m b i y) := by
  classical
  let basis := basisOfPiSpaceOfLinearIndependent (independent m b hb)
  have h : ⇑basis = poly m b := coe_basisOfPiSpaceOfLinearIndependent _
  simpa only [h] using diagonal_of_basis basis (weight m b) (fun z => (weight_pos m b hb z).ne')
    (norm m b) (fun i => (norm_pos m b hb i).ne') (by simpa only [h] using orthogonal m b hb) x y

end Kashyap.Orthogonal

/-! The sign of a product of three Hahn polynomials on the balanced slice. -/
namespace Kashyap.Sign
open Polynomial Finset Sampling Hahn

/-- The sign prescribed by a total degree. -/
def Signed (n : ℕ) (x : ℚ) : Prop :=
  (n % 4 = 0 → 0 ≤ x) ∧ (n % 4 = 2 → x ≤ 0) ∧ (n % 2 = 1 → x = 0)

private theorem signed_zero (n : ℕ) : Signed n 0 := by simp [Signed]
private theorem signed_add {n x y} (hx : Signed n x) (hy : Signed n y) : Signed n (x+y) := by
  exact ⟨fun h => add_nonneg (hx.1 h) (hy.1 h),fun h => add_nonpos (hx.2.1 h) (hy.2.1 h),
    fun h => by rw [hx.2.2 h,hy.2.2 h,add_zero]⟩
private theorem signed_scale {n t x} (ht : 0 ≤ t) (hx : Signed n x) : Signed n (t*x) := by
  exact ⟨fun h => mul_nonneg ht (hx.1 h),fun h => mul_nonpos_of_nonneg_of_nonpos ht (hx.2.1 h),
    fun h => by rw [hx.2.2 h,mul_zero]⟩
private theorem signed_flip {n d x} (hd : d = n+2) (hx : Signed n x) : Signed d (-x) := by
  exact ⟨fun h => neg_nonneg.mpr (hx.2.1 (by omega)),fun h => neg_nonpos.mpr (hx.1 (by omega)),
    fun h => by rw [hx.2.2 (by omega),neg_zero]⟩
private theorem signed_period {n d x} (hd : d = n+4) (hx : Signed n x) : Signed d x := by
  exact ⟨fun h => hx.1 (by omega),fun h => hx.2.1 (by omega),fun h => hx.2.2 (by omega)⟩

noncomputable def block (m a i : ℕ) : ℚ[X] := W a (fun x => H i m a x)
noncomputable def V (m a b c i j k : ℕ) : ℚ :=
  (block m a i * block m b j * block m c k).coeff m

private theorem W_scale (a : ℕ) (t : ℚ) (f : ℕ → ℚ) :
    W a (fun x => t*f x) = C t * W a f := by
  ext x
  simp [mul_left_comm]

private noncomputable def partner (m a b c i j k : ℕ) : ℚ :=
  (b:ℚ)*(block m a i * W (b-1) (fun x => H j (m+1:ℕ) b (x+1:ℕ) - H j (m+1:ℕ) b x) *
    block (m+1) c k).coeff m

private theorem recurrence (m a b c i j k : ℕ) (hc : a+1+b+c=2*(m+1)) :
    V (m+1) (a+1) b c (i+1) j k =
      -((a:ℚ)+1)*(partner m a b c i j k + partner m a c b i k j) := by
  let sizes : Bool → ℕ := fun s => if s then c else b
  let f : Bool → ℕ → ℚ := fun s x => if s then H k (m+1:ℕ) c x else H j (m+1:ℕ) b x
  let q : ℕ → ℚ := fun x => H i m a x
  have eq : (fun x : ℕ => H (i+1) (m+1:ℕ) (a+1:ℕ) x) = Sampling.raise (m+1) (a+1) q := by
    funext x
    cases x <;> simp [Sampling.raise,H,Hahn.raise,q]
  have r := balanced_recurrence m a sizes q f (by simpa [sizes,add_assoc,add_left_comm,add_comm] using hc)
  have er : ({true,false} : Finset Bool).erase false = {true} := by decide
  simp [sizes,f,Fintype.univ_bool,er] at r
  unfold V block
  rw [eq]
  unfold partner block
  dsimp only [q] at *
  simp only [Nat.cast_add_one,neg_add_rev] 
  convert r using 1 <;> ac_rfl

private theorem block_connection (m c k : ℕ) (hk : k ≤ m) :
    block (m+1) c k = C (top k (m+1:ℕ))*block m c k - C (lower k (m+1:ℕ) c)*block m c (k-2) := by
  ext x
  have e := connection k (m+1:ℕ) c (by exact_mod_cast (show k < m+1 by omega)) x
  simp only [Nat.cast_add_one,add_sub_cancel_right] at e
  simp only [block,coeff_W,coeff_sub,coeff_C_mul,Nat.cast_add_one]
  rw [e]
  ring

private theorem partner_succ (m a b c i j k : ℕ) (hk : k ≤ m) :
    partner m a (b+1) c i (j+1) k =
      ((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j) *
        (top k (m+1:ℕ)*V m a b c i j k - lower k (m+1:ℕ) c*V m a b c i j (k-2)) := by
  have diff : (fun x : ℕ => H (j+1) (m+1:ℕ) (b+1:ℕ) (x+1:ℕ) - H (j+1) (m+1:ℕ) (b+1:ℕ) x) =
      fun x : ℕ => (((j:ℚ)+1)*(2*((m:ℚ)+1)-j))*H j m b x := by
    funext x
    simpa using difference j (m+1:ℕ) (b+1:ℕ) x
  unfold partner
  rw [diff, W_scale,block_connection m c k hk]
  simp only [Nat.add_sub_cancel,Nat.cast_add_one]
  change _ * (block m a i * (C _ * block m b j) * _).coeff m = _
  have distribute (A B D E : ℚ[X]) (t u v : ℚ) :
      A * (C t * B) * (C u * D - C v * E) =
        C t * (C u * (A*B*D) - C v * (A*B*E)) := by ring
  rw [distribute]
  simp only [coeff_C_mul,coeff_sub,V]
  ring

private def Statement (m : ℕ) : Prop :=
  ∀ (a b c i j k : ℕ), a+b+c=2*m → i ≤ a → j ≤ b → k ≤ c → i ≤ m → j ≤ m → k ≤ m →
    Signed (i+j+k) (V m a b c i j k)

private theorem signed_partner {m a b c i j k : ℕ} (ih : Statement m)
    (cap : a+1+b+c=2*(m+1)) (hia : i ≤ a) (hjb : j ≤ b) (hkc : k ≤ c)
    (him : i ≤ m) (hjm : j ≤ m+1) (hki : k ≤ i+1) :
    Signed (i+1+j+k) (-(partner m a b c i j k)) := by
  cases j with
  | zero => simpa [partner,H,W] using signed_zero (i+1+0+k)
  | succ j =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    have hk : k ≤ m := by omega
    have ik := ih a b c i j k (by omega) hia (by omega) hkc him (by omega) hk
    have ik' := ih a b c i j (k-2) (by omega) hia (by omega) (by omega) him (by omega) (by omega)
    have hkm : (k:ℚ) < (m+1:ℕ) := by exact_mod_cast (show k < m+1 by omega)
    have ht := (top_pos (Nat.cast_nonneg (α:=ℚ) k) hkm).le
    have hl := lower_nonneg (show (k:ℚ) ≤ (c:ℚ) by exact_mod_cast hkc) hkm
    have hs : Signed (i+1+(j+1)+k) (lower k (m+1:ℕ) c * V m a b c i j (k-2)) := by
      by_cases h : 2 ≤ k
      · exact signed_scale hl (signed_period (by omega) ik')
      · obtain rfl|rfl : k=0 ∨ k=1 := by omega
        all_goals simpa [lower] using signed_zero _
    have negtop := signed_scale ht (signed_flip (d:=i+1+(j+1)+k) (by omega) ik)
    rw [partner_succ _ _ _ _ _ _ _ hk]
    rw [show -( ((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j)*
        (top k (m+1:ℕ)*V m a b c i j k - lower k (m+1:ℕ) c*V m a b c i j (k-2))) =
        (((b:ℚ)+1)*((j:ℚ)+1)*(2*((m:ℚ)+1)-j))*
        (top k (m+1:ℕ)*(-V m a b c i j k) + lower k (m+1:ℕ) c*V m a b c i j (k-2)) by ring]
    apply signed_scale _ (signed_add negtop hs)
    have : (j:ℚ) ≤ (m:ℚ) := by exact_mod_cast (show j ≤ m by omega)
    exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℚ) m])

private theorem V_const (m a b c : ℕ) : Signed 0 (V m a b c 0 0 0) := by
  refine ⟨fun _ => ?_,fun h => by omega,fun h => by omega⟩
  unfold V
  have mul_nn (p q : ℚ[X]) (hp : ∀ n,0 ≤ p.coeff n) (hq : ∀ n,0 ≤ q.coeff n) :
      ∀ n,0 ≤ (p*q).coeff n := fun n => by
    rw [coeff_mul]
    exact sum_nonneg fun t _ => mul_nonneg (hp _) (hq _)
  have h (s n : ℕ) : 0 ≤ (block m s 0).coeff n := by simp [block,H]
  exact mul_nn _ _ (mul_nn _ _ (h a) (h b)) (h c) m

private theorem first_largest {m : ℕ} (ih : Statement m) {a b c i j k : ℕ}
    (cap : a+b+c=2*(m+1)) (hia : i ≤ a) (hjb : j ≤ b) (hkc : k ≤ c)
    (him : i ≤ m+1) (hji : j ≤ i) (hki : k ≤ i) : Signed (i+j+k) (V (m+1) a b c i j k) := by
  cases i with
  | zero =>
    obtain rfl : j=0 := by omega
    obtain rfl : k=0 := by omega
    exact V_const ..
  | succ i =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    have x := signed_partner ih cap (by omega) hjb hkc (by omega) (by omega) hki
    have y := signed_partner (a:=a) (b:=c) (c:=b) (i:=i) (j:=k) (k:=j) ih
      (by omega) (by omega) hkc hjb (by omega) (by omega) hji
    rw [show i+1+k+j=i+1+j+k by omega] at y
    rw [recurrence _ _ _ _ _ _ _ cap,show -((a:ℚ)+1)*(partner m a b c i j k+partner m a c b i k j)=
      ((a:ℚ)+1)*(-partner m a b c i j k + -partner m a c b i k j) by ring]
    exact signed_scale (by positivity) (signed_add x y)

/-- Joint Hahn moments have the sign determined by the total degree modulo four.
Capacity-zero blocks include the cases with fewer than three blocks. -/
theorem vertex_sign (m a b c i j k : ℕ) (cap : a+b+c=2*m) (hia : i ≤ a) (hjb : j ≤ b)
    (hkc : k ≤ c) (him : i ≤ m) (hjm : j ≤ m) (hkm : k ≤ m) : Signed (i+j+k) (V m a b c i j k) := by
  suffices h : ∀ n, Statement n from h m a b c i j k cap hia hjb hkc him hjm hkm
  intro n
  induction n with
  | zero =>
    intro a b c i j k _ _ _ _ h₁ h₂ h₃
    obtain rfl : i=0 := by omega
    obtain rfl : j=0 := by omega
    obtain rfl : k=0 := by omega
    exact V_const ..
  | succ n ih =>
    intro a b c i j k hca ha hb hc hi hj hk
    by_cases h : j ≤ i ∧ k ≤ i
    · exact first_largest ih hca ha hb hc hi h.1 h.2
    by_cases g : k ≤ j
    · have z := first_largest (a:=b) (b:=a) (c:=c) ih (by omega) hb ha hc hj (by omega) g
      simpa [V,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using z
    · have z := first_largest (a:=c) (b:=a) (c:=b) ih (by omega) hc ha hb hk (by omega) (by omega)
      simpa [V,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using z

end Kashyap.Sign

/-! Factor signed local moments across the vertices of a finite bipartite network. -/
namespace Kashyap.Network
open Finset

/-- Coordinates on the edges adjoining a vertex. -/
abbrev Fiber {E V : Type*} (q : E → V) (v : V) := {e : E // q e = v}

def partitionEquiv {E V : Type*} (q : E → V) (X : E → Type*) :
    (∀ e, X e) ≃ (∀ v, ∀ i : Fiber q v, X i.1) where
  toFun x _ i := x i.1
  invFun y e := y (q e) ⟨e,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext v i
    rcases i with ⟨i,rfl⟩
    rfl

section Partition
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {X : E → Type*} [∀ e, Fintype (X e)]
  (q : E → V) (w : ∀ v, (∀ i : Fiber q v, X i.1) → ℚ)

noncomputable def law (x : ∀ e, X e) : ℚ :=
  ∏ v, w v (fun i => x i.1)

theorem sum_law : (∑ x, law q w x) = ∏ v, ∑ y, w v y := by
  classical
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (partitionEquiv q X) _ _ (fun _ => rfl)

theorem moment_partition {D : E → Type*} [∀ e, Fintype (D e)]
    (p : ∀ e, D e → X e → ℚ) (d : ∀ e, D e) :
    moment (law q w) p d =
    ∏ v, ∑ y : ∀ i : Fiber q v, X i.1,
      w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i) := by
  classical
  rw [← sum_law q (fun v y => w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i))]
  unfold moment
  apply sum_congr rfl
  intro x _
  unfold law
  rw [prod_mul_distrib, Fintype.prod_fiberwise q (fun e => p e (d e) (x e))]
end Partition

def Signed (n : ℕ) (x : ℚ) : Prop :=
  (n % 4 = 0 → 0 ≤ x) ∧ (n % 4 = 2 → x ≤ 0) ∧ (n % 2 = 1 → x = 0)

theorem signed_mul {a b : ℕ} {x y : ℚ} (hx : Signed a x) (hy : Signed b y) :
    Signed (a+b) (x*y) := by
  obtain ⟨ha,ha',hao⟩ := hx
  obtain ⟨hb,hb',hbo⟩ := hy
  by_cases ao : a%2=1
  · simp [Signed,hao ao]
  by_cases bo : b%2=1
  · simp [Signed,hbo bo]
  have ac : a%4=0 ∨ a%4=2 := by omega
  have bc : b%4=0 ∨ b%4=2 := by omega
  rcases ac with ac | ac <;> rcases bc with bc | bc <;> refine ⟨?_,?_,?_⟩
  all_goals intro hn
  all_goals first
    | (exfalso; omega)
    | exact mul_nonneg (ha ac) (hb bc)
    | exact mul_nonneg_of_nonpos_of_nonpos (ha' ac) (hb' bc)
    | exact mul_nonpos_of_nonneg_of_nonpos (ha ac) (hb' bc)
    | exact mul_nonpos_of_nonpos_of_nonneg (ha' ac) (hb bc)

theorem signed_prod {V : Type*} (s : Finset V) (deg : V → ℕ) (f : V → ℚ)
    (h : ∀ v ∈ s, Signed (deg v) (f v)) : Signed (∑ v ∈ s, deg v) (∏ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Signed]
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact signed_mul (h a (mem_insert_self ..)) (ih (fun v hv => h v (mem_insert_of_mem hv)))

theorem paired {d : ℕ} {x y : ℚ} (hx : Signed d x) (hy : Signed d y) : 0 ≤ x*y := by
  by_cases odd : d%2=1
  · simp [hx.2.2 odd]
  by_cases four : d%4=0
  · exact mul_nonneg (hx.1 four) (hy.1 four)
  have two : d%4=2 := by omega
  exact mul_nonneg_of_nonpos_of_nonpos (hx.2.1 two) (hy.2.1 two)

theorem signed_moment {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {X D : E → Type*} [∀ e, Fintype (X e)] [∀ e, Fintype (D e)]
    (q : E → V) (w : ∀ v, (∀ i : Fiber q v, X i.1) → ℚ)
    (p : ∀ e, D e → X e → ℚ) (deg : ∀ e, D e → ℕ) (d : ∀ e, D e)
    (h : ∀ v, Signed (∑ i : Fiber q v, deg i.1 (d i.1))
      (∑ y : ∀ i : Fiber q v, X i.1, w v y * ∏ i : Fiber q v, p i.1 (d i.1) (y i))) :
    Signed (∑ e, deg e (d e)) (moment (law q w) p d) := by
  rw [moment_partition, ← Fintype.sum_fiberwise q (fun e => deg e (d e))]
  exact signed_prod univ _ _ (fun v _ => h v)

end Kashyap.Network

/-! Normalization and the sign of local moments at vertices of degree at most three. -/

namespace Kashyap.Vertex

open Finset Polynomial Orthogonal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distribution of the block counts for a uniform sample of size `m`. -/
noncomputable def localLaw (m : ℕ) (b : V → ℕ) (x : ∀ i, Index m (b i)) : ℚ :=
  (if (∑ i, count m (b i) (x i)) = m then
    ∏ i, ((b i).choose (count m (b i) (x i)) : ℚ)
  else 0) / ((2*m).choose m : ℚ)

private theorem central_pos (m : ℕ) : 0 < ((2*m).choose m : ℚ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

private theorem law_coeff (m : ℕ) (b : V → ℕ) (f : V → ℕ → ℚ)
    (cap : ∑ i, b i = 2*m) :
    (∑ x : ∀ i, Index m (b i), localLaw m b x * ∏ i, f i (count m (b i) (x i))) =
      (∏ i, Sampling.W (b i) (f i)).coeff m / ((2*m).choose m : ℚ) := by
  rw [Counts.coeff_prod_W m b f cap, sum_div]
  apply sum_congr rfl
  intro x _
  unfold localLaw
  by_cases hx : (∑ i, count m (b i) (x i)) = m <;>
    simp only [Counts.count, count] at hx ⊢
  · simp only [hx, if_true, prod_mul_distrib]
    ring
  · simp [hx]

/-- The sum of the local probabilities is one. -/
theorem law_norm (m : ℕ) (b : V → ℕ) (cap : ∑ i, b i = 2*m) :
    (∑ x, localLaw m b x) = 1 := by
  simpa [Counts.coeff_prod_W_one m b cap, (central_pos m).ne'] using
    law_coeff m b (fun _ _ => 1) cap

private theorem block_zero (m : ℕ) : Sign.block m 0 0 = 1 := by
  simp [Sign.block, Hahn.H, Counts.W_one]

omit [DecidableEq V] in
private theorem padded_sign (m : ℕ) (b d : V → ℕ) (cap : ∑ i, b i = 2*m)
    (small : Fintype.card V ≤ 3) (hd : ∀ i, d i ≤ b i ∧ d i ≤ m) :
    Sign.Signed (∑ i, d i) ((∏ i, Sign.block m (b i) (d i)).coeff m) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin 3) (by simpa using small)
  let b' : Fin 3 → ℕ := Function.extend e b (fun _ => 0)
  let d' : Fin 3 → ℕ := Function.extend e d (fun _ => 0)
  have at_b (i : V) : b' (e i) = b i := e.injective.extend_apply ..
  have at_d (i : V) : d' (e i) = d i := e.injective.extend_apply ..
  have out (i : Fin 3) (hi : i ∉ univ.map e) : b' i = 0 ∧ d' i = 0 := by
    have h : ¬∃ j, e j = i := by simpa using hi
    exact ⟨Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h⟩
  have cap' : ∑ i, b' i = 2*m := by
    rw [← sum_subset (subset_univ (univ.map e)) (fun i _ hi => (out i hi).1),
      sum_map]
    simpa only [at_b] using cap
  have sum_d : (∑ i, d' i) = ∑ i, d i := by
    rw [← sum_subset (subset_univ (univ.map e)) (fun i _ hi => (out i hi).2), sum_map]
    simp only [at_d]
  have prod_block : (∏ i, Sign.block m (b' i) (d' i)) = ∏ i, Sign.block m (b i) (d i) := by
    rw [← prod_subset (subset_univ (univ.map e)), prod_map]
    · simp only [at_b, at_d]
    · intro i _ hi
      rw [(out i hi).1, (out i hi).2, block_zero]
  have hd' (i : Fin 3) : d' i ≤ b' i ∧ d' i ≤ m := by
    by_cases hi : i ∈ univ.map e
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      simpa only [at_b, at_d] using hd j
    · simp [(out i hi).1, (out i hi).2]
  rw [← sum_d, ← prod_block, Fin.sum_univ_three, Fin.prod_univ_three]
  rw [Fin.sum_univ_three] at cap'
  exact Sign.vertex_sign m (b' 0) (b' 1) (b' 2) (d' 0) (d' 1) (d' 2)
    cap' (hd' 0).1 (hd' 1).1 (hd' 2).1 (hd' 0).2 (hd' 1).2 (hd' 2).2

/-- A vertex with at most three blocks has the prescribed Hahn moment sign. -/
theorem law_sign (m : ℕ) (b : V → ℕ) (d : ∀ i, Index m (b i))
    (cap : ∑ i, b i = 2*m) (small : Fintype.card V ≤ 3) :
    Network.Signed (∑ i, (d i).val)
      (∑ x, localLaw m b x * ∏ i, poly m (b i) (d i) (x i)) := by
  have hd (i : V) : (d i).val ≤ b i ∧ (d i).val ≤ m := by
    have h := (d i).isLt
    omega
  change Network.Signed (∑ i, (d i).val)
    (∑ x, localLaw m b x * ∏ i, Hahn.H (d i).val m (b i) (count m (b i) (x i)))
  rw [law_coeff m b (fun i x => Hahn.H (d i).val m (b i) x) cap]
  have h := padded_sign m b (fun i => (d i).val) cap small hd
  exact ⟨fun h₀ => div_nonneg (h.1 h₀) (central_pos m).le,
    fun h₂ => div_nonpos_of_nonpos_of_nonneg (h.2.1 h₂) (central_pos m).le,
    fun h₁ => by
      change (∏ i, Sign.block m (b i) (d i).val).coeff m / _ = 0
      rw [h.2.2 h₁, zero_div]⟩

end Kashyap.Vertex

/-! Transport from a multiset partition to the vertex map of a finite network. -/

namespace Kashyap.Incidence

open scoped BigOperators

/-- The distinct members of a multiset, with the finite type supplied by Mathlib. -/
abbrev Members {E : Type*} (m : Multiset E) := {e : E // e ∈ m}

variable {E : Type*} {T : Multiset (Multiset E)} {U : Multiset E}

theorem mem_total {v : Multiset E} (hTU : T.sum = U) (hv : v ∈ T) {e : E}
    (he : e ∈ v) : e ∈ U := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl he)

private theorem exists_block {e : E} (he : e ∈ T.sum) : ∃ v ∈ T, e ∈ v := by
  induction T using Multiset.induction_on with
  | empty => simp at he
  | cons v T ih =>
    rcases Multiset.mem_add.mp (Multiset.sum_cons v T ▸ he) with hv | ht
    · exact ⟨v, Multiset.mem_cons_self _ _, hv⟩
    · obtain ⟨w, hw, hew⟩ := ih ht
      exact ⟨w, Multiset.mem_cons_of_mem hw, hew⟩

private theorem eq_block_of_mem {v w : Multiset E} {e : E} (hTU : T.sum = U)
    (hU : U.Nodup) (hv : v ∈ T) (hw : w ∈ T) (hev : e ∈ v) (hew : e ∈ w) : v = w := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  rcases Multiset.mem_cons.mp hw with rfl | hw
  · rfl
  · exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hU) hev
      (mem_total rfl hw hew)).elim

theorem block_nodup {v : Multiset E} (hTU : T.sum = U) (hU : U.Nodup) (hv : v ∈ T) :
    v.Nodup := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  exact (Multiset.nodup_add.mp hU).1

theorem blocks_nodup (hTU : T.sum = U) (hU : U.Nodup)
    (hNonempty : ∀ v ∈ T, v ≠ 0) : T.Nodup := by
  subst U
  induction T using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons v T ih =>
    rw [Multiset.sum_cons] at hU
    obtain ⟨_, hT, hDisjoint⟩ := Multiset.nodup_add.mp hU
    refine Multiset.nodup_cons.mpr ⟨?_, ih (fun w hw =>
      hNonempty w (Multiset.mem_cons_of_mem hw)) hT⟩
    intro hv
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero
      (hNonempty v (Multiset.mem_cons_self _ _))
    exact Multiset.disjoint_left.mp hDisjoint he (mem_total rfl hv he)

/-- Send an edge to a block containing it. A duplicate-free total makes the block unique. -/
noncomputable def endpoint (hTU : T.sum = U) (e : Members U) : Members T :=
  let hex := exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)
  ⟨hex.choose, hex.choose_spec.1⟩

theorem mem_endpoint (hTU : T.sum = U) (e : Members U) :
    e.val ∈ (endpoint hTU e).val :=
  (exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)).choose_spec.2

theorem mem_iff_endpoint_eq (hTU : T.sum = U) (hU : U.Nodup) (e : Members U)
    (v : Members T) : e.val ∈ v.val ↔ endpoint hTU e = v := by
  constructor
  · intro he
    exact Subtype.ext (eq_block_of_mem hTU hU (endpoint hTU e).property v.property
      (mem_endpoint hTU e) he)
  · rintro rfl
    exact mem_endpoint hTU e

/-- Forgetting the ambient edge subtype identifies each fiber with the members of its block. -/
def fiberEquiv (hTU : T.sum = U) (hU : U.Nodup) (v : Members T) :
    Network.Fiber (endpoint hTU) v ≃ Members v.val where
  toFun e := ⟨e.val.val, (mem_iff_endpoint_eq hTU hU e.val v).mpr e.property⟩
  invFun e :=
    let edge : Members U := ⟨e.val, mem_total hTU v.property e.property⟩
    ⟨edge, (mem_iff_endpoint_eq hTU hU edge v).mp e.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

variable [DecidableEq E]

theorem members_card (m : Multiset E) (hm : m.Nodup) : Fintype.card (Members m) = m.card :=
  Fintype.card_of_subtype (p := fun e => e ∈ m) ⟨m, hm⟩ fun _ => Iff.rfl

theorem members_prod {A : Type*} [CommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∏ i : Members m, f i.val) = (m.map f).prod := by
  rw [Finset.prod_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

theorem members_sum {A : Type*} [AddCommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∑ i : Members m, f i.val) = (m.map f).sum := by
  rw [Finset.sum_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

theorem fiber_sum {A : Type*} [AddCommMonoid A] (hTU : T.sum = U) (hU : U.Nodup)
    (v : Members T) (f : E → A) :
    (∑ i : Network.Fiber (endpoint hTU) v, f i.val.val) = (v.val.map f).sum := by
  rw [← members_sum v.val (block_nodup hTU hU v.property) f]
  exact Fintype.sum_equiv (fiberEquiv hTU hU v) _ _ (fun _ => rfl)

theorem fiber_card (hTU : T.sum = U) (hU : U.Nodup) (v : Members T) :
    Fintype.card (Network.Fiber (endpoint hTU) v) = v.val.card :=
  (Fintype.card_congr (fiberEquiv hTU hU v)).trans
    (members_card _ (block_nodup hTU hU v.property))

theorem vertex_card (hTU : T.sum = U) (hU : U.Nodup) (hNonempty : ∀ v ∈ T, v ≠ 0) :
    Fintype.card (Members T) = T.card :=
  members_card _ (blocks_nodup hTU hU hNonempty)

end Kashyap.Incidence

/-! Feasible counts and repeated enumerations of configurations. -/

namespace Kashyap.Cover

open Finset

/-- A finite enumeration covering all legal configurations gives an upper bound
on their total nonnegative weight, even when a configuration occurs repeatedly. -/
theorem sum_le_of_cover {T Ω : Type*} [Fintype T] [Fintype Ω]
    (legal : T → Prop) [DecidablePred legal] (w : T → ℚ) (f : Ω → T)
    (hw : ∀ x, 0 ≤ w x) (cover : ∀ x, legal x → ∃ i, f i = x) :
    (∑ x, if legal x then w x else 0) ≤ ∑ i, w (f i) := by
  classical
  rw [← Fintype.sum_fiberwise' f w]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · obtain ⟨i, hi⟩ := cover x hx
    exact single_le_sum (fun _ _ => hw x) (mem_univ (⟨i,hi⟩ : {i // f i = x}))
  · exact sum_nonneg (fun _ _ => hw x)

/-- In a balanced block, a feasible entry lies in the one-edge support. -/
theorem entry_bounds {E : Type*} (t : Multiset E) (m : ℕ) (b z : E → ℕ)
    (hcap : (t.map b).sum = 2*m) (hsel : (t.map z).sum = m)
    (hle : ∀ e ∈ t, z e ≤ b e) {e : E} (he : e ∈ t) :
    b e - m ≤ z e ∧ z e ≤ min (b e) m ∧ b e ≤ 2*m := by
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem he
  have hrest : (u.map z).sum ≤ (u.map b).sum :=
    Multiset.sum_map_le_sum_map _ _ (fun j hj => hle j (Multiset.mem_cons_of_mem hj))
  have hsingle := hle e (Multiset.mem_cons_self _ _)
  simp only [Multiset.map_cons, Multiset.sum_cons] at hcap hsel
  omega

theorem exists_entry_index {E : Type*} (t : Multiset E) (m : ℕ) (b z : E → ℕ)
    (hcap : (t.map b).sum = 2*m) (hsel : (t.map z).sum = m)
    (hle : ∀ e ∈ t, z e ≤ b e) {e : E} (he : e ∈ t) :
    ∃ x : Orthogonal.Index m (b e), Orthogonal.count m (b e) x = z e := by
  obtain ⟨hlo, hhi, hb⟩ := entry_bounds t m b z hcap hsel hle he
  exact Orthogonal.exists_count m (b e) (z e) hb (by omega) (by omega) (by omega)

/-- Every product of the binomial-ratio factors has nonnegative weight. -/
theorem ratio_prod_nonneg {E : Type*} (u : Multiset E) (n m : ℕ) (b z : E → ℕ) :
    0 ≤ (u.map fun e => (n.choose m : ℚ) *
      ((b e).choose (z e) : ℚ) / ((n - b e).choose (m - z e) : ℚ)).prod := by
  apply Multiset.prod_nonneg
  intro q hq
  obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hq
  positivity

end Kashyap.Cover

/-! The balanced matrix inequality in the finite-edge formulation. -/
namespace Kashyap.Graph
open Finset Orthogonal Network

def Margin {E V : Type*} [Fintype E] [DecidableEq V] (q : E → V) (z : E → ℕ) (m : ℕ) : Prop :=
  ∀ v, (∑ i : Fiber q v, z i.1) = m

def value (m b z : ℕ) : ℚ :=
  ((2*m).choose m:ℚ)*(b.choose z:ℚ)/((2*m-b).choose (m-z):ℚ)

section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

noncomputable def side (m : ℕ) (b : E → ℕ) (q : E → V) (x : ∀ e, Index m (b e)) : ℚ :=
  law q (fun v => Vertex.localLaw m (fun i : Fiber q v => b i.1)) x

private theorem side_sum (m : ℕ) (b : E → ℕ) (q : E → V) (cap : Margin q b (2*m)) :
    (∑ x, side m b q x) = 1 := by
  unfold side
  rw [sum_law]
  simp [Vertex.law_norm m _ (cap _)]

private theorem side_signed (m : ℕ) (b : E → ℕ) (q : E → V) (cap : Margin q b (2*m))
    (small : ∀ v, Fintype.card (Fiber q v) ≤ 3) (d : ∀ e, Index m (b e)) :
    Signed (∑ e, (d e).val) (moment (side m b q) (fun e => poly m (b e)) d) := by
  apply signed_moment q (fun v => Vertex.localLaw m (fun i : Fiber q v => b i.1))
    (fun e => poly m (b e)) (fun _ i => i.val)
  exact fun v => Vertex.law_sign m _ (fun i : Fiber q v => d i.1) (cap v) (small v)

omit [DecidableEq E] in
open Classical in
private theorem side_eq (m : ℕ) (b : E → ℕ) (q : E → V) (x : ∀ e, Index m (b e)) :
    side m b q x =
    (if Margin q (fun e => count m (b e) (x e)) m then
      ∏ e, ((b e).choose (count m (b e) (x e)):ℚ) else 0) /
        ((2*m).choose m:ℚ)^(Fintype.card V) := by
  classical
  unfold side law Vertex.localLaw
  rw [prod_div_distrib]
  simp only [prod_const, card_univ]
  by_cases h : Margin q (fun e => count m (b e) (x e)) m
  · rw [if_pos h]
    simp only [h _, if_true]
    rw [Fintype.prod_fiberwise q (fun e => ((b e).choose (count m (b e) (x e)):ℚ))]
  · rw [if_neg h]
    obtain ⟨v,hv⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ v) (if_neg hv)]

end

private theorem cell_identity (m b : ℕ) (hb : b ≤ 2*m) (x : Index m b) :
    (b.choose (count m b x):ℚ)*(b.choose (count m b x):ℚ)*(weight m b x)⁻¹ =
    value m b (count m b x) := by
  have h := count_bounds m b hb x
  have num : (b.choose (count m b x):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h.1).ne'
  have den : ((2*m-b).choose (m-count m b x):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h.2.2).ne'
  have pos : ((2*m).choose m:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show m ≤ 2*m by omega)).ne'
  unfold weight value
  field_simp

open Classical in
theorem bound {E R S : Type*} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S]
    (m : ℕ) (b : E → ℕ) (r : E → R) (s : E → S) (hb : ∀ e, b e ≤ 2*m)
    (hr : Margin r b (2*m)) (hs : Margin s b (2*m))
    (sr : ∀ v, Fintype.card (Fiber r v) ≤ 3) (ss : ∀ v, Fintype.card (Fiber s v) ≤ 3) :
    ((2*m).choose m:ℚ)^(Fintype.card R+Fintype.card S) ≤
      ∑ x : ∀ e, Index m (b e),
        if Margin r (fun e => count m (b e) (x e)) m ∧ Margin s (fun e => count m (b e) (x e)) m
        then ∏ e, value m (b e) (count m (b e) (x e)) else 0 := by
  classical
  let C : ℚ := (2*m).choose m
  have hc : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have lower := collision_ge_one (side m b r) (side m b s) (fun e => weight m (b e))
    (fun e => poly m (b e)) (fun e i => (norm m (b e) i)⁻¹)
    (fun e i => (inv_pos.mpr (norm_pos m (b e) (hb e) i)).le)
    (fun _ => 0) (side_sum m b r hr) (side_sum m b s hs)
    (fun e => by simp [norm_zero m (b e) (hb e)])
    (fun e => poly_zero m (b e)) (fun e => diagonal m (b e) (hb e))
    (fun d => paired (side_signed m b r hr sr d) (side_signed m b s hs ss d))
  have result := mul_le_mul_of_nonneg_left lower
    (pow_nonneg hc.le (Fintype.card R+Fintype.card S))
  rw [mul_one, mul_sum] at result
  refine result.trans_eq (sum_congr rfl ?_)
  intro x _
  rw [side_eq, side_eq]
  by_cases row : Margin r (fun e => count m (b e) (x e)) m
  · by_cases col : Margin s (fun e => count m (b e) (x e)) m
    · rw [if_pos row, if_pos col, if_pos ⟨row,col⟩]
      let n (e : E) : ℚ := (b e).choose (count m (b e) (x e))
      let t (e : E) : ℚ := (weight m (b e) (x e))⁻¹
      change C^(_+_) * (((∏ e, n e)/C^_) * ((∏ e, n e)/C^_) * ∏ e, t e) = _
      calc
        _ = (∏ e, n e)*(∏ e, n e)*∏ e, t e := by rw [pow_add]; field_simp [hc.ne']
        _ = ∏ e, n e*n e*t e := by simp only [prod_mul_distrib]
        _ = _ := prod_congr rfl (fun e _ => cell_identity m (b e) (hb e) (x e))
    · simp [col]
  · simp [row]

end Kashyap.Graph

/-! The balanced network bound in the exact statement of H1. -/

open scoped BigOperators

open Kashyap in
theorem OMA.solution : OMA.R_mo_198423_R1.H1 := by
  classical
  intro m n hm _ hmn E Ω _ R S b f margin legal hRS hnd _ hcap hdeg hfeas hcover
  subst n
  let Edge := Incidence.Members R.sum
  let r := Incidence.endpoint (T := R) (U := R.sum) rfl
  let s := Incidence.endpoint (T := S) (U := R.sum) hRS.symm
  let capacity (e : Edge) := b e.val
  have margin_iff {T : Multiset (Multiset E)} (δ : T.sum = R.sum) (z : E → ℕ) (k : ℕ) :
      Graph.Margin (Incidence.endpoint δ) (fun e => z e.val) k ↔
        ∀ t ∈ T, (t.map z).sum = k := by
    change (∀ v : Incidence.Members T,
      (∑ i : Network.Fiber (Incidence.endpoint δ) v, z i.val.val) = k) ↔ _
    constructor
    · intro h t ht
      exact (Incidence.fiber_sum δ hnd ⟨t, ht⟩ z).symm.trans (h ⟨t, ht⟩)
    · intro h v
      exact (Incidence.fiber_sum δ hnd v z).trans (h v.val v.property)
  have hr : Graph.Margin r capacity (2*m) :=
    (margin_iff rfl b (2*m)).mpr (fun t ht => hcap t (Multiset.mem_add.mpr (Or.inl ht)))
  have hs : Graph.Margin s capacity (2*m) :=
    (margin_iff hRS.symm b (2*m)).mpr (fun t ht => hcap t (Multiset.mem_add.mpr (Or.inr ht)))
  have hb (e : Edge) : capacity e ≤ 2*m := by
    have hv := hcap (r e).val (Multiset.mem_add.mpr (Or.inl (r e).property))
    obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem (Incidence.mem_endpoint rfl e)
    change ((r e).val.map b).sum = 2*m at hv
    rw [hu, Multiset.map_cons, Multiset.sum_cons] at hv
    exact (Nat.le_add_right _ _).trans (le_of_eq hv)
  have sr (v : Incidence.Members R) : Fintype.card (Network.Fiber r v) ≤ 3 :=
    (Incidence.fiber_card rfl hnd v).trans_le (hdeg v.val (Multiset.mem_add.mpr (Or.inl v.property)))
  have ss (v : Incidence.Members S) : Fintype.card (Network.Fiber s v) ≤ 3 :=
    (Incidence.fiber_card hRS.symm hnd v).trans_le (hdeg v.val (Multiset.mem_add.mpr (Or.inr v.property)))
  have nonempty (t : Multiset E) (ht : t ∈ R + S) : t ≠ 0 := by
    intro hz
    have h := hcap t ht
    change (t.map b).sum = 2*m at h
    simp only [hz, Multiset.map_zero, Multiset.sum_zero] at h
    omega
  have cardR : Fintype.card (Incidence.Members R) = R.card :=
    Incidence.vertex_card rfl hnd (fun v hv => nonempty v (Multiset.mem_add.mpr (Or.inl hv)))
  have cardS : Fintype.card (Incidence.Members S) = S.card :=
    Incidence.vertex_card hRS.symm hnd (fun v hv => nonempty v (Multiset.mem_add.mpr (Or.inr hv)))
  let Config := ∀ e : Edge, Orthogonal.Index m (capacity e)
  let counts (x : Config) (e : Edge) := Orthogonal.count m (capacity e) (x e)
  let valid (x : Config) := Graph.Margin r (counts x) m ∧ Graph.Margin s (counts x) m
  let weight (x : Config) := ∏ e : Edge, Graph.value m (capacity e) (counts x e)
  have weight_nonneg (x : Config) : 0 ≤ weight x := by
    apply Finset.prod_nonneg
    intro e _
    unfold Graph.value
    positivity
  have represent (i : Ω) (e : Edge) : ∃ x : Orthogonal.Index m (capacity e),
      Orthogonal.count m (capacity e) x = f i e.val := by
    have hv : (r e).val ∈ R + S := Multiset.mem_add.mpr (Or.inl (r e).property)
    exact Cover.exists_entry_index _ m b (f i) (hcap _ hv) ((hfeas i).1 _ hv)
      (fun j hj => (hfeas i).2 j (Incidence.mem_total rfl (r e).property hj))
      (Incidence.mem_endpoint rfl e)
  let enumerate (i : Ω) : Config := fun e => (represent i e).choose
  have enum_counts (i : Ω) (e : Edge) : counts (enumerate i) e = f i e.val :=
    (represent i e).choose_spec
  have covers (x : Config) (hx : valid x) : ∃ i, enumerate i = x := by
    let z (e : E) := if he : e ∈ R.sum then counts x ⟨e, he⟩ else 0
    have hz (e : Edge) : z e.val = counts x e := by simp [z, e.property]
    have hz' : (fun e : Edge => z e.val) = counts x := funext hz
    have hlegal : legal z := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with ht | ht
        · have h : Graph.Margin r (fun e => z e.val) m := hz'.symm ▸ hx.1
          exact (margin_iff rfl z m).mp h t ht
        · have h : Graph.Margin s (fun e => z e.val) m := hz'.symm ▸ hx.2
          exact (margin_iff hRS.symm z m).mp h t ht
      · intro e he
        rw [hz ⟨e, he⟩]
        exact (Orthogonal.count_bounds m (b e) (hb ⟨e, he⟩) (x ⟨e, he⟩)).1
    obtain ⟨i, hi⟩ := hcover z hlegal
    refine ⟨i, funext fun e => Orthogonal.count_injective m (capacity e) ?_⟩
    exact (enum_counts i e).trans ((hi e.val e.property).trans (hz e))
  have bound := Graph.bound m capacity r s hb hr hs sr ss
  rw [cardR, cardS] at bound
  refine bound.trans ((Cover.sum_le_of_cover valid weight enumerate weight_nonneg covers).trans_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  change (∏ e : Edge, Graph.value m (capacity e) (counts (enumerate i) e)) = _
  simp only [enum_counts, capacity]
  exact Incidence.members_prod R.sum hnd (fun e => Graph.value m (b e) (f i e))
