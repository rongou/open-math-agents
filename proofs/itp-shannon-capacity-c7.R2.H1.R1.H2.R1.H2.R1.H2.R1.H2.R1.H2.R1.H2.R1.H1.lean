import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Acelogic

namespace SevenCycleFourier
noncomputable def theta := OMA.S_itp_shannon_capacity_c7.lovaszThetaOddCycle 7
theorem theta_pos : 0<theta := by
  unfold theta OMA.S_itp_shannon_capacity_c7.lovaszThetaOddCycle
  have c : 0<Real.cos (Real.pi/7) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  norm_num only [Nat.cast_ofNat]
  positivity
end SevenCycleFourier
namespace SevenCycleDual
open Finset ComplexConjugate
open scoped BigOperators
noncomputable section

abbrev Letter := ZMod 7
abbrev Block (n : ℕ) := Fin n → Letter
abbrev ch : AddChar Letter ℂ := ZMod.stdAddChar
def c : ℝ := Real.cos (Real.pi / 7)
def w (r : Letter) : ℝ := (c + (ch r).re) / (1+c)

theorem c_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem ch_neg (r : Letter) : ch (-r) = conj (ch r) := by
  change ((ZMod.toCircle (-r) : Circle) : ℂ) = _
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem ch_re (r : Letter) : (ch r).re = Real.cos (2*Real.pi*r.val/7) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

theorem w_neg (r : Letter) : w (-r)=w r := by simp [w,ch_neg]
theorem w_zero : w 0=1 := by
  have h := c_pos
  simp [w,add_comm c,show 1+c≠0 by linarith]
theorem w_nonneg (r : Letter) : 0 ≤ w r := by
  have short (a : Letter) (ha : a.val ≤ 3) : 0 ≤ w a := by
    have bound : (a.val:ℝ) ≤ 3 := by exact_mod_cast ha
    have le := Real.cos_le_cos_of_nonneg_of_le_pi (x:=2*Real.pi*a.val/7)
      (y:=Real.pi-Real.pi/7) (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bound)])
    rw [Real.cos_pi_sub] at le
    unfold w
    rw [ch_re]
    apply div_nonneg _ (by linarith [c_pos])
    unfold c
    linarith
  have halves : ∀ a : Letter, a.val≤3 ∨ (-a).val≤3 := by decide +kernel
  rcases halves r with h|h
  · exact short r h
  · rw [←w_neg]; exact short (-r) h

theorem w_one : w 1=2*c-1 := by
  have hp := c_pos
  unfold w
  rw [ch_re]
  have one : (1:Letter).val=1 := by decide
  rw [one]
  push_cast
  rw [show 2*Real.pi*1/7=2*(Real.pi/7) by ring,Real.cos_two_mul]
  change (c + (2*c^2-1))/(1+c)=2*c-1
  field_simp
  ring

private theorem charSum (t : Letter) :
    ∑ r : Letter,ch (t*r)=if t=0 then (7:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 7 h)

def kernel (x : Letter) : ℂ := ∑ r : Letter,(w r:ℂ)*ch (r*x)

theorem kernel_eval (x : Letter) :
    (2*(1+c):ℂ) * kernel x =
    2*(c:ℂ)*(if x=0 then 7 else 0) + (if x+1=0 then 7 else 0) + (if x-1=0 then 7 else 0) := by
  unfold kernel
  rw [mul_sum]
  have term (r : Letter) :
      (2*(1+c):ℂ)*((w r:ℂ)*ch (r*x)) =
       2*(c:ℂ)*ch (x*r) + ch ((x+1)*r) + ch ((x-1)*r) := by
    have h : (1+(c:ℂ)) ≠ 0 := by exact_mod_cast show (1:ℝ)+c≠0 by linarith [c_pos]
    have hpair := Complex.add_conj (ch r)
    rw [← ch_neg] at hpair
    push_cast at hpair
    rw [add_mul,sub_mul,sub_eq_add_neg,one_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,mul_comm r x]
    unfold w
    push_cast
    field_simp
    linear_combination -(ch (x*r))*hpair
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,charSum,charSum,charSum]

theorem kernel_zero : kernel 0=(SevenCycleFourier.theta:ℂ) := by
  have h := kernel_eval 0
  simp [show (1:Letter)≠0 by decide, show (-1:Letter)≠0 by decide] at h
  change kernel 0 = ((7*c/(1+c):ℝ):ℂ)
  push_cast
  have nz : (1+(c:ℂ))≠0 := by exact_mod_cast show (1:ℝ)+c≠0 by linarith [c_pos]
  field_simp
  linear_combination h/2

theorem kernel_far (x : Letter) (a : x≠0) (b : x≠1) (d : x≠ -1) : kernel x=0 := by
  have h := kernel_eval x
  have p : x+1≠0 := by simpa only [ne_eq,add_eq_zero_iff_eq_neg] using d
  have m : x-1≠0 := sub_ne_zero.mpr b
  simp [a,p,m] at h
  exact h.resolve_left (by exact_mod_cast show 1+c≠0 by linarith [c_pos])

end
end SevenCycleDual
namespace SevenCycleFourier
open Finset ComplexConjugate SimpleGraph OMA.S_itp_shannon_capacity_c7 SevenCycleDual
open scoped BigOperators
noncomputable section
abbrev Mode := Letter × Bool
abbrev Word (n:ℕ) := Fin n → Letter

/-- Split each complex character into real and imaginary coordinates. -/
def feature (t:Mode) (x:Letter) : ℝ :=
  Real.sqrt (w t.1) * if t.2 then (ch (t.1*x)).im else (ch (t.1*x)).re

private lemma sum_modes (f:Mode→ℝ) : (∑ t,f t)=∑ r:Letter,(f (r,false)+f (r,true)) := by
  rw [← univ_product_univ,sum_product]
  refine sum_congr rfl fun r _ => ?_
  have h : (univ : Finset Bool)={false,true} := by ext b; cases b <;> simp
  rw [h,sum_pair (by decide : (false:Bool)≠true)]

private lemma gram_kernel (i j:Letter) : (∑ t:Mode,feature t i*feature t j)=(kernel (i-j)).re := by
  rw [sum_modes]
  unfold kernel
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro r _
  have phase : ch (r*(i-j))=ch (r*i)*conj (ch (r*j)) := by
    rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,ch_neg]
  rw [phase]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,sub_zero]
  simp only [feature,Bool.false_eq_true,↓reduceIte]
  linear_combination ((ch (r*i)).re*(ch (r*j)).re+(ch (r*i)).im*(ch (r*j)).im)*Real.sq_sqrt (w_nonneg r)

theorem feature_gram (i j:Letter) :
    ∑ t:Mode, feature t i*feature t j =
      if (i-j).val=0 then theta
      else if (i-j).val=1 ∨ (i-j).val=6 then theta/(2*Real.cos (Real.pi/7)) else 0 := by
  rw [gram_kernel]
  let z : Letter := i-j
  have bridge : ∀ u:Letter, (u.val=0 ↔ u=0) ∧ ((u.val=1 ∨ u.val=6) ↔ (u=1 ∨ u= -1)) := by decide +kernel
  change (kernel z).re = if z.val=0 then theta else if z.val=1 ∨ z.val=6 then theta/(2*c) else 0
  simp only [(bridge z).1,(bridge z).2]
  by_cases zero : z=0
  · rw [if_pos zero,zero,kernel_zero,Complex.ofReal_re]
  rw [if_neg zero]
  by_cases near : z=1 ∨ z= -1
  · rw [if_pos near]
    have c1 : (1+(c:ℂ))≠0 := by exact_mod_cast show 1+c≠0 by linarith [c_pos]
    have cn : (c:ℂ)≠0 := by exact_mod_cast c_pos.ne'
    have id : kernel z = ((theta/(2*c):ℝ):ℂ) := by
      have den : (2*(1+c):ℂ)≠0 := mul_ne_zero (by norm_num) c1
      apply mul_left_cancel₀ den
      rw [kernel_eval]
      change _ = (2*(1+c):ℂ)*((7*c/(1+c)/(2*c):ℝ):ℂ)
      push_cast
      rcases near with h|h <;> rw [h] <;> simp +decide <;> field_simp [c1,cn]
    rw [id,Complex.ofReal_re]
  · rw [if_neg near,kernel_far z zero (fun h => near (Or.inl h)) (fun h => near (Or.inr h))]
    rfl

def row {n:ℕ} (x:Word n) (s:Fin n→Mode) := ∏ i,feature (s i) (x i)

theorem dot_row {n:ℕ} {C:Finset (Word n)} (ind:(strongPow (cycleGraph 7) n).IsIndepSet (↑C:Set (Word n)))
    {x y:Word n} (hx:x∈C) (hy:y∈C) :
    ∑ s:Fin n→Mode,row x s*row y s=if x=y then theta^n else 0 := by
  simp only [row,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i t => feature t (x i)*feature t (y i))]
  simp_rw [feature_gram]
  split_ifs with eq
  · subst y
    simp
  · have ex : ∃ i, x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i) := by
      by_contra! h
      exact ind hx hy eq ⟨eq,fun i => by by_cases e:x i=y i; exact Or.inl e; exact Or.inr (h i e)⟩
    obtain ⟨i,diff,far⟩ := ex
    have letters : ∀ a b:Fin 7, a≠b → ¬(cycleGraph 7).Adj a b →
      (a-b).val≠0 ∧ (a-b).val≠1 ∧ (a-b).val≠6 := by decide +kernel
    obtain ⟨h0,h1,h6⟩ := letters _ _ diff far
    have z : (x i-y i:Letter).val≠0 := h0
    have near : ¬((x i-y i:Letter).val=1 ∨ (x i-y i:Letter).val=6) := not_or.mpr ⟨h1,h6⟩
    exact prod_eq_zero (mem_univ i) (by rw [if_neg z,if_neg near])
end
end SevenCycleFourier


namespace SevenCycleFourier
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
theorem fin_gram (i j:Fin 7) :
    ∑ t:Mode,feature t i*feature t j =
      if (i-j).val=0 then theta
      else if (i-j).val=1 ∨ (i-j).val=6 then theta/(2*Real.cos (Real.pi/7)) else 0 := feature_gram i j
noncomputable def finRow {n} (x:Fin n→Fin 7) (t:Fin n→Mode) := row x t
theorem fin_dot_row {n} {C:Finset (Fin n→Fin 7)}
    (hi:(strongPow (cycleGraph 7) n).IsIndepSet (C:Set _)) {x y} (hx:x∈C) (hy:y∈C) :
    ∑ s:Fin n→Mode,finRow x s*finRow y s=if x=y then theta^n else 0 := dot_row hi hx hy
end SevenCycleFourier

namespace SevenCycleDual
open Finset ComplexConjugate SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

def mass {n : ℕ} (s : Block n) : ℝ := ∏ i,w (s i)
def tone {n : ℕ} (s x : Block n) : ℂ := ∏ i,ch (s i*x i)
def amplitude {n : ℕ} (C : Finset (Block n)) (s : Block n) : ℂ := ∑ x∈C,tone s x
end
end SevenCycleDual

namespace KernelBox
open Finset SevenCycleDual
open scoped BigOperators
noncomputable section

abbrev θ := SevenCycleFourier.theta
def β : ℝ := 1/(2*c)
theorem beta_pos : 0 < β := div_pos zero_lt_one (mul_pos (by norm_num) c_pos)

/-- One-letter kernel, as a sum of translated point masses. -/
def K (d : Letter) : ℝ :=
  (if d=0 then 1 else 0) + (if d=1 then β else 0) + (if d= -1 then β else 0)

def box {n} (x a : Block n) : ℝ := ∏ i, K (x i-a i)
def F {n} (D : Finset (Block n)) (a : Block n) : ℝ := ∑ x ∈ D, box x a
def avg {n} (f : Block n → ℝ) : ℝ := (∑ a, f a) / 7^n
def near (d : Letter) : Prop := d=0 ∨ d=1 ∨ d= -1

theorem K_nonneg (d : Letter) : 0 ≤ K d := by
  unfold K; split_ifs <;> linarith [beta_pos]

theorem K_pos (d : Letter) : 0 < K d ↔ near d := by
  unfold K near; split_ifs <;> simp_all <;> linarith [beta_pos]

theorem F_nonneg {n} (D : Finset (Block n)) (a : Block n) : 0 ≤ F D a :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => K_nonneg _

private lemma letter_sum (x : Letter) : ∑ a : Letter, K (x-a)=7/θ := by
  rw [show (∑ a : Letter, K (x-a)) = ∑ a : Letter, K a from (Equiv.subLeft x).sum_comp K]
  simp only [K, sum_add_distrib, sum_ite_eq', mem_univ, if_true, β]
  change 1 + 1/(2*c) + 1/(2*c) = 7 / (7*c/(1+c))
  field_simp [c_pos.ne', show 1+c≠0 by linarith [c_pos]]
  ring

theorem first_moment {n} (D : Finset (Block n)) : avg (F D)=D.card / θ^n := by
  unfold avg F box
  rw [sum_comm]
  have fiber (x : Block n) : (∑ a : Block n, ∏ i, K (x i-a i))=(7/θ)^n := by
    rw [←Fintype.prod_sum (fun i b => K (x i - b))]; simp [letter_sum, div_pow]
  simp_rw [fiber]
  simp [div_pow]
  field_simp [SevenCycleFourier.theta_pos.ne']

theorem moment_lower {n} (D : Finset (Block n)) (r : ℕ) :
    ((D.card:ℝ)/θ^n)^r ≤ avg (fun a => F D a ^ r) := by
  rw [← first_moment D]
  have hcard : Fintype.card (Block n)=7^n := by simp [Block, ZMod.card]
  have hw : ∑ _ : Block n, (1:ℝ)/7^n = 1 := by
    simp [hcard]
  have h := (convexOn_pow (𝕜:=ℝ) r).map_sum_le (t:=univ) (w:=fun _ : Block n => (1:ℝ)/7^n)
    (p:=F D) (fun _ _ => by positivity) hw (fun a _ => F_nonneg D a)
  simpa only [smul_eq_mul, ←mul_sum, one_div, ←div_eq_inv_mul, ←sum_div, avg] using h
private theorem point_eval (g : Letter → ℝ) :
    ∑ b : Letter, g b * K b = g 0 + β * g 1 + β * g (-1) := by
  simp [K,mul_add,mul_ite,sum_add_distrib,mul_comm]

/-- One-step autocorrelation before the common factor θ/7. -/
theorem letter_pair (x y : Letter) :
    ∑ a : Letter, K (x-a)*K (y-a) =
      if x-y=0 then 1+2*β^2 else if x-y=1 ∨ x-y= -1 then 2*β
      else if x-y=2 ∨ x-y= -2 then β^2 else 0 := by
  let d := x-y
  calc
    _ = ∑ a : Letter, K (d+(y-a))*K (y-a) := by
      apply sum_congr rfl; intro a _; congr 2; dsimp [d]; abel
    _ = ∑ b : Letter, K (d+b)*K b := (Equiv.subLeft y).sum_comp (fun b => K (d+b)*K b)
    _ = K d + β*K (d+1) + β*K (d+ -1) := by simpa using point_eval (fun b => K (d+b))
    _ = _ := by
      change _ = if d=0 then _ else if d=1 ∨ d= -1 then _ else if d=2 ∨ d= -2 then _ else _
      have cases7 : ∀ t : Letter, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t= -3 ∨ t= -2 ∨ t= -1 := by decide
      rcases cases7 d with h|h|h|h|h|h|h <;> rw [h] <;> simp +decide [K] <;> ring

end
end KernelBox


namespace KernelBox
open Finset SevenCycleDual ComplexConjugate SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

/-- Symmetric three-class letter kernel on distances zero, one and two. -/
def threeClass (a b d : ℝ) (x : Letter) : ℝ :=
  (if x=0 then a else 0) + (if x=1 then b else 0) + (if x= -1 then b else 0) +
  (if x=2 then d else 0) + (if x= -2 then d else 0)

def threeSymbol (a b d : ℝ) (r : Letter) : ℝ :=
  a + 2*b*(ch r).re + 2*d*(ch (2*r)).re

theorem threeSymbol_even (a b d : ℝ) (r : Letter) :
    threeSymbol a b d (-r) = threeSymbol a b d r := by simp [threeSymbol,ch_neg]

private theorem symbol_transform (a b d : ℝ) (r : Letter) :
    (∑ u : Letter, (threeClass a b d u:ℂ)*ch (r*u)) = (threeSymbol a b d r:ℂ) := by
  have sample (f : Letter → ℂ) : (∑ u : Letter, (threeClass a b d u:ℂ)*f u)=
      (a:ℂ)*f 0+b*f 1+b*f (-1)+d*f 2+d*f (-2) := by
    simp [threeClass,Complex.ofReal_add,apply_ite Complex.ofReal,add_mul,ite_mul,sum_add_distrib]
  rw [sample]
  simp only [mul_zero,AddChar.map_zero_eq_one,mul_one,mul_neg,ch_neg,mul_comm r (2:Letter)]
  have h1 := Complex.add_conj (ch r)
  have h2 := Complex.add_conj (ch (2*r))
  simp only [threeSymbol,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat] at *
  linear_combination (b:ℂ)*h1 + (d:ℂ)*h2

private theorem char_sum' (d : Letter) :
    ∑ r : Letter, ch (d*r) = if d=0 then (7:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 7 h)

private theorem synthesis (a b d : ℝ) (u : Letter) :
    (7:ℂ)*(threeClass a b d u:ℂ) = ∑ r : Letter, (threeSymbol a b d r:ℂ)*ch (r*u) := by
  have lift (r : Letter) : (threeSymbol a b d r:ℂ)*ch (r*u) =
      ∑ v : Letter, (threeClass a b d v:ℂ)*ch ((u-v)*r) := by
    rw [←threeSymbol_even a b d r,←symbol_transform a b d (-r),sum_mul]
    apply sum_congr rfl
    intro v _
    rw [mul_assoc,←AddChar.map_add_eq_mul]
    congr 2; ring
  simp_rw [lift]
  rw [sum_comm]
  simp_rw [←mul_sum,char_sum',sub_eq_zero]
  simp [mul_ite, mul_comm]

private theorem difference' {n} (x y s : Block n) :
    ∏ i,ch (s i*(x i-y i)) = tone s x * conj (tone s y) := by
  unfold tone
  rw [map_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,ch_neg]

theorem kernel_energy {n} (D : Finset (Block n)) (a b d : ℝ) :
    (7:ℝ)^n * (∑ x∈D, ∑ y∈D, ∏ i, threeClass a b d (x i-y i)) =
      ∑ s : Block n, (∏ i, threeSymbol a b d (s i))*Complex.normSq (amplitude D s) := by
  have expand' (x y : Block n) :
      (7:ℂ)^n * ∏ i, (threeClass a b d (x i-y i):ℂ) =
        ∑ s : Block n, (∏ i, (threeSymbol a b d (s i):ℂ))*(tone s x*conj (tone s y)) := by
    rw [←show (∏ _ : Fin n,(7:ℂ))=(7:ℂ)^n by simp,←prod_mul_distrib]
    simp_rw [synthesis,Fintype.prod_sum,prod_mul_distrib,difference']
  have h : (7:ℂ)^n*(∑ x∈D,∑ y∈D,∏ i,(threeClass a b d (x i-y i):ℂ)) =
      ∑ s : Block n, (∏ i,(threeSymbol a b d (s i):ℂ))*(amplitude D s*conj (amplitude D s)) := by
    simp_rw [mul_sum,expand']
    calc
      _ = ∑ x∈D,∑ s : Block n,∑ y∈D,
          (∏ i,(threeSymbol a b d (s i):ℂ))*(tone s x*conj (tone s y)) := by
        exact sum_congr rfl (fun x _ => sum_comm)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro s _
        simp only [amplitude,map_sum,sum_mul,mul_sum]
        exact sum_comm
  simp_rw [Complex.mul_conj] at h
  exact_mod_cast h

private theorem conf_diagonal {n} {D : Finset (Block n)}
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑D:Set (Block n))) (g s : ℝ)
    {x y : Block n} (hx : x∈D) (hy : y∈D) :
    (∏ i, threeClass g s 0 (x i-y i))=if x=y then g^n else 0 := by
  split_ifs with eq
  · subst y; simp +decide [threeClass]
  · have ex : ∃ i, ¬near (x i-y i) := by
      by_contra! hall
      apply ind hx hy eq
      refine ⟨eq,fun i => ?_⟩
      have bridge : ∀ u v : Fin 7, (u-v=0 ∨ u-v=1 ∨ u-v= -1) → u=v ∨ (cycleGraph 7).Adj u v := by
        decide +kernel
      exact bridge _ _ (hall i)
    obtain ⟨i,ne⟩ := ex
    apply prod_eq_zero (mem_univ i)
    simp only [near,not_or] at ne
    simp [threeClass,ne.1,ne.2.1,ne.2.2]

/-- Tensor Fourier majorant. Absolute values in the one-letter comparison permit
both signs of the tilted eigenvalues in tensor products of arbitrary length. -/
theorem majorant {n} (D : Finset (Block n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑D : Set (Block n)))
    (a b d g s : ℝ) (h : ∀ r : Letter, |threeSymbol a b d r| ≤ threeSymbol g s 0 r) :
    (∑ x∈D, ∑ y∈D, ∏ i, threeClass a b d (x i-y i)) ≤ (D.card:ℝ)*g^n := by
  have mode (u : Block n) : (∏ i, threeSymbol a b d (u i)) ≤ ∏ i, threeSymbol g s 0 (u i) := by
    apply (le_abs_self _).trans
    rw [abs_prod]
    exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (u i))
  have cmp := sum_le_sum (s:=univ) (fun u _ => mul_le_mul_of_nonneg_right (mode u) (Complex.normSq_nonneg (amplitude D u)))
  rw [←kernel_energy D a b d,←kernel_energy D g s 0] at cmp
  have diagonal : (∑ x∈D,∑ y∈D,∏ i, threeClass g s 0 (x i-y i)) = (D.card:ℝ)*g^n := by
    calc
      _ = ∑ x∈D,∑ y∈D, if x=y then g^n else 0 :=
        sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => conf_diagonal ind g s hx hy))
      _ = _ := by simp
  rw [diagonal] at cmp
  exact le_of_mul_le_mul_left cmp (by positivity)
end
end KernelBox


namespace KernelBox
open SevenCycleDual
noncomputable section

private def P (x : ℝ) := 8*x^3-4*x^2-4*x+1

theorem c_cubic : 8*c^3-4*c^2-4*c+1=0 := by
  let u := Real.pi/7
  have e : Real.cos (3*u) = -Real.cos (2*(2*u)) := by
    rw [show 3*u=Real.pi-2*(2*u) by dsimp [u]; ring,Real.cos_pi_sub]
  rw [Real.cos_three_mul,Real.cos_two_mul,Real.cos_two_mul] at e
  have r : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by dsimp [c,u] at *; linear_combination e
  exact (mul_eq_zero.mp r).resolve_left (by linarith [c_pos])

private theorem mono {x y : ℝ} (hx : 7/10≤x) (xy : x≤y) : P x≤P y := by
  have hy := hx.trans xy
  have factor : 0≤8*x^2+8*x*y+8*y^2-4*x-4*y-4 := by
    nlinarith [sq_nonneg (x-7/10),sq_nonneg (y-7/10),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have h := mul_nonneg (sub_nonneg.mpr xy) factor
  unfold P
  nlinarith only [h]

theorem c_interval : 90096886/100000000 < c ∧ c < 90096888/100000000 := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (x:=Real.pi/7) (y:=Real.pi/4)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_four] at hcos
  have root : P c=0 := c_cubic
  have lo : 7/10 ≤ c := by
    have sr : 7/10 ≤ Real.sqrt 2 / 2 := by
      nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    exact sr.trans hcos
  constructor
  · by_contra! bad
    have h := mono lo bad
    norm_num [root,P] at h
    linarith [c_cubic]
  · by_contra! bad
    have h := mono (by norm_num : (7/10:ℝ)≤90096888/100000000) bad
    norm_num [root,P] at h
    linarith [c_cubic]

theorem beta_interval : 5549581/10000000 < β ∧ β < 5549582/10000000 := by
  have pos : 0<2*c := by linarith [c_pos]
  rw [β,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor <;> linarith [c_interval.1,c_interval.2]

end
end KernelBox


namespace KernelBox
open Finset SevenCycleDual SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

def W₂ {n} (x y : Block n) : ℝ := θ^n * avg (fun a => box x a * box y a)
theorem pair_factor {n} (x y : Block n) :
    W₂ x y = (θ/7)^n * ∏ i, ∑ a : Letter, K (x i-a)*K (y i-a) := by
  unfold W₂ avg box
  simp_rw [←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i a => K (x i-a)*K (y i-a)),div_pow]
  ring

theorem pair_nonneg {n} (x y : Block n) : 0 ≤ W₂ x y := by
  rw [pair_factor]
  apply mul_nonneg (pow_nonneg (div_nonneg SevenCycleFourier.theta_pos.le (by norm_num)) _)
  exact prod_nonneg (fun _ _ => sum_nonneg (fun _ _ => mul_nonneg (K_nonneg _) (K_nonneg _)))
end
end KernelBox

namespace KernelStripEstimate
open Finset
noncomputable section

def gain : ℝ := 83/405000
private def f (x : ℝ) := Real.log (1+x/25)-x/25+x^2/1200
private def slope (x : ℝ) := x*((1:ℝ)/600-1/(25*(25+x)))

private theorem slope_ok {x : ℝ} (hx : -1 ≤ x) : HasDerivAt f (slope x) x := by
  have arg : HasDerivAt (fun y : ℝ => 1+y/25) (1/25) x := by
    exact ((hasDerivAt_id x).div_const 25).const_add 1
  have nz : (1:ℝ)+x/25 ≠ 0 := by linarith
  have deriv := ((arg.log nz).sub ((hasDerivAt_id x).div_const 25)).add
    (((hasDerivAt_id x).pow 2).div_const 1200)
  change HasDerivAt f ((1/25)/(1+x/25)-1/25+(2*x^1*1)/1200) x at deriv
  have eq : slope x = (1/25)/(1+x/25)-1/25+(2*x^1*1)/1200 := by
    unfold slope
    have hx' : 25+x ≠ 0 := by linarith
    field_simp
    ring
  rw [eq]
  exact deriv

theorem letter_log {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1) :
    x/25 - x^2/1200 ≤ Real.log (1+x/25) := by
  have factor (y : ℝ) (h : -1 ≤ y) : 0 ≤ 1/600 - 1/(25*(25+y)) := by
    have pos : 0 < 25*(25+y) := by linarith
    rw [sub_nonneg,div_le_iff₀ pos]
    linarith
  have fzero : f 0=0 := by norm_num [f]
  have label : 0 ≤ f x := by
    by_cases hx : 0 ≤ x
    · have m : MonotoneOn f (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy => (slope_ok (by linarith [hy.1] : -1≤y)).continuousAt.continuousWithinAt)
        (fun y hy => (slope_ok (by have i : y ∈ Set.Icc (0:ℝ) 1 := interior_subset hy; linarith [i.1] : -1≤y)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have h : y ∈ Set.Icc (0:ℝ) 1 := interior_subset hy
          rw [(slope_ok (by linarith [h.1] : -1≤y)).deriv]
          exact mul_nonneg h.1 (factor y (by linarith [h.1])))
      simpa [fzero] using m (show 0 ∈ Set.Icc (0:ℝ) 1 by norm_num) ⟨hx,hi⟩ hx
    · have m : AntitoneOn f (Set.Icc (-1) 0) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y hy => (slope_ok hy.1).continuousAt.continuousWithinAt)
        (fun y hy => (slope_ok (show y ∈ Set.Icc (-1:ℝ) 0 from interior_subset hy).1).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have h : y ∈ Set.Icc (-1:ℝ) 0 := interior_subset hy
          rw [(slope_ok h.1).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg h.2 (factor y h.1))
      simpa [fzero] using m (show x ∈ Set.Icc (-1:ℝ) 0 from ⟨lo,le_of_not_ge hx⟩)
        (show 0 ∈ Set.Icc (-1:ℝ) 0 by norm_num) (le_of_not_ge hx)
  unfold f at label
  linarith

theorem product_gain {n : ℕ} (h : Fin n → ℝ) {d e : ℝ}
    (h₁ : ∀ i, -1 ≤ h i ∧ h i ≤ 1) (bounds : ∀ i, -d ≤ h i ∧ h i ≤ e)
    (de : d*e ≤ 7/25) (width : e-d ≤ 2/3)
    (tail : (n:ℝ)/90 ≤ ∑ i,h i) :
    (1+gain)^n ≤ ∏ i, (1+h i/25) := by
  have scalar (i : Fin n) : (1/25-(e-d)/1200)*h i-d*e/1200 ≤ Real.log (1+h i/25) := by
    have b := bounds i
    have sq := mul_nonneg (show 0≤h i+d by linarith) (show 0≤e-h i by linarith)
    have l := letter_log (h₁ i).1 (h₁ i).2
    nlinarith
  have sumL := sum_le_sum (s:=univ) fun i _ => scalar i
  rw [sum_sub_distrib,←mul_sum] at sumL
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumL
  have coeff : (1:ℝ)/25-(2/3)/1200 ≤ 1/25-(e-d)/1200 := by linarith
  have st := mul_le_mul_of_nonneg_right coeff (show 0≤ ∑ i,h i by linarith [Nat.cast_nonneg n (α:=ℝ)])
  have st' := mul_le_mul_of_nonneg_left tail (show 0≤(1:ℝ)/25-(2/3)/1200 by norm_num)
  have cut := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right de (by norm_num : (0:ℝ)≤1200)) (Nat.cast_nonneg n (α:=ℝ))
  have sumgain : (n:ℝ)*gain ≤ ∑ i, Real.log (1+h i/25) := by
    unfold gain; linarith only [sumL,st,st',cut]
  have eg : 1+gain ≤ Real.exp gain := by linarith [Real.add_one_le_exp gain]
  have p := pow_le_pow_left₀ (show 0≤1+gain by norm_num [gain]) eg n
  rw [←Real.exp_nat_mul] at p
  refine p.trans ((Real.exp_le_exp.mpr sumgain).trans_eq ?_)
  rw [Real.exp_sum]
  apply prod_congr rfl
  intro i _
  exact Real.exp_log (by linarith [(h₁ i).1])

/-- A multiplicative tilted mass budget bounds an entire one-sided strip tail. -/
theorem tail_mass {V : Type*} {n : ℕ} (S : Finset V) (w : V → ℝ) (h : V → Fin n → ℝ)
    {d e U : ℝ} (wn : ∀ y ∈ S, 0≤w y) (h₁ : ∀ y i, -1 ≤ h y i ∧ h y i ≤ 1)
    (bounds : ∀ y i, -d ≤ h y i ∧ h y i ≤ e) (de : d*e ≤ 7/25) (width : e-d ≤ 2/3)
    (budget : ∑ y ∈ S, w y*∏ i,(1+h y i/25) ≤ U) :
    (∑ y ∈ S.filter (fun y => (n:ℝ)/90 ≤ ∑ i,h y i), w y) * (1+gain)^n ≤ U := by
  classical
  let T := S.filter (fun y => (n:ℝ)/90 ≤ ∑ i,h y i)
  calc
    _ = ∑ y ∈ T, w y*(1+gain)^n := Finset.sum_mul ..
    _ ≤ ∑ y ∈ T,w y*∏ i,(1+h y i/25) := sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (product_gain (h y) (h₁ y) (bounds y) de width (mem_filter.mp hy).2)
        (wn y (mem_filter.mp hy).1)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y hy _ =>
      mul_nonneg (wn y hy) (prod_nonneg fun i _ => by linarith [(h₁ y i).1])).trans budget

end
end KernelStripEstimate


namespace KernelAffineStrip
open Finset KernelBox KernelStripEstimate SevenCycleDual SimpleGraph OMA.S_itp_shannon_capacity_c7 ComplexConjugate
open scoped BigOperators
noncomputable section

def A : ℝ := (2*β-1)/(1+2*β)
def B : ℝ := (1-2*β^2)/(1+2*β^2)
private def v₀ : ℝ := (1+2*β^2)/(1+2*β)
private def v₁ : ℝ := 2*β/(1+2*β)
private def v₂ : ℝ := β^2/(1+2*β)
def score (u : Letter) : ℝ := if u=0 then -A-B else if u=2 ∨ u= -2 then 1-A else -A
def W (u : Letter) := threeClass v₀ v₁ v₂ u
def total {n} (x y : Block n) := ∑ i,score (x i-y i)

theorem counts {n} (x y : Block n) :
    total x y = ((univ.filter fun i => x i-y i=2 ∨ x i-y i= -2).card:ℝ) -
      A*n - B*((univ.filter fun i => x i=y i).card:ℝ) := by
  have localScore (u : Letter) : score u =
      (if u=2 ∨ u= -2 then 1 else 0)-A-(if u=0 then B else 0) := by
    by_cases z : u=0
    · subst u; norm_num [score,show (0:Letter)≠2 by decide,show (0:Letter)≠ -2 by decide]
    · by_cases p : u=2 ∨ u= -2 <;> simp [score,z,p]
  simp only [total,localScore,sum_sub_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_eq_zero]
  rw [←sum_filter,sum_const,nsmul_eq_mul]; ring

theorem constants : 51/1000 ≤ A ∧ A ≤ 53/1000 ∧ 236/1000 ≤ B ∧ B ≤ 240/1000 := by
  obtain ⟨lo,hi⟩ := KernelBox.beta_interval
  have sqlo : (5549581/10000000:ℝ)^2 ≤ β^2 := pow_le_pow_left₀ (by norm_num) lo.le _
  have sqhi : β^2 ≤ (5549582/10000000:ℝ)^2 := pow_le_pow_left₀ beta_pos.le hi.le _
  have l : 0<1+2*β := by linarith [beta_pos]
  have s : 0<1+2*β^2 := by positivity
  unfold A B
  constructor
  · rw [le_div_iff₀ l]; linarith only [lo]
  constructor
  · rw [div_le_iff₀ l]; linarith only [hi]
  constructor
  · rw [le_div_iff₀ s]; linarith only [sqhi]
  · rw [div_le_iff₀ s]; linarith only [sqlo]

private theorem coord (r : Letter) : (ch (2*r)).re = 2*(ch r).re^2-1 := by
  have unit : ch r*conj (ch r)=1 := by rw [←ch_neg,←AddChar.map_add_eq_mul]; simp
  have e := congrArg Complex.re unit
  rw [two_mul,AddChar.map_add_eq_mul,Complex.mul_re]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re] at e
  nlinarith

private theorem kernel_nn (r : Letter) : 0 ≤ 1+2*β*(ch r).re := by
  have w' := w_nonneg r
  unfold w at w'
  have pos : 0<1+c := by linarith [c_pos]
  have nonneg : 0 ≤ c+(ch r).re := by simpa only [zero_mul] using (le_div_iff₀ pos).mp w'
  have id : 1+2*β*(ch r).re=(c+(ch r).re)/c := by unfold β; field_simp [c_pos.ne']
  rw [id]; exact div_nonneg nonneg c_pos.le

private theorem symbol_convolution (h : ℝ) (hh : 0≤h ∧ h≤1/2) (r : Letter) :
    |threeSymbol (1-2*h+2*β*h) (h+β*(1-2*h)) (β*h) r| ≤ threeSymbol 1 β 0 r := by
  have br : -1≤(ch r).re ∧ (ch r).re≤1 := by rw [ch_re]; exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have m : |1-2*h+2*h*(ch r).re| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr br.2),mul_nonneg hh.1 (show 0≤(ch r).re+1 by linarith)]
  have eq : threeSymbol (1-2*h+2*β*h) (h+β*(1-2*h)) (β*h) r =
      (1+2*β*(ch r).re)*(1-2*h+2*h*(ch r).re) := by unfold threeSymbol; rw [coord]; ring
  rw [eq,abs_mul,abs_of_nonneg (kernel_nn r)]
  simpa [threeSymbol] using mul_le_mul_of_nonneg_left m (kernel_nn r)

private theorem factorization (u : Letter) (t : ℝ) :
    W u*(1+t*score u) =
      threeClass (v₀*(1+t*(-A-B))) (v₁*(1+t*(-A))) (v₂*(1+t*(1-A))) u := by
  have cases : ∀ z : Letter, z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 := by decide
  rcases cases u with h|h|h|h|h|h|h <;> subst u <;> simp +decide [W,score,threeClass]

private theorem tilt_budget {n} (D : Finset (Block n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑D : Set (Block n))) {t : ℝ}
    (lo : -1/25≤t) (hi : t≤1/25) :
    (∑ x ∈ D, ∑ y ∈ D, (∏ i, W (x i-y i))*(∏ i, (1+t*score (x i-y i)))) ≤ (D.card:ℝ) := by
  let h := (β/(1+2*β))*(1+t*(1-A))
  have b := constants
  have dt : 0≤1-A ∧ 1-A≤1 := by constructor <;> linarith [b.1,b.2.1]
  have tlo : -1/25 ≤ t*(1-A) := by nlinarith [mul_le_mul_of_nonneg_right lo dt.1]
  have thi : t*(1-A) ≤ 1/25 := by nlinarith [mul_le_mul_of_nonneg_right hi dt.1]
  have den : 0 < 1+2*β := by linarith [beta_pos]
  have hb₁ : β/(1+2*β) ≤ 1/3 := by rw [div_le_iff₀ den]; linarith [beta_interval.2]
  have hh : 0≤h ∧ h≤1/2 := by
    constructor
    · exact mul_nonneg (div_nonneg beta_pos.le den.le) (by linarith)
    · have p := mul_le_mul_of_nonneg_right hb₁ (show 0≤1+t*(1-A) by linarith)
      dsimp [h]; linarith
  have div2 : 1+2*β^2 ≠ 0 := by positivity
  have eq₀ : v₀*(1+t*(-A-B))=1-2*h+2*β*h := by unfold h v₀ A B; field_simp [den.ne',div2]; ring
  have eq₁ : v₁*(1+t*(-A))=h+β*(1-2*h) := by unfold h v₁ A; field_simp [den.ne']; ring
  have eq₂ : v₂*(1+t*(1-A))=β*h := by unfold h v₂ A; field_simp [den.ne']
  simp_rw [←prod_mul_distrib,factorization,eq₀,eq₁,eq₂]
  simpa only [one_pow,mul_one] using majorant D ind _ _ _ 1 β (symbol_convolution h hh)

theorem pair_weight {n} (x y : Block n) : (∏ i,W (x i-y i)) = W₂ x y := by
  have d : (θ/7) = 1/(1+2*β) := by
    have denom : 1+2*β=(1+c)/c := by unfold β; field_simp [c_pos.ne']; ring
    rw [denom,one_div_div]
    change (7*c/(1+c))/7 = c/(1+c)
    ring
  have scale : (1/(1+2*β))^n = ∏ _ : Fin n, 1/(1+2*β) := by simp
  rw [pair_factor,d,scale,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [letter_pair]
  unfold W threeClass v₀ v₁ v₂
  have cases : ∀ z : Letter, z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 := by decide
  rcases cases (x i-y i) with e|e|e|e|e|e|e <;> rw [e] <;> simp +decide <;> ring

/-- Each one-sided tail, including the boundary at width 1/90, costs at most
|D| times (405000/405083)^n in the normalized two-step convolution. -/
theorem strip_tail {n} (D : Finset (Block n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑D : Set (Block n))) (side : Bool) :
    (∑ z ∈ (D ×ˢ D).filter (fun z => (n:ℝ)/90 ≤ if side then total z.1 z.2 else -total z.1 z.2),
      W₂ z.1 z.2) * (1+gain)^n ≤ D.card := by
  let sign : ℝ := if side then 1 else -1
  let h := fun (z : Block n × Block n) i => sign*score (z.1 i-z.2 i)
  let d := if side then A+B else 1-A
  let e := if side then 1-A else A+B
  obtain ⟨al,ah,bl,bh⟩ := constants
  have bounds (z i) : -d ≤ h z i ∧ h z i ≤ e := by
    unfold h score sign d e
    cases side <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> constructor <;> linarith
  have de : d*e ≤ 7/25 := by
    have p := mul_le_mul (show A+B≤293/1000 by linarith) (show 1-A≤949/1000 by linarith)
      (show 0≤1-A by linarith) (show (0:ℝ)≤293/1000 by norm_num)
    cases side <;> dsimp [d,e] <;> nlinarith
  have width : e-d ≤ 2/3 := by cases side <;> dsimp [d,e] <;> linarith
  have range (z i) : -1 ≤ h z i ∧ h z i ≤ 1 := by
    have b := bounds z i
    cases side <;> dsimp [d,e] at b <;> constructor <;> linarith [b.1,b.2]
  have tz : -1/25 ≤ sign/25 ∧ sign/25 ≤ 1/25 := by cases side <;> norm_num [sign]
  have bud := tilt_budget D ind tz.1 tz.2
  have eq (z : Block n × Block n) : ∀ i, 1+h z i/25 = 1+(sign/25)*score (z.1 i-z.2 i) :=
    fun i => by dsimp [h]; ring
  have main := tail_mass (D ×ˢ D) (fun z => W₂ z.1 z.2) h (fun z _ => pair_nonneg _ _)
    range bounds de width (U:=(D.card:ℝ)) (by rw [sum_product]; simp_rw [eq]; simp_rw [pair_weight] at bud; exact bud)
  cases side <;> simpa only [h,sign,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sum_neg_distrib,total] using main

end
end KernelAffineStrip


namespace KernelBoxCliques
open Finset Classical
noncomputable section

/-- A weighted bad-pair probability q gives a mutually good subcode of size
at least 1/(4q). Bad pairs include repetition and are symmetric. -/
theorem weighted_packing {V : Type*} [DecidableEq V] (S : Finset V) (w : V → ℝ)
    (bad : V → V → Prop) [DecidableRel bad] (refl : ∀ x, bad x x)
    (sym : ∀ x y, bad x y → bad y x) {q : ℝ} (hq : 0 < q)
    (wn : ∀ x ∈ S, 0≤w x) (one : ∑ x ∈ S,w x=1)
    (joint : ∑ x ∈ S, w x * ∑ y ∈ S.filter (bad x), w y ≤ q) :
    ∃ T ⊆ S, 1 ≤ 4*q*T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x≠y → ¬bad x y := by
  let deg := fun x => ∑ y ∈ S.filter (bad x), w y
  let L := S.filter fun x => deg x ≤ 2*q
  let H := S \ L
  have subL : L ⊆ S := filter_subset _ _
  have subH : H ⊆ S := sdiff_subset
  have deg_nn (x) : 0≤deg x := sum_nonneg fun y hy => wn y (mem_filter.mp hy).1
  have hi : (2*q)*(∑ x ∈ H,w x) ≤ q := calc
    _ = ∑ x ∈ H,w x*(2*q) := by rw [mul_comm,sum_mul]
    _ ≤ ∑ x ∈ H,w x*deg x := sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (by
        by_contra! h
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨subH hx,h.le⟩)) (wn x (subH hx))
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg subH (fun x hx _ => mul_nonneg (wn x hx) (deg_nn x))).trans joint
  have light : (1:ℝ)/2 ≤ ∑ x ∈ L,w x := by
    have part := Finset.sum_sdiff subL (f:=w)
    change (∑ x ∈ H,w x)+(∑ x ∈ L,w x)=_ at part
    rw [one] at part
    by_contra! h
    have : 1/2 < ∑ x ∈ H,w x := by linarith
    nlinarith [mul_lt_mul_of_pos_left this hq]
  let good (T : Finset V) := ∀ x ∈ T, ∀ y ∈ T, x≠y → ¬bad x y
  let C := L.powerset.filter good
  have ne : C.Nonempty := ⟨∅,by simp [C,good]⟩
  obtain ⟨T,hT,maximal⟩ := C.exists_max_image card ne
  have subT := mem_powerset.mp (mem_filter.mp hT).1
  have ok : good T := (mem_filter.mp hT).2
  have cover (y) (hy : y ∈ L) : ∃ x ∈ T, bad x y := by
    by_contra! no
    have out : y ∉ T := fun iy => no y iy (refl y)
    have g : good (insert y T) := by
      intro u hu v hv diff
      rcases mem_insert.mp hu with uy | hU
      · rcases mem_insert.mp hv with vy | hV
        · exact (diff (uy.trans vy.symm)).elim
        · rw [uy]; exact fun b => no v hV (sym _ _ b)
      · rcases mem_insert.mp hv with vy | hV
        · rw [vy]; exact no u hU
        · exact ok u hU v hV diff
    have more := maximal (insert y T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy subT),g⟩)
    rw [card_insert_of_notMem out] at more
    omega
  have low : ∑ y ∈ L,w y ≤ ∑ x ∈ T,deg x := calc
    _ ≤ ∑ y ∈ L, ∑ x ∈ T, if bad x y then w y else 0 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,hxy⟩ := cover y hy
      have nz (u) (_ : u ∈ T) : 0 ≤ if bad u y then w y else 0 := by split_ifs <;> simp_all [wn y (subL hy)]
      simpa [hxy] using single_le_sum nz hx
    _ = ∑ x ∈ T, ∑ y ∈ L.filter (bad x),w y := by rw [sum_comm]; simp_rw [sum_filter]
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ subL)
      (fun y hy _ => wn y (mem_filter.mp hy).1)
  have cap := sum_le_sum (s:=T) fun x hx => (mem_filter.mp (subT hx)).2
  simp only [sum_const,nsmul_eq_mul] at cap
  exact ⟨T,subT.trans subL,by nlinarith [light.trans (low.trans cap)],ok⟩

/-- The center distribution weighted by squared kernel load selects a rich
center of low conditional bad-pair probability, even when the mean decays. -/
theorem choose_center {A : Type*} [Fintype A] [Nonempty A] (F B : A → ℝ)
    (hn : ∀ a, 0≤F a) (bn : ∀ a, 0≤B a) {μ r : ℝ} (hm : 0<μ) (hr : 0<r)
    (mean : ∑ a,F a = Fintype.card A * μ) (square : Fintype.card A * μ^2 ≤ ∑ a,F a^2)
    (bad_total : ∑ a,B a ≤ Fintype.card A * μ * r) :
    ∃ a, μ/2 ≤ F a ∧ B a * μ ≤ 2*r*(F a)^2 := by
  by_contra! none
  let cost (a : A) := r*μ*F a+μ*B a
  have nonzero : ∃ a, 0<F a := by
    by_contra! h
    have allzero : ∀ a,F a=0 := fun a => le_antisymm (h a) (hn a)
    have vanish : (∑ a,F a)=0 := by simp [allzero]
    have pos : 0 < (Fintype.card A:ℝ)*μ := by positivity
    linarith only [mean,vanish,pos]
  have le (a) : 2*r*(F a)^2 ≤ cost a := by
    by_cases h : μ/2 ≤ F a
    · have w := none a h
      dsimp [cost]; nlinarith [mul_nonneg (mul_pos hr hm).le (hn a)]
    · have w := mul_le_mul_of_nonneg_right (le_of_not_ge h) (hn a)
      have v := mul_le_mul_of_nonneg_left w hr.le
      dsimp [cost]; nlinarith [mul_nonneg hm.le (bn a)]
  have strict (a) (pos : 0<F a) : 2*r*(F a)^2 < cost a := by
    by_cases h : μ/2 ≤ F a
    · have w := none a h
      dsimp [cost]; nlinarith [mul_nonneg (mul_pos hr hm).le pos.le]
    · have w := mul_lt_mul_of_pos_right (lt_of_not_ge h) pos
      have v := mul_lt_mul_of_pos_left w hr
      dsimp [cost]; nlinarith [mul_nonneg hm.le (bn a)]
  obtain ⟨a,ha⟩ := nonzero
  have contradiction := sum_lt_sum (s:=univ) (fun i _ => le i) ⟨a,mem_univ a,strict a ha⟩
  simp only [cost,sum_add_distrib,←mul_sum,mean] at contradiction
  have u := mul_le_mul_of_nonneg_left square (show 0≤2*r by linarith)
  have v := mul_le_mul_of_nonneg_left bad_total hm.le
  nlinarith only [contradiction,u,v]

end
end KernelBoxCliques


namespace KernelBoxStrip
open Finset KernelBox KernelAffineStrip KernelStripEstimate SevenCycleDual SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators
noncomputable section

def bad {n} (x y : Block n) := (n:ℝ)/90 ≤ |total x y|
private theorem self_bad {n} (x : Block n) : bad x x := by
  unfold bad total
  simp only [sub_self,score,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  obtain ⟨al,_,bl,_⟩ := constants
  have : 0 ≤ (n:ℝ):= Nat.cast_nonneg _
  rw [abs_of_nonpos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos this (show -A-B≤0 by linarith)])]
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/90 ≤ A+B by linarith) this]

private theorem sym_bad {n} (x y : Block n) : bad x y → bad y x := by
  have even (z : Letter) : score (-z)=score z := by
    have h1 : ∀ w : Letter, -w = 0 ↔ w = 0 := by decide
    have h2 : ∀ w : Letter, (-w = 2 ∨ -w = -2) ↔ (w = 2 ∨ w = -2) := by decide
    simp only [score, h1, h2]
  have eq : total y x=total x y := sum_congr rfl fun i _ => by rw [←neg_sub,even]
  simp [bad,eq]

private theorem bad_budget {n} (D : Finset (Block n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑D : Set (Block n))) :
    ∑ z ∈ (D ×ˢ D).filter (fun z => bad z.1 z.2), W₂ z.1 z.2 ≤
      (D.card:ℝ) * (2/(1+gain)^n) := by
  let sums := fun (b : Bool) => ∑ z ∈ (D ×ˢ D).filter
    (fun z => (n:ℝ)/90 ≤ if b then total z.1 z.2 else -total z.1 z.2), W₂ z.1 z.2
  have each (b : Bool) : sums b ≤ (D.card:ℝ)/(1+gain)^n :=
    (le_div_iff₀ (pow_pos (by norm_num [gain]) n)).mpr (strip_tail D ind b)
  have cover : ∑ z ∈ (D ×ˢ D).filter (fun z => bad z.1 z.2), W₂ z.1 z.2 ≤ sums true+sums false := by
    dsimp [sums]
    simp only [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro z _
    simp only [bad,le_abs]
    split_ifs <;> first | linarith [pair_nonneg z.1 z.2] | aesop
  exact cover.trans ((add_le_add (each true) (each false)).trans_eq (by ring))

private def badLoad {n} (D : Finset (Block n)) (a : Block n) :=
  ∑ z ∈ (D ×ˢ D).filter (fun z => bad z.1 z.2), box z.1 a*box z.2 a

private theorem nnBox {n} (x a : Block n) : 0 ≤ box x a := prod_nonneg fun _ _ => K_nonneg _

/-- An actual common unit box contains a mutually strip-compatible subcode.
The gain is exponential even at the Wave 15A rich-fiber base. -/
theorem common_box_subcode {n} (D : Finset (Block n)) (ne : D.Nonempty)
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑D : Set (Block n))) :
    ∃ a : Block n, ∃ T ⊆ D, (D.card:ℝ)/(2*θ^n) ≤ F D a ∧
      (D.card:ℝ)/θ^n*(1+gain)^n ≤ 16*T.card ∧
      (∀ x ∈ T, 0 < box x a) ∧ ∀ x ∈ T, ∀ y ∈ T, x≠y → |total x y| < (n:ℝ)/90 := by
  let μ : ℝ := D.card / θ^n
  let r : ℝ := 2/(1+gain)^n
  have hm : 0<μ := div_pos (by exact_mod_cast card_pos.mpr ne) (pow_pos SevenCycleFourier.theta_pos _)
  have hr : 0<r := div_pos (by norm_num) (pow_pos (by norm_num [gain]) _)
  have count : Fintype.card (Block n)=7^n := by simp [Block,ZMod.card]
  have M := first_moment D
  have Q := moment_lower D 2
  unfold avg at M Q
  have ambient : 0<(7:ℝ)^n := by positivity
  have mean : ∑ a,F D a = Fintype.card (Block n)*μ := by
    rw [count,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    exact (div_eq_iff ambient.ne').mp M
  have square : Fintype.card (Block n)*μ^2 ≤ ∑ a,F D a^2 := by
    rw [count,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    exact (le_div_iff₀ ambient).mp Q
  have bnn (a : Block n) : 0≤badLoad D a := sum_nonneg fun z _ => mul_nonneg (nnBox _ _) (nnBox _ _)
  have bad_sum : ∑ a,badLoad D a ≤ Fintype.card (Block n)*μ*r := by
    have w (x y : Block n) : ∑ a,box x a*box y a = (7:ℝ)^n/θ^n*W₂ x y := by
      unfold W₂ avg
      field_simp [SevenCycleFourier.theta_pos.ne']
    unfold badLoad
    rw [sum_comm]
    simp_rw [w,←mul_sum]
    rw [count,Nat.cast_pow,Nat.cast_ofNat]
    have e := mul_le_mul_of_nonneg_left (bad_budget D ind)
      (show 0≤(7:ℝ)^n/θ^n by positivity [SevenCycleFourier.theta_pos])
    exact e.trans_eq (by unfold μ r; ring)
  obtain ⟨a,hot,ratio⟩ := KernelBoxCliques.choose_center (F D) (badLoad D) (F_nonneg D) bnn hm hr mean square bad_sum
  let S := D.filter fun x => 0<box x a
  have subS : S ⊆ D := filter_subset _ _
  let w := fun x => box x a / F D a
  have pos : 0 < F D a := by linarith
  have wnn (x) : 0 ≤ w x := div_nonneg (nnBox _ _) pos.le
  have all : ∑ x ∈ S,box x a = F D a := by
    apply sum_subset subS
    intro x hx hx'
    have non := fun h => hx' (mem_filter.mpr ⟨hx,h⟩)
    exact le_antisymm (le_of_not_gt non) (nnBox _ _)
  have one : ∑ x ∈ S,w x=1 := by simp only [w,←sum_div,all,div_self pos.ne']
  let q := 2*r/μ
  have qu : 0<q := div_pos (by linarith) hm
  have both : ∑ x ∈ S, w x*∑ y ∈ S.filter (bad x),w y ≤ q := by
    have inside : (S ×ˢ S).filter (fun z => bad z.1 z.2) ⊆
        (D ×ˢ D).filter (fun z => bad z.1 z.2) :=
      filter_subset_filter _ (product_subset_product subS subS)
    have eq : ∑ x ∈ S,w x*∑ y ∈ S.filter (bad x),w y =
        ∑ z ∈ (S ×ˢ S).filter (fun z => bad z.1 z.2),w z.1*w z.2 := by
      simp only [sum_filter,sum_product,mul_sum,mul_ite,mul_zero]
    rw [eq]
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun z => w z.1*w z.2) inside
      (fun z _ _ => mul_nonneg (wnn _) (wnn _))
    refine le.trans ?_
    simp only [w,div_mul_div_comm,←sum_div,←pow_two]
    change badLoad D a / F D a^2 ≤ 2*r/μ
    exact (div_le_div_iff₀ (sq_pos_of_pos pos) hm).mpr ratio
  obtain ⟨T,subT,sz,good⟩ := KernelBoxCliques.weighted_packing S w bad self_bad sym_bad qu
    (fun x _ => wnn x) one both
  have cardgoal : μ*(1+gain)^n ≤ 16*T.card := by
    dsimp [q,r] at sz
    have ep : 0<(1+gain)^n := pow_pos (by norm_num [gain]) _
    field_simp [hm.ne',ep.ne'] at sz
    nlinarith
  refine ⟨a,T,subT.trans subS,?_,cardgoal,fun x hx => (mem_filter.mp (subT hx)).2,?_⟩
  · exact (show (D.card:ℝ)/(2*θ^n)=μ/2 by unfold μ; ring) ▸ hot
  · intro x hx y hy diff
    exact lt_of_not_ge (good x hx y hy diff)

end
end KernelBoxStrip


namespace Wave16Witness
open Finset Classical SimpleGraph OMA.S_itp_shannon_capacity_c7
open OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

abbrev Word (n : ℕ) := Fin n → Fin 7

/-- With offset mass t on each side, the center equals the root with mass 1−2t. -/
noncomputable def step (t : ℝ) (x a : Fin 7) : ℝ :=
  (if a=x then 1-2*t else 0) + (if a=x+1 then t else 0) + (if a=x-1 then t else 0)

/-- The normalized product weight of a unit-box center seen from a root. -/
noncomputable def kernel {n} (t : Fin n → ℝ) (x a : Word n) : ℝ :=
  ∏ i, step (t i) (x i) (a i)

noncomputable def load {n} (t : Fin n → ℝ) (E : Finset (Word n)) (a : Word n) : ℝ :=
  ∑ x ∈ E, kernel t x a
/-- Both fixed kernels meet the internal half-mass bound at every retained root
in every allowed frozen fiber. -/
def Rooted {n} (D : Finset (Word n)) : Prop :=
  let t := fun (b : Bool) (_ : Fin n) =>
    if b then 1/(2*(1+Real.cos (Real.pi/7))) else (1/3:ℝ)
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/100000 →
    let S := D.filter fun y => ∀ i ∈ F, x i=y i
    ∀ b : Bool, 1 ≤ 2*∑ a : Word n,
      if (3317/1000:ℝ)^n/(8*7^n) ≤ load (t b) S a then kernel (t b) x a else 0
end Wave16Witness

namespace Wave16RootedMoments
open Finset Classical OMA.S_itp_shannon_capacity_c7 Wave16Witness
open scoped BigOperators

/-- A half-mass superlevel bound supplies all rooted convolution moments. -/
theorem moment {A : Type*} [Fintype A] (w g : A → ℝ) (hw : ∀ a, 0≤w a)
    (hg : ∀ a, 0≤g a) {q : ℝ} (hq : 0≤q)
    (half : 1≤2*∑ a, if q≤g a then w a else 0) (r : ℕ) :
    q^r/2 ≤ ∑ a, w a*(g a)^r := by
  classical
  have lower : (1/2:ℝ) ≤ ∑ a, if q≤g a then w a else 0 := by linarith
  calc
    q^r/2 = (q^r)*(1/2) := by ring
    _ ≤ (q^r)*∑ a, if q≤g a then w a else 0 :=
      mul_le_mul_of_nonneg_left lower (pow_nonneg hq _)
    _ ≤ ∑ a, w a*(g a)^r := by
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      split_ifs with h
      · rw [mul_comm (q^r)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h _) (hw a)
      · simp [mul_nonneg (hw a) (pow_nonneg (hg a) _)]

noncomputable def β : ℝ := 1/(2*Real.cos (Real.pi/7))
noncomputable def coeff (b : Bool) : ℝ := if b then β else 1
noncomputable def rawStep (c : ℝ) (x a : Fin 7) : ℝ :=
  (if a=x then 1 else 0) + (if a=x+1 then c else 0) + (if a=x-1 then c else 0)
noncomputable def raw {n} (c : ℝ) (x a : Word n) : ℝ :=
  ∏ i, rawStep c (x i) (a i)
noncomputable def F {n} (c : ℝ) (S : Finset (Word n)) (a : Word n) : ℝ :=
  ∑ y∈S, raw c y a
noncomputable def convolve {n} (c : ℝ) (x y : Word n) : ℝ :=
  ∑ a : Word n, raw c x a / (1+2*c)^n * raw c y a
noncomputable def volume (c : ℝ) (n : ℕ) : ℝ :=
  (3317/1000:ℝ)^n*(1+2*c)^n/(8*7^n)

private theorem cos_pos : 0 < Real.cos (Real.pi/7) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

private theorem coeff_pos (b : Bool) : 0 < coeff b := by
  cases b <;> simp [coeff,β,cos_pos]

private theorem tilt_eq (b : Bool) :
    (if b then 1/(2*(1+Real.cos (Real.pi/7))) else (1/3:ℝ)) = coeff b/(1+2*coeff b) := by
  cases b
  · norm_num [coeff]
  · have alg (u : ℝ) (hu : 0 < u) : 1/(2*(1+u)) = (1/(2*u))/(1+2*(1/(2*u))) := by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      field_simp
      ring
    exact alg _ cos_pos

private theorem raw_nonneg {c : ℝ} (hc : 0≤c) (x a : Word n) : 0 ≤ raw c x a := by
  apply prod_nonneg
  intro i _
  unfold rawStep
  split_ifs <;> positivity

private theorem kernel_eq {c : ℝ} (hc : 0 ≤ c) (x a : Word n) :
    kernel (fun _ => c/(1+2*c)) x a = raw c x a/(1+2*c)^n := by
  have pos : 1+2*c ≠ 0 := ne_of_gt (by positivity)
  have one (u v : Fin 7) : step (c/(1+2*c)) u v = rawStep c u v/(1+2*c) := by
    unfold step rawStep
    split_ifs <;> field_simp <;> ring
  simp only [kernel,one,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,raw]

private theorem load_eq {c : ℝ} (hc : 0 ≤ c) (S : Finset (Word n)) (a : Word n) :
    load (fun _ => c/(1+2*c)) S a = F c S a/(1+2*c)^n := by
  simp only [load,F,kernel_eq hc,sum_div]

/-- The two distinguished tilts of the site residual give raw rooted moments
for every member of each occupied fiber, with the diagonal included. -/
theorem every_root_moment {n} (D : Finset (Word n)) (h : Rooted D) (x : Word n) (hx : x∈D)
    (mask : Finset (Fin n)) (hm : mask.card≤2+n/100000) (b : Bool) (r : ℕ) :
    let S := D.filter fun y => ∀ i∈mask, x i=y i
    let c := coeff b
    (volume c n)^r/2 ≤ ∑ a : Word n, raw c x a/(1+2*c)^n*(F c S a)^r := by
  classical
  let S := D.filter fun y => ∀ i∈mask, x i=y i
  let c := coeff b
  have cp : 0≤c := (coeff_pos b).le
  let z : ℝ := (1+2*c)^n
  have zp : 0 < z := by dsimp [z]; positivity
  have half := h x hx mask hm b
  change 1 ≤ 2*∑ a : Word n,
    if (3317/1000:ℝ)^n/(8*7^n) ≤ load (fun _ => if b then 1/(2*(1+Real.cos (Real.pi/7))) else 1/3) S a
    then kernel (fun _ => if b then 1/(2*(1+Real.cos (Real.pi/7))) else 1/3) x a else 0 at half
  simp only [tilt_eq b,kernel_eq (coeff_pos b).le,load_eq (coeff_pos b).le] at half
  change 1 ≤ 2*∑ a : Word n, if (3317/1000:ℝ)^n/(8*7^n) ≤ F c S a/z
    then raw c x a/z else 0 at half
  have eq (a : Word n) : (3317/1000:ℝ)^n/(8*7^n) ≤ F c S a/z ↔ volume c n ≤ F c S a := by
    rw [le_div_iff₀ zp]
    have fix : (3317/1000:ℝ)^n/(8*7^n)*z = volume c n := by
      dsimp [volume,z]
      ring
    rw [fix]
  simp_rw [eq] at half
  apply moment (fun a => raw c x a/z) (F c S) _ _ _ half r
  · intro a
    exact div_nonneg (raw_nonneg cp x a) zp.le
  · intro a
    exact sum_nonneg fun y _ => raw_nonneg cp y a
  · unfold volume
    positivity

theorem every_root_convolution {n} (D : Finset (Word n)) (h : Rooted D) (x : Word n) (hx : x∈D)
    (mask : Finset (Fin n)) (hm : mask.card≤2+n/100000) (b : Bool) :
    let S := D.filter fun y => ∀ i∈mask, x i=y i
    volume (coeff b) n/2 ≤ ∑ y∈S, convolve (coeff b) x y := by
  classical
  have lower := every_root_moment D h x hx mask hm b 1
  simp only [pow_one,F,mul_sum] at lower
  rw [sum_comm] at lower
  exact lower

theorem lovasz_volume (n : ℕ) :
    volume (coeff true) n = ((3317/1000:ℝ)/lovaszThetaOddCycle 7)^n/8 := by
  have letter : (1+2*coeff true)/7 = 1/lovaszThetaOddCycle 7 := by
    simp only [coeff,if_true,β,lovaszThetaOddCycle,Nat.cast_ofNat]
    field_simp [ne_of_gt cos_pos,ne_of_gt (by linarith [cos_pos] : 0<1+Real.cos (Real.pi/7))]
    ring
  unfold volume
  rw [show (3317/1000:ℝ)/lovaszThetaOddCycle 7 = (3317/1000)*(1+2*coeff true)/7 by
    rw [div_eq_mul_inv,←one_div,←letter]; ring]
  simp only [div_pow,mul_pow]
  ring

theorem uniform_volume (n : ℕ) : volume (coeff false) n = ((3317/1000:ℝ)*3/7)^n/8 := by
  change (3317/1000:ℝ)^n*(1+2*(1:ℝ))^n/(8*7^n) = _
  rw [show (1+2*(1:ℝ))=3 by norm_num]
  simp only [div_pow,mul_pow]
  ring
private theorem distinct_offsets : ∀ x : Fin 7,
    x ≠ x+1 ∧ x ≠ x-1 ∧ x+1 ≠ x-1 := by decide

private theorem letter_sq (c : ℝ) (x a : Fin 7) :
    rawStep c x a * rawStep c x a = rawStep (c*c) x a := by
  obtain ⟨h₁,h₂,h₃⟩ := distinct_offsets x
  by_cases h : a=x
  · subst a
    simp [rawStep,h₁,h₂]
  by_cases g : a=x+1
  · subst a
    simp [rawStep,h,h₃]
  by_cases k : a=x-1 <;> simp [rawStep,h,g,k,Ne.symm h₃]

/-- The diagonal is the same at every root. -/
theorem diagonal (c : ℝ) (x : Word n) :
    convolve c x x = ((1+2*c^2)/(1+2*c))^n := by
  have sq (a : Word n) : raw c x a * raw c x a = raw (c*c) x a := by
    unfold raw
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun i _ => letter_sq _ _ _
  have one (i : Fin n) : ∑ a : Fin 7, rawStep (c*c) (x i) a = 1+2*c^2 := by
    simp [rawStep,sum_add_distrib]
    ring
  unfold convolve
  simp_rw [show ∀ a : Word n, raw c x a/(1+2*c)^n*raw c x a =
      (raw c x a * raw c x a)/(1+2*c)^n by intro a; ring, sq]
  rw [←sum_div,div_pow]
  congr 1
  unfold raw
  rw [← Fintype.prod_sum (fun i a => rawStep (c*c) (x i) a)]
  simp [one]

theorem off_diagonal {n} (D : Finset (Word n)) (h : Rooted D) (x : Word n) (hx : x∈D)
    (mask : Finset (Fin n)) (hm : mask.card≤2+n/100000) :
    let S := D.filter fun y => ∀ i∈mask, x i=y i
    ((3317/1000:ℝ)/lovaszThetaOddCycle 7)^n/16 - ((1+2*β^2)/(1+2*β))^n
      ≤ ∑ y∈S.erase x, convolve β x y := by
  classical
  let S := D.filter fun y => ∀ i∈mask, x i=y i
  have member : x∈S := by simp [S,hx]
  have row := every_root_convolution D h x hx mask hm true
  rw [lovasz_volume] at row
  change ((3317/1000:ℝ)/lovaszThetaOddCycle 7)^n/8/2 ≤ ∑ y∈S, convolve β x y at row
  have split := sum_erase_add S (convolve β x) member
  rw [diagonal] at split
  change _ ≤ ∑ y∈S.erase x, convolve β x y
  linarith

private theorem coeff_bounds : (1/2:ℝ) ≤ β ∧ β ≤ 3/4 := by
  have cm : Real.cos (Real.pi/4) ≤ Real.cos (Real.pi/7) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_four] at cm
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have root := Real.sqrt_nonneg 2
  have cmin : (2/3:ℝ) ≤ Real.cos (Real.pi/7) := by nlinarith
  unfold β
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    linarith [Real.cos_le_one (Real.pi/7)]
  · apply (div_le_iff₀ (by positivity)).2
    linarith

/-- Every retained root has nonself convolution mass at the same exponential
base, uniformly in every allowed frozen assignment. -/
theorem off_diagonal_positive_rate {n} (hn : 128≤n) (D : Finset (Word n)) (h : Rooted D)
    (x : Word n) (hx : x∈D) (mask : Finset (Fin n)) (hm : mask.card≤2+n/100000) :
    let S := D.filter fun y => ∀ i∈mask, x i=y i
    ((3317/1000:ℝ)/lovaszThetaOddCycle 7)^n/32 ≤ ∑ y∈S.erase x, convolve β x y := by
  obtain ⟨bl,bu⟩ := coeff_bounds
  have den : 0 < 1+2*β := by linarith
  have diag : (1+2*β^2)/(1+2*β) ≤ 7/8 := by
    apply (div_le_iff₀ den).2
    nlinarith [mul_nonneg (sub_nonneg.mpr bu) (show 0≤β by linarith)]
  have theta_pos : 0 < lovaszThetaOddCycle 7 := by
    unfold lovaszThetaOddCycle
    norm_num only [Nat.cast_ofNat]
    positivity [cos_pos]
  have theta_hi : lovaszThetaOddCycle 7 ≤ 7/2 := by
    unfold lovaszThetaOddCycle
    norm_num only [Nat.cast_ofNat]
    apply (div_le_iff₀ (by linarith [cos_pos])).2
    linarith [Real.cos_le_one (Real.pi/7)]
  have rho : (9/10:ℝ) ≤ (3317/1000)/lovaszThetaOddCycle 7 := by
    apply (le_div_iff₀ theta_pos).2
    linarith
  have dPow := pow_le_pow_left₀ (by positivity : 0 ≤ (1+2*β^2)/(1+2*β)) diag n
  have gain : (32:ℝ) ≤ (36/35:ℝ)^n :=
    (by norm_num : (32:ℝ) ≤ (36/35:ℝ)^128).trans (pow_le_pow_right₀ (by norm_num) hn)
  have pay := mul_le_mul_of_nonneg_right gain (pow_nonneg (by norm_num : (0:ℝ)≤7/8) n)
  rw [←mul_pow,show (36/35:ℝ)*(7/8)=9/10 by norm_num] at pay
  have bound := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) rho n
  have off := off_diagonal D h x hx mask hm
  dsimp only at off ⊢
  linarith

def inBox (x a : Word n) : Prop :=
  ∀ i, a i=x i ∨ a i=x i+1 ∨ a i=x i-1
end Wave16RootedMoments

namespace Wave16RootedBessel
open Finset Classical SimpleGraph OMA.S_itp_shannon_capacity_c7
open Wave16Witness Wave16RootedMoments
open scoped BigOperators
noncomputable section

private def dot {T : Type*} [Fintype T] (f g : T → ℝ) := ∑ t, f t*g t
private def mix {A T : Type*} (S : Finset A) (w : A → ℝ) (U : A → T → ℝ) (t : T) :=
  ∑ a∈S, w a*U a t

private theorem dot_comm {T : Type*} [Fintype T] (f g : T → ℝ) : dot f g = dot g f := by
  unfold dot
  apply sum_congr rfl
  intro t _
  exact mul_comm _ _

private theorem mix_dot {A T : Type*} [Fintype T] (S : Finset A) (w : A → ℝ) (U : A → T → ℝ)
    (v : T → ℝ) : dot (mix S w U) v = ∑ a∈S, w a*dot (U a) v := by
  simp only [dot,mix,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [mul_sum,mul_assoc]

private theorem orthogonal_bessel {A T : Type*} [Fintype T] (S : Finset A) (U : A → T → ℝ)
    (g : T → ℝ) {z : ℝ} (pz : 0 < z)
    (orth : ∀ a∈S, ∀ b∈S, dot (U a) (U b) = if a=b then z else 0) :
    ∑ a∈S, (dot g (U a))^2 ≤ z*dot g g := by
  classical
  let w (a : A) := dot g (U a)
  let v := mix S w U
  let L := ∑ a∈S, (w a)^2
  have projection (b) (hb : b∈S) : dot v (U b) = w b*z := by
    rw [show v = mix S w U from rfl,mix_dot]
    calc
      _ = ∑ a∈S, w a*(if a=b then z else 0) :=
        sum_congr rfl (fun a ha => by rw [orth a ha b hb])
      _ = _ := by simp [mul_ite,hb]
  have vg : dot v g = L := by
    rw [show v = mix S w U from rfl,mix_dot]
    apply sum_congr rfl
    intro a _
    rw [dot_comm (U a) g]
    simp [w,pow_two]
  have vv : dot v v = z*L := by
    rw [show dot v v = ∑ a∈S, w a*dot (U a) v from mix_dot S w U v]
    dsimp [L]
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [dot_comm (U a) v,projection a ha]
    ring
  have res : (∑ t, (z*g t-v t)^2) = z^2*dot g g - (2*z)*dot v g + dot v v := by
    simp only [dot,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  have pos := sum_nonneg (s:=univ) fun t _ => sq_nonneg (z*g t-v t)
  rw [res,vg,vv] at pos
  have out : z*L ≤ z*(z*dot g g) := by nlinarith only [pos]
  exact (mul_le_mul_iff_right₀ pz).mp out

private theorem raw_cases (c : ℝ) (x a : Fin 7) :
    rawStep c x a = if a=x then 1 else if a=x+1 ∨ a=x-1 then c else 0 := by
  have offsets : ∀ u : Fin 7, u≠u+1 ∧ u≠u-1 ∧ u+1≠u-1 := by decide
  obtain ⟨f,g,k⟩ := offsets x
  by_cases h : a=x
  · subst a
    simp [rawStep,f,g]
  by_cases j : a=x+1
  · subst a
    simp [rawStep,h,k]
  by_cases l : a=x-1 <;> simp [rawStep,h,j,l,Ne.symm k]

private theorem raw_symm (c : ℝ) (x a : Fin 7) : rawStep c x a = rawStep c a x := by
  have equiv : ∀ u v : Fin 7, (v=u+1 ∨ v=u-1) ↔ (u=v+1 ∨ u=v-1) := by decide
  simp only [raw_cases,show (a=x) ↔ x=a from eq_comm,equiv x a]

private theorem word_symm (c : ℝ) (x y : Word n) : raw c x y=raw c y x :=
  prod_congr rfl (fun i _ => raw_symm c (x i) (y i))

private theorem gram (x a : Fin 7) :
    ∑ t : SevenCycleFourier.Mode, SevenCycleFourier.feature t x * SevenCycleFourier.feature t a =
      SevenCycleFourier.theta*rawStep β x a := by
  have eq : ∀ u v : Fin 7, ((u-v).val=0 ↔ v=u) ∧
    (((u-v).val=1 ∨ (u-v).val=6) ↔ (v=u+1 ∨ v=u-1)) := by decide +kernel
  simp only [SevenCycleFourier.fin_gram,(eq x a).1,(eq x a).2,raw_cases]
  split_ifs <;> simp [β,div_eq_mul_inv]

private theorem word_gram (x y : Word n) :
    dot (SevenCycleFourier.finRow x) (SevenCycleFourier.finRow y) = SevenCycleFourier.theta^n*raw β x y := by
  simp only [dot,SevenCycleFourier.finRow,SevenCycleFourier.row,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i t => SevenCycleFourier.feature t (x i)*SevenCycleFourier.feature t (y i))]
  simp [gram,prod_mul_distrib,raw]

private theorem delta (c : ℝ) (x : Fin 7) (f : Fin 7 → ℝ) :
    ∑ a, rawStep c x a * f a = f x + c*f (x+1) + c*f (x-1) := by
  simp [rawStep,add_mul,ite_mul,sum_add_distrib]

private theorem triple (c : ℝ) (x : Fin 7) :
    (∑ a, rawStep c x a * (∑ b, rawStep c x b * rawStep c a b)) = 1+6*c^2 := by
  have offsets : ∀ u : Fin 7, u+1≠u ∧ u-1≠u ∧ u-1≠u+1 ∧
      u-1≠u+1+1 := by decide
  obtain ⟨a,b,d,e⟩ := offsets x
  have mid (v : Fin 7) : rawStep c v v=1 := by simp [raw_cases]
  have up : rawStep c x (x+1)=c := by simp [raw_cases,a]
  have dn : rawStep c x (x-1)=c := by simp [raw_cases,b]
  have across : rawStep c (x+1) (x-1)=0 := by simp [raw_cases,d,e]
  have up' := (raw_symm c (x+1) x).trans up
  have dn' := (raw_symm c (x-1) x).trans dn
  have across' := (raw_symm c (x-1) (x+1)).trans across
  simp_rw [delta]
  simp only [mid,up,dn,across,up',dn',across']
  ring

private theorem triple_word (c : ℝ) (x : Word n) :
    (∑ a : Word n, raw c x a * (∑ b : Word n, raw c x b * raw c a b)) = (1+6*c^2)^n := by
  have inner (a : Word n) : (∑ b : Word n, raw c x b * raw c a b) =
      ∏ i, ∑ b : Fin 7, rawStep c (x i) b * rawStep c (a i) b := by
    simp only [raw,←prod_mul_distrib]
    exact (Fintype.prod_sum (fun i b => rawStep c (x i) b * rawStep c (a i) b)).symm
  simp_rw [inner,raw,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i a => rawStep c (x i) a *
    ∑ b, rawStep c (x i) b * rawStep c a b)]
  simp [triple]

private def probe (w : Word n → ℝ) := mix univ w (@SevenCycleFourier.finRow n)

private theorem probe_dot (w : Word n → ℝ) (y : Word n) :
    dot (probe w) (SevenCycleFourier.finRow y) = SevenCycleFourier.theta^n * ∑ a, w a*raw β y a := by
  rw [probe,mix_dot,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [word_gram,word_symm β a y]
  ring

private theorem probe_energy (w : Word n → ℝ) :
    dot (probe w) (probe w) = SevenCycleFourier.theta^n * ∑ a, w a*(∑ b, w b*raw β a b) := by
  rw [show dot (probe w) (probe w) = ∑ a, w a*dot (SevenCycleFourier.finRow a) (probe w) from
    mix_dot univ w _ (probe w),mul_sum]
  apply sum_congr rfl
  intro a _
  rw [dot_comm,probe_dot]
  ring

/-- Bessel's inequality for an arbitrary signed external probe. This covers
every product of tilted, prescribed, or signed letter weights. -/
theorem signed_probe {n} (D : Finset (Word n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _)) (w : Word n → ℝ) :
    ∑ y∈D, (∑ a, w a*raw β y a)^2 ≤ ∑ a, w a*(∑ b, w b*raw β a b) := by
  let t := SevenCycleFourier.theta^n
  have tp : 0<t := pow_pos SevenCycleFourier.theta_pos n
  have B := orthogonal_bessel D (@SevenCycleFourier.finRow n) (probe w) tp (by
    intro a ha b hb
    by_cases eq : a=b <;> simpa [eq,t,dot] using SevenCycleFourier.fin_dot_row ind ha hb)
  simp_rw [probe_dot,mul_pow] at B
  rw [←mul_sum,probe_energy] at B
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos tp)).mp
  dsimp [t] at *
  nlinarith only [B]

/-- The cubed one-letter Gram entry yields a uniform upper bound on the sum of
squares of rooted two-step kernel weights, even at external centers. -/
theorem squared_row {n} (D : Finset (Word n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _)) (x : Word n) :
    ∑ y∈D, (convolve β x y)^2 ≤ ((1+6*β^2)/(1+2*β)^2)^n := by
  let z : ℝ := (1+2*β)^n
  have bp : 0 < β := by unfold β; exact div_pos one_pos (mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩))
  have zp : 0<z := by dsimp [z]; positivity
  have test (y : Word n) : (∑ a : Word n, raw β x a*raw β y a) = z*convolve β x y := by
    unfold convolve
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    change raw β x a*raw β y a = z*(raw β x a/z*raw β y a)
    field_simp
  have B := signed_probe D ind (raw β x)
  rw [triple_word] at B
  simp_rw [test,mul_pow] at B
  rw [←mul_sum] at B
  rw [div_pow,pow_right_comm (1+2*β) 2 n]
  exact (le_div_iff₀ (sq_pos_of_pos zp)).2 (by linarith only [B])

def noThree (x y : Word n) : Prop := ∀ i, x i-y i≠3 ∧ x i-y i≠ -3

private theorem raw_zero {x a : Word n} (bad : ¬inBox x a) (c : ℝ) : raw c x a=0 := by
  unfold inBox at bad
  push Not at bad
  obtain ⟨i,z,o,m⟩ := bad
  apply prod_eq_zero (mem_univ i)
  simp [raw_cases,z,o,m]

private theorem convolve_zero {x y : Word n} (bad : ¬noThree x y) (c : ℝ) :
    convolve c x y=0 := by
  apply sum_eq_zero
  intro a _
  have letters : ∀ a u v : Fin 7, (a=u ∨ a=u+1 ∨ a=u-1) → (a=v ∨ a=v+1 ∨ a=v-1) →
      u-v≠3 ∧ u-v≠ -3 := by decide +kernel
  by_cases xx : inBox x a
  · have yy : ¬inBox y a := fun yy => bad (fun i => letters _ _ _ (xx i) (yy i))
    simp [raw_zero yy c]
  · simp [raw_zero xx c]

def rho : ℝ := (3317/1000)/lovaszThetaOddCycle 7
def gamma : ℝ := (1+6*β^2)/(1+2*β)^2

private theorem rho_pos : 0<rho := div_pos (by norm_num) SevenCycleFourier.theta_pos
private theorem gamma_pos : 0<gamma := by
  have c : 0 < Real.cos (Real.pi/7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have bp : 0<β := by unfold β; positivity
  unfold gamma
  positivity

private theorem count_from_mass {n} (N : Finset (Word n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (N : Set _)) (x : Word n)
    (L : ℝ) (pos : 0≤L) (mass : L ≤ ∑ y∈N, convolve β x y) :
    L^2/gamma^n ≤ N.card := by
  classical
  have cap := squared_row N ind x
  change (∑ y∈N, (convolve β x y)^2) ≤ gamma^n at cap
  have cs := sum_mul_sq_le_sq_mul_sq N (fun _ => (1:ℝ)) (convolve β x)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  apply (div_le_iff₀ (pow_pos gamma_pos n)).2
  exact (pow_le_pow_left₀ pos mass 2).trans (cs.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)))

private theorem drop_distance_three (S : Finset (Word n)) (x : Word n) :
    (∑ y∈S.filter (noThree x), convolve β x y) = ∑ y∈S, convolve β x y := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : noThree x y
  · simp [h]
  · simp [h,convolve_zero h β]
/-- Counts of the distance-one and distance-two coordinates. With no
distance-three coordinates this fixes the distance-zero count as well. -/
def shell (x y : Word n) : Fin (n+1) × Fin (n+1) := by
  classical
  let T (k : Fin 7) := univ.filter fun i => x i-y i=k ∨ x i-y i= -k
  have bound (k) : (T k).card ≤ n := by simpa using (card_le_univ (T k))
  exact (⟨(T 1).card,Nat.lt_succ_of_le (bound 1)⟩,⟨(T 2).card,Nat.lt_succ_of_le (bound 2)⟩)

private theorem maximal_shell (N : Finset (Word n)) (x : Word n) (w : Word n → ℝ) :
    ∃ s : Fin (n+1) × Fin (n+1),
      (∑ y∈N, w y)/((n:ℝ)+1)^2 ≤ ∑ y∈N.filter (fun y => shell x y=s), w y := by
  classical
  let score (s : Fin (n+1) × Fin (n+1)) := ∑ y∈N.filter (fun y => shell x y=s), w y
  obtain ⟨s,_,top⟩ := univ.exists_max_image score univ_nonempty
  have partition : (∑ t, score t) = ∑ y∈N, w y := by
    simp only [score,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp
  have all := sum_le_sum (s:=univ) (fun t ht => top t ht)
  rw [partition] at all
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_succ] at all
  refine ⟨s,(div_le_iff₀ (by positivity)).2 ?_⟩
  change (∑ y∈N, w y) ≤ score s*((n:ℝ)+1)^2
  nlinarith only [all]

/-- In each frozen row one and the same exact shell has both the stated
rooted mass and the stated cardinality. Its location may depend on the row. -/
theorem shell_mass_count {n} (hn : 128≤n) (D : Finset (Word n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _)) (h : Rooted D)
    (x : Word n) (hx : x∈D) (mask : Finset (Fin n)) (hm : mask.card≤2+n/100000) :
    let S := D.filter fun y => ∀ i∈mask, x i=y i
    let N := (S.erase x).filter (noThree x)
    ∃ s : Fin (n+1) × Fin (n+1), let T := N.filter fun y => shell x y=s
      rho^n/(32*((n:ℝ)+1)^2) ≤ ∑ y∈T, convolve β x y ∧
      (rho^2/gamma)^n/(1024*((n:ℝ)+1)^4) ≤ T.card := by
  classical
  let S := D.filter fun y => ∀ i∈mask, x i=y i
  let N := (S.erase x).filter (noThree x)
  have sub : N ⊆ D := (filter_subset _ _).trans ((erase_subset x S).trans (filter_subset _ _))
  have lower := off_diagonal_positive_rate hn D h x hx mask hm
  change rho^n/32 ≤ ∑ y∈S.erase x, convolve β x y at lower
  have mass : rho^n/32 ≤ ∑ y∈N, convolve β x y := by simpa only [N,drop_distance_three] using lower
  obtain ⟨s,top⟩ := maximal_shell N x (convolve β x)
  let T := N.filter fun y => shell x y=s
  have incl : T ⊆ D := (filter_subset _ _).trans sub
  have low : rho^n/(32*((n:ℝ)+1)^2) ≤ ∑ y∈T, convolve β x y := calc
    _ = (rho^n/32)/((n:ℝ)+1)^2 := by rw [div_div]
    _ ≤ (∑ y∈N, convolve β x y)/((n:ℝ)+1)^2 := div_le_div_of_nonneg_right mass (by positivity)
    _ ≤ _ := top
  refine ⟨s,low,?_⟩
  have count := count_from_mass T (fun _ a _ b => ind (incl a) (incl b)) x _
    (div_nonneg (pow_nonneg rho_pos.le n) (by positivity)) low
  calc
    _ = (rho^n/(32*((n:ℝ)+1)^2))^2/gamma^n := by
       rw [div_pow,pow_right_comm rho 2 n,div_pow,mul_pow,←pow_mul]
       field_simp
       ring
    _ ≤ _ := count

/-- A rational enclosure of the exponential base in the neighbor and shell counts. -/
theorem rate_interval : (156255/100000:ℝ)<rho^2/gamma ∧ rho^2/gamma<156256/100000 := by
  let l : ℝ := 5549581/10000000
  let u : ℝ := 5549582/10000000
  have lo : l < β := KernelBox.beta_interval.1
  have hi : β < u := KernelBox.beta_interval.2
  have bl : 0≤β := (by norm_num [l] : 0≤l).trans lo.le
  have den : 0 < 1+6*β^2 := by positivity
  have z : 0<1+2*β := by positivity
  have r : rho=(3317/7000)*(1+2*β) := by
    have eq := lovasz_volume 1
    change (3317/1000:ℝ)^1*(1+2*β)^1/(8*7^1) = rho^1/8 at eq
    norm_num only [pow_one] at eq
    linarith
  have form : rho^2/gamma = (3317/7000:ℝ)^2*(1+2*β)^4/(1+6*β^2) := by
    rw [r]
    unfold gamma
    field_simp
  have nl := pow_le_pow_left₀ (by norm_num [l] : 0≤1+2*l) (by linarith : 1+2*l≤1+2*β) 4
  have nu := pow_le_pow_left₀ z.le (by linarith : 1+2*β≤1+2*u) 4
  have dl := pow_le_pow_left₀ (by norm_num [l] : 0≤l) lo.le 2
  have du := pow_le_pow_left₀ bl hi.le 2
  rw [form,lt_div_iff₀ den,div_lt_iff₀ den]
  constructor
  · calc
      _ ≤ (156255/100000:ℝ)*(1+6*u^2) :=
        mul_le_mul_of_nonneg_left (by linarith [du]) (by norm_num : (0:ℝ)≤156255/100000)
      _ < (3317/7000:ℝ)^2*(1+2*l)^4 := by norm_num [l,u]
      _ ≤ _ := mul_le_mul_of_nonneg_left nl (by norm_num)
  · calc
      _ ≤ (3317/7000:ℝ)^2*(1+2*u)^4 := mul_le_mul_of_nonneg_left nu (by norm_num)
      _ < (156256/100000:ℝ)*(1+6*l^2) := by norm_num [l,u]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [dl]) (by norm_num : (0:ℝ)≤156256/100000)

end
end Wave16RootedBessel


namespace Wave17RootedStrip
open Finset SimpleGraph Classical SevenCycleDual KernelBox KernelAffineStrip KernelStripEstimate
open Wave16Witness OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

def rho : ℝ := (3317/1000)/lovaszThetaOddCycle 7

private theorem rho_pos : 0<rho := div_pos (by norm_num) SevenCycleFourier.theta_pos

theorem excess : 1<rho*(1+gain) := by
  change 1<(3317/1000)/(7*c/(1+c))*(1+83/405000)
  have c1 : 1+c≠0 := by linarith [c_pos]
  have den : 0<7*c := by linarith [c_pos]
  rw [div_div_eq_mul_div,(show (1+(83/405000:ℝ))=405083/405000 by norm_num)]
  field_simp [den,c1,c_pos]
  nlinarith [KernelBox.c_interval.2]

private theorem box_is_raw {n} (x a : Block n) :
    box x a=Wave16RootedMoments.raw Wave16RootedMoments.β x a := by
  apply prod_congr rfl
  intro i _
  have letters : ∀ u v:Letter,(u-v=0 ↔ v=u) ∧ (u-v=1 ↔ v=u-1) ∧
    (u-v= -1 ↔ v=u+1) := by decide +kernel
  obtain ⟨z,up,dn⟩ := letters (x i) (a i)
  let raw' (u v:Letter) := (if v=u then (1:ℝ) else 0)+(if v=u+1 then KernelBox.β else 0)+
    (if v=u-1 then KernelBox.β else 0)
  have eq : K (x i-a i)=raw' (x i) (a i) := by simp only [K,raw',z,up,dn]; ring
  exact eq

private theorem weight_is_convolution {n} (x y:Block n) :
    W₂ x y=Wave16RootedMoments.convolve Wave16RootedMoments.β x y := by
  have scale : (θ/7) = 1/(1+2*KernelBox.β) := by
    have denom : 1+2*KernelBox.β=(1+c)/c := by unfold KernelBox.β; field_simp [c_pos.ne']; ring
    rw [denom,one_div_div]
    change (7*c/(1+c))/7=c/(1+c)
    ring
  let r := fun u v:Block n => Wave16RootedMoments.raw Wave16RootedMoments.β u v
  have raw (u v:Block n) : box u v=r u v := box_is_raw u v
  have div (u v:ℝ) : u/(1+2*KernelBox.β)^n*v=(1/(1+2*KernelBox.β))^n*(u*v) := by
    rw [div_pow,one_pow]; ring
  change θ^n*((∑ a:Block n,box x a*box y a)/7^n)=∑ a:Block n,r x a/(1+2*KernelBox.β)^n*r y a
  simp_rw [raw,div]
  rw [←mul_sum,←scale,div_pow]
  ring

private def outside {n} (x y:Block n) := (n:ℝ)/90≤|total x y|

def insideMass {n} (S:Finset (Block n)) (x:Block n) : ℝ :=
  ∑ y∈S.filter (fun y => ¬outside x y),W₂ x y

private theorem tail_budget {n} (S:Finset (Block n))
    (ind:(strongPow (cycleGraph 7) n).IsIndepSet (↑S:Set (Block n))) :
    ∑ x∈S,∑ y∈S.filter (outside x),W₂ x y ≤ (S.card:ℝ)*(2/(1+gain)^n) := by
  let side := fun (b:Bool) => ∑ z∈(S ×ˢ S).filter
    (fun z => (n:ℝ)/90 ≤ if b then total z.1 z.2 else -total z.1 z.2),W₂ z.1 z.2
  have each (b) : side b≤(S.card:ℝ)/(1+gain)^n :=
    (le_div_iff₀ (pow_pos (by norm_num [gain]) n)).mpr (strip_tail S ind b)
  have cover : (∑ x∈S,∑ y∈S.filter (outside x),W₂ x y) ≤ side true+side false := by
    dsimp [side]
    simp only [sum_filter,sum_product,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    simp only [outside,le_abs]
    split_ifs <;> first | linarith [pair_nonneg x y] | aesop
  exact cover.trans ((add_le_add (each true) (each false)).trans_eq (by ring))

/-- Within each occupied frozen fiber, all but an exponentially decreasing
fraction of roots have in-strip two-step mass at least rho^n/32. -/
theorem fiber_exception_bound {n} (D:Finset (Block n))
    (ind:(strongPow (cycleGraph 7) n).IsIndepSet (↑D:Set (Block n))) (rooted:Wave16Witness.Rooted D)
    (x:Block n) (mask:Finset (Fin n)) (hm:mask.card≤2+n/100000) :
    let S := D.filter fun y => ∀ i∈mask,x i=y i
    let B := S.filter fun y => insideMass S y<rho^n/32
    (B.card:ℝ)*(rho*(1+gain))^n ≤ 64*S.card := by
  let S := D.filter fun y => ∀ i∈mask,x i=y i
  let B := S.filter fun y => insideMass S y<rho^n/32
  let tail (u:Block n) := ∑ v∈S.filter (outside u),W₂ u v
  have sub : S⊆D := filter_subset _ _
  have rate (u) (hu:u∈S) : rho^n/16≤∑ v∈S,W₂ u v := by
    have fc (v:Block n) : (∀ i∈mask,u i=v i) ↔ ∀ i∈mask,x i=v i := by
      have agree := (mem_filter.mp hu).2
      exact ⟨fun h i hi => (agree i hi).trans (h i hi),fun h i hi => (agree i hi).symm.trans (h i hi)⟩
    have row := Wave16RootedMoments.every_root_convolution D rooted u (sub hu) mask hm true
    rw [Wave16RootedMoments.lovasz_volume] at row
    let U := D.filter fun v => ∀ i∈mask,u i=v i
    have eq : U=S := by ext v; simp only [U,S,mem_filter,fc]
    have row' : rho^n/8/2 ≤ ∑ v∈U,Wave16RootedMoments.convolve Wave16RootedMoments.β u v := row
    rw [eq] at row'
    have each (v:Block n) := weight_is_convolution u v
    have totalEq : (∑ v∈S,W₂ u v)=∑ v∈S,Wave16RootedMoments.convolve Wave16RootedMoments.β u v :=
      sum_congr rfl fun v _ => each v
    linarith only [row',totalEq]
  have split (u:Block n) : insideMass S u+tail u = ∑ v∈S,W₂ u v := by
    simp only [insideMass,tail,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases h : outside u v <;> simp [h]
  have low (u) (hu:u∈B) : rho^n/32≤tail u := by
    obtain ⟨us,small⟩ := mem_filter.mp hu
    linarith only [rate u us,split u,small]
  have charge : (B.card:ℝ)*(rho^n/32) ≤ ∑ u∈S,tail u := calc
    _ = ∑ _∈B,rho^n/32 := by simp
    _ ≤ ∑ u∈B,tail u := sum_le_sum low
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun u _ _ => sum_nonneg (fun v _ => pair_nonneg u v))
  have cap := charge.trans (tail_budget S (fun _ hu _ hv => ind (sub hu) (sub hv)))
  have pos : 0<(1+gain)^n := pow_pos (by norm_num [gain]) n
  have q := (le_div_iff₀ pos).mp (show (B.card:ℝ)*(rho^n/32) ≤ (S.card*2)/(1+gain)^n from
    cap.trans_eq (by ring))
  change (B.card:ℝ)*(rho*(1+gain))^n ≤ 64*S.card
  rw [mul_pow]
  linarith only [q]
end
end Wave17RootedStrip

namespace Wave17RootedStrip
open Finset Classical SevenCycleDual KernelBox KernelAffineStrip KernelStripEstimate Wave16Witness
open SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

private def fixedKernel {n} (u a:Block n) : ℝ :=
  let t := 1/(2*(1+Real.cos (Real.pi/7)))
  ∏ i,((if a i=u i then 1-2*t else 0)+(if a i=u i+1 then t else 0)+(if a i=u i-1 then t else 0))

private theorem fixed_eval {n} (u a:Block n) :
    fixedKernel u a=box u a/(1+2*KernelBox.β)^n := by
  let t : ℝ := 1/(2*(1+c))
  have tEq : t=KernelBox.β/(1+2*KernelBox.β) := by
    have eq := Wave16RootedMoments.tilt_eq true
    exact eq
  have den : 1+2*KernelBox.β ≠ 0 := by linarith [KernelBox.beta_pos]
  have letter (x a:Letter) :
      ((if a=x then 1-2*t else 0)+(if a=x+1 then t else 0)+(if a=x-1 then t else 0))
        = K (x-a)/(1+2*KernelBox.β) := by
    have letters : ∀ u v:Letter,(u-v=0 ↔ v=u) ∧ (u-v=1 ↔ v=u-1) ∧ (u-v= -1 ↔ v=u+1) := by decide +kernel
    obtain ⟨z,p,m⟩ := letters x a
    simp only [K,z,p,m,tEq]
    split_ifs <;> field_simp [den] <;> ring
  change (∏ i, ((if a i=u i then 1-2*t else 0)+(if a i=u i+1 then t else 0)+(if a i=u i-1 then t else 0)))=_
  simp only [letter,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,KernelBox.box]

private theorem normalized_weight {n} (u v:Block n) :
    W₂ u v=(1+2*KernelBox.β)^n*∑ a:Block n,fixedKernel u a*fixedKernel v a := by
  have scale : θ/7=1/(1+2*KernelBox.β) := by
    have denom : 1+2*KernelBox.β=(1+c)/c := by unfold KernelBox.β; field_simp [c_pos.ne']; ring
    rw [denom,one_div_div]
    change (7*c/(1+c))/7=c/(1+c)
    ring
  let z := (1+2*KernelBox.β)^n
  have zp : 0<z := pow_pos (by linarith [KernelBox.beta_pos]) n
  have hscale : θ^n/(7:ℝ)^n=1/z := by rw [←div_pow,scale,div_pow,one_pow]
  have collapse (b:ℝ) : θ^n*(b/7^n)=b/z := calc
    _ = (θ^n/7^n)*b := by ring
    _ = b/z := by rw [hscale]; ring
  unfold W₂ avg
  rw [collapse,sum_div,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [fixed_eval,fixed_eval]
  change _/z=z*(_/z*(_/z))
  field_simp [zp.ne']

/-- The critical low-mass threshold becomes (3317/7000)^n/32 for two
normalized kernel factors. This is the form recorded by the site residual. -/
theorem normalized_exception {n} (D:Finset (Block n))
    (ind:(strongPow (cycleGraph 7) n).IsIndepSet (↑D:Set (Block n))) (rooted:Wave16Witness.Rooted D)
    (x:Block n) (mask:Finset (Fin n)) (hm:mask.card≤2+n/100000) :
    let S := D.filter fun y => ∀ i∈mask,x i=y i
    let L (u v:Block n) := |(#{i | u i-v i=2 ∨ u i-v i= -2}:ℝ)-
      KernelAffineStrip.A*n-KernelAffineStrip.B*#{i | u i=v i}|<(n:ℝ)/90
    (#{u∈S | (∑ v∈S with L u v, ∑ a,fixedKernel u a*fixedKernel v a)<(3317/7000:ℝ)^n/32}:ℝ)*
      ((3317/1000)/(lovaszThetaOddCycle 7)*(405083/405000))^n ≤ 64*S.card := by
  dsimp only
  let S := D.filter fun y => ∀ i∈mask,x i=y i
  let L (u v:Block n) := |(#{i | u i-v i=2 ∨ u i-v i= -2}:ℝ)-
      KernelAffineStrip.A*n-KernelAffineStrip.B*#{i | u i=v i}|<(n:ℝ)/90
  let mass (u:Block n) := ∑ v∈S with L u v,∑ a,fixedKernel u a*fixedKernel v a
  let z := (1+2*KernelBox.β)^n
  have zp : 0<z := pow_pos (by linarith [KernelBox.beta_pos]) n
  have id (u:Block n) : insideMass S u = z*mass u := by
    simp only [insideMass,outside,not_le,KernelAffineStrip.counts,mass,L,normalized_weight,mul_sum,z]
  have r : rho=(3317/7000)*(1+2*KernelBox.β) := by
    have e := Wave16RootedMoments.lovasz_volume 1
    change (3317/1000:ℝ)^1*(1+2*KernelBox.β)^1/(8*7^1)=rho^1/8 at e
    norm_num only [pow_one] at e
    linarith
  have cut : rho^n/32=z*((3317/7000:ℝ)^n/32) := by rw [r,mul_pow]; dsimp only [z]; ring
  have same : (S.filter fun u => mass u<(3317/7000:ℝ)^n/32) =
      S.filter fun u => insideMass S u<rho^n/32 := by
    ext u
    simp only [mem_filter,id,cut,mul_lt_mul_iff_right₀ zp]
  change ((S.filter fun u => mass u<(3317/7000:ℝ)^n/32).card:ℝ)*_≤_
  rw [same]
  simpa only [gain,rho,show (1+(83/405000:ℝ))=405083/405000 by norm_num] using
    fiber_exception_bound D ind rooted x mask hm
end
end Wave17RootedStrip

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Wave16Witness
open scoped BigOperators
private theorem common_group {n:ℕ} (R:Finset (SevenCycleDual.Block n)) (ne:R.Nonempty)
    (ind:(strongPow (cycleGraph 7) n).IsIndepSet (↑R:Set (SevenCycleDual.Block n))) :
    ∃ a:SevenCycleDual.Block n,∃ T⊆R,
      (R.card:ℝ)/(lovaszThetaOddCycle 7)^n*(405083/405000:ℝ)^n≤16*T.card ∧
      (∀ y∈T,∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1) ∧
      ∀ u∈T,∀ v∈T,u≠v → |(#{i | u i-v i=2 ∨ u i-v i= -2}:ℝ)-
        KernelAffineStrip.A*n-KernelAffineStrip.B*#{i | u i=v i}|<(n:ℝ)/90 := by
  obtain ⟨a,T,ts,_,large,box,strip⟩ := KernelBoxStrip.common_box_subcode R ne ind
  refine ⟨a,T,ts,?_,?_,?_⟩
  · simpa only [KernelBox.θ,SevenCycleFourier.theta,KernelStripEstimate.gain,
      show (1+(83/405000:ℝ))=405083/405000 by norm_num] using large
  · intro y hy i
    have member : KernelBox.near (y i-a i) := by
      by_contra miss
      have zero := le_antisymm (le_of_not_gt (fun hp => miss ((KernelBox.K_pos _).mp hp))) (KernelBox.K_nonneg _)
      exact (ne_of_gt (box y hy)) (prod_eq_zero (mem_univ i) zero)
    have letters : ∀ u v:SevenCycleDual.Letter, u-v=0 ∨ u-v=1 ∨ u-v= -1 →
        v=u ∨ v=u+1 ∨ v=u-1 := by decide +kernel
    exact letters _ _ member
  · intro u hu v hv uv
    rw [←KernelAffineStrip.counts]
    exact strip u hu v hv uv

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn
  dsimp only
  intro D ind rooted x hx mask hm
  let S := D.filter fun y => ∀ i∈mask,x i=y i
  let h (v:Fin 7) (y:Word n) := #{i | x i-y i=v ∨ x i-y i= -v}
  have hr : Rooted D := rooted
  obtain ⟨s,_,count⟩ := Wave16RootedBessel.shell_mass_count hn D ind hr x hx mask hm
  have clean (y:Word n) : Wave16RootedBessel.noThree x y ↔ h 3 y=0 := by
    simp [h,Wave16RootedBessel.noThree,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  have matchShell (y:Word n) :
      Wave16RootedBessel.shell x y=s ↔ h 1 y=s.1.val ∧ h 2 y=s.2.val := by
    rw [Prod.ext_iff,Fin.ext_iff,Fin.ext_iff]
    rfl
  have same : ((S.erase x).filter (Wave16RootedBessel.noThree x)).filter
      (fun y => Wave16RootedBessel.shell x y=s) =
      (S.erase x).filter (fun y => h 3 y=0 ∧ h 1 y=s.1.val ∧ h 2 y=s.2.val) := by
    ext y
    simp only [Finset.mem_filter,clean,matchShell,and_assoc]
  refine ⟨?_,?_,?_⟩
  · let D' : Finset (SevenCycleDual.Block n) := D
    exact Wave17RootedStrip.normalized_exception D' ind hr x mask hm
  · refine ⟨s.1.val,s.2.val,?_⟩
    have le := pow_le_pow_left₀ (by norm_num : 0≤(156255/100000:ℝ))
      Wave16RootedBessel.rate_interval.1.le n
    rw [←same]
    exact (div_le_div_of_nonneg_right le (by positivity)).trans count
  · intro R rs ne
    have sub : R⊆D := rs.trans (filter_subset _ _)
    let R' : Finset (SevenCycleDual.Block n) := R
    exact common_group R' ne (fun _ hu _ hv => ind (sub hu) (sub hv))
