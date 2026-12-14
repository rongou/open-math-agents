import OMAStatements.S_mo_271255
import Mathlib
open OMA.S_mo_271255 Real
noncomputable section
def X (u v : ℝ) : V := ![cosh v*cos u+sinh v*sin u, cosh v*sin u-sinh v*cos u,v+u]
def A (u v : ℝ) : V := ![-cosh v*sin u+sinh v*cos u,cosh v*cos u+sinh v*sin u,1]
def B (u v : ℝ) : V := ![sinh v*cos u+cosh v*sin u,sinh v*sin u-cosh v*cos u,1]
def C (u v : ℝ) : V := ![-cosh v*cos u-sinh v*sin u,-cosh v*sin u+sinh v*cos u,0]
def D (u v : ℝ) : V := ![cosh v*cos u+sinh v*sin u,cosh v*sin u-sinh v*cos u,0]
def E (u v : ℝ) : V := ![cosh v*sin u-sinh v*cos u,-cosh v*cos u-sinh v*sin u,0]
theorem jets : du X = A ∧ dv X = B ∧ du A = C ∧ dv B = D ∧ du C = E := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> funext u v i <;> fin_cases i <;> simp (disch := fun_prop) [du,dv,X,A,B,C,D,E] <;> ring
theorem alg (x y a b : ℝ) (h : x^2+y^2=1) (k : a^2-b^2=1) :
 (-a*x+b*y)*(b*y+a*x)+(a*y+b*x)*(b*x-a*y)+1=0 ∧
 (-a*x+b*y)*(-a*x+b*y)+(a*y+b*x)*(a*y+b*x)=(b*y+a*x)*(b*y+a*x)+(b*x-a*y)*(b*x-a*y) := by
 constructor
 · linear_combination -(a^2-b^2)*h-k
 · ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271255.main) := by
 intro h
 obtain ⟨ha,hb,hc,hd,he⟩ := jets
 specialize h X (by intro i; fin_cases i <;> simp [X] <;> fun_prop)
 simp only [ha,hb,hc,hd,he] at h
 have z := h (by
   intro u v
   obtain ⟨p,q⟩ := alg _ _ _ _ (sin_sq_add_cos_sq u) (cosh_sq_sub_sinh_sq v)
   refine ⟨?_,?_,?_,?_⟩
   · simp [dot,A,B]; linarith only [p]
   · simp [dot,A,B]; linarith only [q]
   · change 0 < A u v 0 * A u v 0 + A u v 1 * A u v 1 + (1:ℝ)*1
     nlinarith only [sq_nonneg (A u v 0), sq_nonneg (A u v 1)]
   · intro i; fin_cases i <;> simp [C,D] <;> ring) (by intro u; simp [dot,A,B,C]; constructor <;> ring) 0
 norm_num [triple,A,C,E] at z
 change 0 + 1 = 0 at z
 linarith
