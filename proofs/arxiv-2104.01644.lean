import OMAStatements.S_arxiv_2104_01644
import Mathlib

/-!
# Two determinant identities for the Robbins numbers

Credit: @sturdy4days.

Paul Barry stated the two conjectures in Sections 10 and 11 of “Centered Polygon
Numbers, Heptagons and Nonagons, and the Robbins Numbers” (arXiv:2104.01644).
His later paper “From Fibonacci to Robbins: Series Reversion and Hankel
Transforms,” Journal of Integer Sequences 24 (2021), gives the rational
reversion identity in Proposition 9.

Here the revert coefficients are identified by formal Lagrange inversion.
Separate changes of variables and a Schur complement relate the two
determinants. A change of parameter expresses the common kernel in terms of a
q10 moment determinant, which is evaluated by elimination and the product
formula for the Robbins numbers.
-/


/- RiordanAxes -/
section
namespace BarryRiordan
open Finset
variable {R : Type*} [CommRing R]

noncomputable def xy (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem q83 (i j : ℕ) : xy i j 0 = i := by simp [xy]
@[simp] theorem xy_one (i j : ℕ) : xy i j 1 = j := by simp [xy]

theorem q38 (e : Fin 2 →₀ ℕ) : xy (e 0) (e 1) = e := by
  ext r
  fin_cases r <;> simp

noncomputable def q84 : (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ) where
  toFun a := xy a.1 a.2
  invFun e := (e 0, e 1)
  left_inv a := by simp
  right_inv := q38

noncomputable def q1 (r : Fin 2) : PowerSeries R →ₐ[R] MvPowerSeries (Fin 2) R :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X r)

theorem q9 (r : Fin 2) (f : PowerSeries R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (q1 r f) =
      if e = Finsupp.single r (e r) then PowerSeries.coeff (e r) f else 0 := by
  rw [q1, PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_single]

/-- Two separate univariate coordinate factors have outer-product coefficients. -/
theorem q34 (f g : PowerSeries R) (i j : ℕ) :
    MvPowerSeries.coeff (xy i j) (q1 0 f*q1 1 g) =
      PowerSeries.coeff i f * PowerSeries.coeff j g := by
  classical
  rw [MvPowerSeries.coeff_mul]
  rw [Finset.sum_eq_single_of_mem (Finsupp.single 0 i, Finsupp.single 1 j)
    (by simp [xy])]
  · simp [q9]
  · rintro ⟨a,b⟩ hab ne
    have hab : a+b=xy i j := by simpa using hab
    rw [q9, q9]
    split_ifs with ha hb
    · exfalso
      change a = Finsupp.single 0 (a 0) at ha
      change b = Finsupp.single 1 (b 1) at hb
      have hi := DFunLike.congr_fun hab (0 : Fin 2)
      have hj := DFunLike.congr_fun hab (1 : Fin 2)
      rw [hb] at hi
      rw [ha] at hj
      simp at hi hj
      apply ne
      exact Prod.ext (ha.trans (congrArg _ hi)) (hb.trans (congrArg _ hj))
    all_goals simp

noncomputable def q0 (U V : PowerSeries R) (r : Fin 2) : MvPowerSeries (Fin 2) R :=
  if r = 0 then q1 0 U else q1 1 V

theorem q3 {U V : PowerSeries R} (hU : PowerSeries.constantCoeff U = 0)
    (hV : PowerSeries.constantCoeff V = 0) : MvPowerSeries.HasSubst (q0 U V) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_nilpotent
  intro r
  have h (s : Fin 2) (f : PowerSeries R) :
      MvPowerSeries.constantCoeff (q1 s f) = PowerSeries.constantCoeff f := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, q9]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  fin_cases r <;> simp [q0, h, hU, hV]

theorem q67 (U V : PowerSeries R) (i j : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff (xy i j) (e.prod fun r k => (q0 U V r)^k) =
      PowerSeries.coeff i (U^(e 0)) * PowerSeries.coeff j (V^(e 1)) := by
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simpa [q0, map_pow] using q34 (U^(e 0)) (V^(e 1)) i j

end BarryRiordan
end


/- MobiusChart -/
section
namespace BarryMobius

open PowerSeries BarryRiordan

noncomputable def b : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ))/2
noncomputable def q51 : ℂ := 3*(2*b-1)

theorem q35 : b^2-b+1=0 := by
  have sr : (Real.sqrt 3 : ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  dsimp [b]
  have hi := Complex.I_sq
  linear_combination ((Real.sqrt 3 : ℂ)^2/4)*hi - sr/4

theorem q77 : q51^2 = -27 := by
  dsimp [q51]
  linear_combination 36*q35

noncomputable def d : PowerSeries ℂ := 1-C b*X
noncomputable def m : PowerSeries ℂ := 1-C (1-b)*X
noncomputable def U : PowerSeries ℂ := m*d⁻¹
noncomputable def V : PowerSeries ℂ := U^3-1

@[simp] theorem q68 : constantCoeff d=1 := by simp [d]
@[simp] theorem m_zero : constantCoeff m=1 := by simp [m]

theorem U_d : U*d=m := by
  simp only [U,mul_assoc,PowerSeries.inv_mul_cancel d (by simp),mul_one]

@[simp] theorem q69 : constantCoeff U = 1 := by
  simpa only [map_mul,q68,m_zero,mul_one] using congrArg constantCoeff U_d

@[simp] theorem V_zero : constantCoeff V = 0 := by simp [V]

theorem q78 : coeff 1 U=2*b-1 := by
  have h := congrArg (coeff (R:=ℂ) 1) U_d
  simp only [coeff_one_mul, q69, q68, mul_one] at h
  simp [d,m,coeff_one] at h
  linear_combination h

theorem q79 : coeff 1 V=q51 := by
  simp [V,coeff_one_pow,q78,coeff_one,q51]

/-- A cleared polynomial identity for the cubic divided difference. -/
theorem q52 {R : Type*} [CommRing R] (z x y : R) (hz : z^2-z+1=0) :
    ((1-(1-z)*x)*(1-z*y))^2+
    ((1-(1-z)*x)*(1-z*y))*((1-(1-z)*y)*(1-z*x))+
    ((1-(1-z)*y)*(1-z*x))^2=3*(1-x+x*y)*(1-y+x*y) := by
  linear_combination
    (3*z^2*x^2*y^2-3*z*x^2*y^2-3*x^2*y^2+3*x^2*y+x^2+3*x*y^2-8*x*y+y^2)*hz

noncomputable def denominator {R : Type*} [CommRing R] : MvPowerSeries (Fin 2) R :=
  let x := MvPowerSeries.X (R:=R) (0:Fin 2)
  let y := MvPowerSeries.X (R:=R) (1:Fin 2)
  (1-x+x*y)*(1-y+x*y)

theorem q87 (i : Fin 2) (z : ℂ) : q1 i (C z)=MvPowerSeries.C z := by
  exact (q1 i).commutes z

theorem q70 (i : Fin 2) : q1 (R:=ℂ) i X=MvPowerSeries.X i := by
  rw [q1, coe_substAlgHom, subst_X (HasSubst.X i)]

theorem q85 :
    ((q1 0 U)^2+(q1 0 U)*(q1 1 U)+(q1 1 U)^2)*
        ((q1 0 d)^2*(q1 1 d)^2)=3*denominator := by
  let x := MvPowerSeries.X (R:=ℂ) (0:Fin 2)
  let y := MvPowerSeries.X (R:=ℂ) (1:Fin 2)
  let z : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.C b
  have hz : z^2-z+1=0 := by
    simpa only [map_add,map_sub,map_pow,map_one,map_zero] using
      congrArg (MvPowerSeries.C (σ:=Fin 2)) q35
  have ht := q52 z x y hz
  have ht' : ((q1 0 m)*(q1 1 d))^2+((q1 0 m)*(q1 1 d))*((q1 1 m)*(q1 0 d))+
      ((q1 1 m)*(q1 0 d))^2=3*denominator := by
    simpa only [m,d,denominator,map_sub,map_mul,map_one,q70,q87,mul_assoc] using! ht
  have ax (i : Fin 2) : q1 i U*q1 i d=q1 i m := by rw [←map_mul,U_d]
  rw [←ax 0, ←ax 1] at ht'
  linear_combination ht'

end BarryMobius
end


/- RiordanArray -/
section
namespace BarryRiordan
open Finset PowerSeries Matrix
variable {R : Type*} [CommRing R]

/-- Coefficient of the `k`th q5 of an ordinary Riordan matrix. -/
noncomputable def q5 (a U : PowerSeries R) (i k : ℕ) : R := coeff i (a*U^k)

theorem q21 (a U : PowerSeries R) (hU : constantCoeff U = 0)
    (ha : constantCoeff a = 1) (h1 : coeff 1 U = 1) :
    (∀ i k, i<k → q5 a U i k = 0) ∧ ∀ i, q5 a U i i = 1 := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr hU
  have hu : constantCoeff u = 1 := by
    simpa [← coeff_zero_eq_constantCoeff,coeff_succ_X_mul] using h1
  have eq (i k : ℕ) : q5 a (X*u) i k =
      if k ≤ i then coeff (i-k) (a*u^k) else 0 := by
    rw [q5, mul_pow, mul_left_comm a, coeff_X_pow_mul']
  constructor
  · intro i k hik
    simp [eq, Nat.not_le_of_gt hik]
  · intro i
    simp [eq, coeff_zero_eq_constantCoeff, ha, hu]

/-- Extend a finite coefficient sum by zeros to a square matrix truncation. -/
private theorem pad {i n : ℕ} (hi : i<n) (f : ℕ → R) (hf : ∀ k, i<k → f k=0) :
    ∑ k ∈ range (i+1), f k = ∑ k : Fin n, f k.val := by
  rw [Fin.sum_univ_eq_sum_range f n]
  exact sum_subset (range_mono (by omega)) fun k _ hk => hf k (by simpa using hk)

/-- Lower-triangular changes of the row and q5 coefficient arrays. -/
def q19 (L K T : ℕ → ℕ → R) (i j : ℕ) : R :=
  ∑ k ∈ range (i+1), ∑ l ∈ range (j+1), L i k * K k l * T j l

theorem q22 (L K T : ℕ → ℕ → R)
    (hL : ∀ i k, i<k → L i k=0) (hT : ∀ i k, i<k → T i k=0) (n : ℕ) :
    Matrix.of (fun i j : Fin n => q19 L K T i.val j.val) =
      Matrix.of (fun i j : Fin n => L i.val j.val) *
        (Matrix.of (fun i j : Fin n => K i.val j.val) *
          (Matrix.of (fun i j : Fin n => T i.val j.val))ᵀ) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, q19,
    Finset.mul_sum, mul_assoc]
  rw [pad i.isLt _ (fun k hk => by simp [hL _ _ hk])]
  apply Finset.sum_congr rfl
  intro k _
  exact pad j.isLt _ (fun l hl => by simp [hT _ _ hl])

theorem q17 (L K T : ℕ → ℕ → R)
    (hL : ∀ i k, i<k → L i k=0) (dL : ∀ i, L i i=1)
    (hT : ∀ i k, i<k → T i k=0) (dT : ∀ i, T i i=1) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => q19 L K T i.val j.val)).det =
      (Matrix.of (fun i j : Fin n => K i.val j.val)).det := by
  have d (W : ℕ → ℕ → R) (hW : ∀ i k, i<k → W i k=0) (dW : ∀ i, W i i=1) :
      (Matrix.of (fun i j : Fin n => W i.val j.val)).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [dW]
    · exact fun _ _ h => hW _ _ h
  rw [q22 _ _ _ hL hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    d L hL dL, d T hT dT, one_mul, mul_one]

theorem q43 (K : ℕ → ℕ → R) (a U b V : PowerSeries R)
    (ha : constantCoeff a = 1) (hU : constantCoeff U = 0) (h1U : coeff 1 U = 1)
    (hb : constantCoeff b = 1) (hV : constantCoeff V = 0) (h1V : coeff 1 V = 1) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => q19 (q5 a U) K (q5 b V) i.val j.val)).det =
      (Matrix.of (fun i j : Fin n => K i.val j.val)).det := by
  obtain ⟨hL,dL⟩ := q21 a U hU ha h1U
  obtain ⟨hT,dT⟩ := q21 b V hV hb h1V
  exact q17 _ _ _ hL dL hT dT n

end BarryRiordan
end


/- RiordanSubst -/
section
namespace BarryRiordan
open Finset
variable {R : Type*} [CommRing R]

noncomputable def entry (B : MvPowerSeries (Fin 2) R) (i j : ℕ) : R :=
  MvPowerSeries.coeff (xy i j) B

theorem q13 {U : PowerSeries R} (hU : PowerSeries.constantCoeff U=0) {i k : ℕ}
    (hi : i < k) : PowerSeries.coeff i (U^k)=0 := by
  obtain ⟨u, rfl⟩ := PowerSeries.X_dvd_iff.mpr hU
  rw [mul_pow, PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le_of_gt hi]

theorem q26 (B : MvPowerSeries (Fin 2) R) {U V : PowerSeries R}
    (hU : PowerSeries.constantCoeff U=0) (hV : PowerSeries.constantCoeff V=0) (i j : ℕ) :
    entry (MvPowerSeries.subst (q0 U V) B) i j =
      q19 (q5 1 U) (entry B) (q5 1 V) i j := by
  classical
  unfold entry
  rw [MvPowerSeries.coeff_subst (q3 hU hV), ← finsum_comp_equiv q84]
  simp only [q67, smul_eq_mul]
  change ∑ᶠ e : ℕ × ℕ, MvPowerSeries.coeff (xy e.1 e.2) B *
          (PowerSeries.coeff i (U^(xy e.1 e.2 0))*PowerSeries.coeff j (V^(xy e.1 e.2 1))) = _
  simp only [q83, xy_one]
  rw [finsum_eq_sum_of_support_subset _ (s := range (i+1) ×ˢ range (j+1)) ?_, sum_product]
  · simp only [q19, q5, one_mul]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  · rintro ⟨k,l⟩ hk
    simp only [Function.mem_support, ne_eq] at hk
    simp only [Finset.mem_coe, mem_product, mem_range]
    constructor
    · by_contra! h
      exact hk (by simp [q13 hU (show i<k by omega)])
    · by_contra! h
      exact hk (by simp [q13 hV (show j<l by omega)])

/-- Applying separate tangent-to-identity substitutions to the two variables
preserves every leading principal minor of a bivariate coefficient q19. -/
theorem q74 (B : MvPowerSeries (Fin 2) R) {U V : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 0) (h1U : PowerSeries.coeff 1 U = 1)
    (hV : PowerSeries.constantCoeff V = 0) (h1V : PowerSeries.coeff 1 V = 1) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => entry (MvPowerSeries.subst (q0 U V) B) i.val j.val)).det =
      (Matrix.of (fun i j : Fin n => entry B i.val j.val)).det := by
  simp_rw [q26 B hU hV]
  exact q43 (entry B) 1 U 1 V (by simp) hU h1U (by simp) hV h1V n

end BarryRiordan
end


/- BetaMoments -/
section
namespace Barry

def q6 (a : ℚ) (k : ℕ) : ℚ := ∏ i ∈ Finset.range k, (a+i)

@[simp] theorem rise_zero (a : ℚ) : q6 a 0 = 1 := by simp [q6]

theorem q8 (a : ℚ) (k : ℕ) : q6 a (k+1) = q6 a k*(a+k) :=
  Finset.prod_range_succ _ _

theorem q27 {a : ℚ} (ha : 0<a) (k : ℕ) : 0<q6 a k :=
  Finset.prod_pos fun i _ => by positivity

theorem q2 (a : ℚ) (k : ℕ) : q6 a (k+1) = a*q6 (a+1) k := by
  induction k with
  | zero => simp [q8]
  | succ k ih =>
    rw [q8 a (k+1), ih, q8 (a+1) k, Nat.cast_add_one]
    ring

def q10 (a b : ℚ) (k : ℕ) : ℚ := q6 a k / q6 b k

@[simp] theorem beta_zero (a b : ℚ) : q10 a b 0 = 1 := by simp [q10]

theorem q20 (a b : ℚ) (k : ℕ) : q10 a b (k+1) = (a+k)/(b+k)* q10 a b k := by
  rw [q10, q10, q8, q8]
  rw [mul_div_mul_comm, mul_comm]

def betaMoment (k : ℕ) : ℚ := q10 (2/3) 2 k

@[simp] theorem betaMoment_zero : betaMoment 0 = 1 := beta_zero _ _

theorem q48 (k : ℕ) :
    betaMoment (k+1) = ((2/3:ℚ)+k)/(2+k)*betaMoment k := q20 _ _ _

end Barry
end


/- Bivar -/
section
namespace Barry
open OMA.S_arxiv_2104_01644
noncomputable def entry (b : Bivariate) (i j : ℕ) : ℚ :=
  MvPowerSeries.coeff (Finsupp.single 0 i+Finsupp.single 1 j) b
end Barry
end


/- RobbinsProduct -/
section
open Finset
namespace Barry
open OMA.S_arxiv_2104_01644

/-- Gauss q59 at the three numerator parameters of the cubic kernel. -/
theorem q59 (j : ℕ) :
    (27:ℚ)^j*j.factorial * (∏ k ∈ range j, (2/3+(k:ℚ))) *
      (∏ k ∈ range j, (4/3+(k:ℚ))) = (3*j+1).factorial := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      prod_range_succ, prod_range_succ, show 3*(j+1)+1 = 3*j+1+1+1+1 by omega,
      Nat.factorial_succ (3*j+1+1+1), Nat.factorial_succ (3*j+1+1), Nat.factorial_succ (3*j+1)]
    push_cast
    linear_combination ((3*(j:ℚ)+4)*(3*j+3)*(3*j+2))*ih

theorem q33 (k : ℕ) :
    (∏ j ∈ range k, (2+(j:ℚ))) = (k+1).factorial := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ,ih,Nat.factorial_succ (k+1)]
    push_cast
    ring

theorem q36 (n : ℕ) : ∑ j ∈ range n, j = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ',Nat.choose_one_right]
    change n.choose 2+n=n+n.choose 2
    exact Nat.add_comm ..

/-- After scaling by the cubic change of coordinates, the single q10
determinant product is the registered alternating-sign-matrix product. -/
theorem q28 (n : ℕ) :
    (27:ℚ)^(n.choose 2) *
      (∏ j ∈ range n,
        ((j.factorial:ℚ)*(∏ k ∈ range j, (2/3+(k:ℚ)))*(∏ k ∈ range j, (4/3+(k:ℚ))))/
          (∏ k ∈ range (n+j-1), (2+(k:ℚ)))) = robbins n := by
  rw [← q36, ← Finset.prod_pow_eq_pow_sum, ← prod_mul_distrib]
  unfold robbins
  apply prod_congr rfl
  intro j hj
  have hjn := mem_range.mp hj
  rw [q33,show n+j-1+1=n+j by omega,← q59 j]
  ring

end Barry
end


/- FirstDifference -/
section
open Matrix Finset MvPowerSeries
namespace Barry
open OMA.S_arxiv_2104_01644

private noncomputable abbrev idx (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i+Finsupp.single 1 j

theorem q60 (b : Bivariate) (i j : ℕ) :
    entry (X 0*b) i j = if i=0 then 0 else entry b (i-1) j := by
  cases i with
  | zero =>
    simp only [entry,X,coeff_monomial_mul]
    rw [if_neg (by intro h; have h0 := h (0:Fin 2); simp at h0)]
    rfl
  | succ i =>
    have e : idx (i+1) j = Finsupp.single 0 1 + idx i j := by
      simp only [idx,Finsupp.single_add]; abel
    simp only [entry,show ∀ i j, Finsupp.single (0:Fin 2) i+Finsupp.single 1 j=idx i j from fun _ _ => rfl]
    rw [e, X,coeff_add_monomial_mul]
    simp [idx]

theorem q61 (b : Bivariate) (i j : ℕ) :
    entry (X 1*b) i j = if j=0 then 0 else entry b i (j-1) := by
  cases j with
  | zero =>
    simp only [entry,X,coeff_monomial_mul]
    rw [if_neg (by intro h; have h0 := h (1:Fin 2); simp at h0)]
    rfl
  | succ j =>
    have e : idx i (j+1) = Finsupp.single 1 1 + idx i j := by
      simp only [idx,Finsupp.single_add]; abel
    change coeff (idx i (j+1)) _ = _
    rw [e, X,coeff_add_monomial_mul]
    simp [entry,idx]

noncomputable def principal (b : Bivariate) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => entry b i.val j.val

private def q29 {n : ℕ} (i : Fin n) : Fin n := ⟨i.val-1, (Nat.sub_le ..).trans_lt i.isLt⟩
private def q12 (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i k => if i.val=0 then 0 else if k=q29 i then 1 else 0

private theorem q80 (n : ℕ) : (1-q12 n).det=1 := by
  have up : (1-q12 n).IsLowerTriangular := by
    intro i j h
    have hh : i.val<j.val := h
    have ne : j≠q29 i := by intro e; have z:=congrArg Fin.val e; simp [q29] at z; omega
    have ij : i≠j := by exact Fin.ne_of_lt hh
    simp [Matrix.sub_apply,q12,ne,ij]
  rw [Matrix.det_of_isLowerTriangular (M:=1-q12 n) up]
  apply Finset.prod_eq_one
  intro i _
  by_cases h : i.val=0
  · simp [Matrix.sub_apply,q12,h]
  · have ne : i≠q29 i := by intro e; have z:=congrArg Fin.val e; simp [q29] at z; omega
    simp [Matrix.sub_apply,q12,h,ne]

private theorem row (b : Bivariate) (n : ℕ) :
    principal ((1-X 0)*b) n = (1-q12 n)*principal b n := by
  rw [Matrix.sub_mul,Matrix.one_mul,sub_mul,one_mul]
  ext i j
  change coeff (idx i.val j.val) (b-X 0*b) = _
  rw [map_sub]
  change entry b _ _ - entry (X 0*b) _ _ = _
  rw [q60,Matrix.sub_apply,Matrix.mul_apply]
  by_cases h : i.val=0
  · simp [q12,h,principal]
  · simp only [q12,principal,Matrix.of_apply,if_neg h,sub_right_inj]
    rw [sum_eq_single (q29 i)]
    · simp [q29]
    · intro k _ ne; simp [ne]
    · simp

private theorem col (b : Bivariate) (n : ℕ) :
    principal ((1-X 1)*b) n = principal b n*(1-q12 n)ᵀ := by
  rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.mul_sub,Matrix.mul_one,sub_mul,one_mul]
  ext i j
  change coeff (idx i.val j.val) (b-X 1*b) = _
  rw [map_sub]
  change entry b _ _ - entry (X 1*b) _ _ = _
  rw [q61,Matrix.sub_apply,Matrix.mul_apply]
  by_cases h : j.val=0
  · simp [q12,h,principal]
  · simp only [q12,principal,Matrix.of_apply,Matrix.transpose_apply,if_neg h,sub_right_inj]
    rw [sum_eq_single (q29 j)]
    · simp [q29]
    · intro k _ ne; simp [ne]
    · simp

/-- Multiplication by one first-difference q14 in each coordinate
preserves every leading coefficient determinant of an arbitrary series. -/
theorem q18 (b : Bivariate) (n : ℕ) :
    (principal ((1-X 0)*((1-X 1)*b)) n).det = (principal b n).det := by
  rw [row,col,det_mul,det_mul,det_transpose,q80,one_mul,mul_one]

end Barry
end


/- Schur -/
section
open Matrix MvPowerSeries Finset
namespace Barry
open OMA.S_arxiv_2104_01644

private theorem q75 (i j : ℕ) :
    entry 1 i j = if i=0 ∧ j=0 then 1 else 0 := by
  rw [entry,coeff_one]
  congr 1
  apply propext
  constructor
  · intro h
    have a := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    have b := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simpa [Finsupp.single_apply] using And.intro a b
  · rintro ⟨rfl,rfl⟩; simp

private theorem q15 (f : Bivariate) (i j : ℕ) :
    entry (1-X 0*(X 1*f)) i j =
    (if i=0 ∧ j=0 then 1 else 0) -
      (if i=0 ∨ j=0 then 0 else entry f (i-1) (j-1)) := by
  change coeff _ (1-_) = _
  rw [map_sub]
  change entry 1 _ _ - entry (X 0*(X 1*f)) _ _ = _
  rw [q75,q60,q61]
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [hi,hj]

/-- Removing the leading 1 leaves the negative of the shifted coefficient matrix. -/
theorem q62 (f : Bivariate) (n : ℕ) :
    (principal (1-X 0*(X 1*f)) (n+1)).det = (-1:ℚ)^n*(principal f n).det := by
  let A := principal (1-X 0*(X 1*f)) (n+1)
  change A.det = _
  have tl : A 0 0=1 := by simp [A,principal,q15]
  have row (j : Fin (n+1)) (hj : j≠0) : A 0 j=0 := by
    simp [A,principal,q15,hj]
  have rest : A.submatrix Fin.succ (0 : Fin (n+1)).succAbove = -principal f n := by
    ext i j
    simp [A,principal,Matrix.submatrix_apply,q15]
  rw [Matrix.det_succ_row_zero, sum_eq_single 0]
  · rw [rest,Matrix.det_neg]
    simp [tl]
  · intro j _ hj; rw [row j hj]; ring
  · simp

/-- The rational numerator leaves a one-dimensional leading block after
first differences in both variables. The series k is the reciprocal denominator. -/
theorem q39 (b k : Bivariate)
    (hd : let x : Bivariate := X 0; let y : Bivariate := X 1;
      (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*b=1+x*y)
    (hk : let x : Bivariate := X 0; let y : Bivariate := X 1;
      (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*k=1) (n : ℕ) :
    (principal b (n+1)).det = (-1:ℚ)^n*(principal k n).det := by
  let x : Bivariate := X 0
  let y : Bivariate := X 1
  let d := 1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2
  change d*b=1+x*y at hd
  change d*k=1 at hk
  have hu : IsUnit d := isUnit_iff_exists_inv.mpr ⟨k,hk⟩
  have eq : (1-x)*((1-y)*b) = 1-x*(y*k) := by
    apply hu.mul_left_cancel
    calc
      d*((1-x)*((1-y)*b)) = (1-x)*(1-y)*(d*b) := by ring
      _ = d*(1-x*(y*k)) := by
        rw [hd]
        dsimp only [d] at hk ⊢
        linear_combination x*y*hk
  rw [← q18 b (n+1)]
  change (principal ((1-x)*((1-y)*b)) (n+1)).det = _
  rw [eq]
  exact q62 k n

end Barry
end


/- SignedSchur -/
section
namespace Barry
open OMA.S_arxiv_2104_01644 Matrix Finset MvPowerSeries

/-- The registered sign multiplies q5 j by (-1)^j. -/
theorem signed_principal (b : Bivariate) (m : ℕ) :
    (Matrix.of (fun i j : Fin m => signedEntry b i.val j.val)).det =
      (-1 : ℚ)^(m.choose 2) * (principal b m).det := by
  have triangle (k : ℕ) : ∑ j ∈ range k, j = k.choose 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ', Nat.choose_one_right]
      exact Nat.add_comm _ _
  calc
    _ = (∏ j : Fin m, (-1 : ℚ)^j.val) * (principal b m).det :=
      det_mul_row (fun j : Fin m => (-1 : ℚ)^j.val) (principal b m)
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun j => j), triangle]

/-- The q5 sign and the Schur sign remove the reciprocal kernel's sign. -/
theorem q63 (b k : Bivariate)
    (hd : let x : Bivariate := X 0; let y : Bivariate := X 1;
      (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*b=1+x*y)
    (hk : let x : Bivariate := X 0; let y : Bivariate := X 1;
      (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*k=1)
    (n : ℕ) (kernel_det : (principal k n).det = (-1:ℚ)^(n.choose 2) * robbins n) :
    (Matrix.of (fun i j : Fin (n+1) => signedEntry b i.val j.val)).det = robbins n := by
  have triangle : (n+1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ',Nat.choose_one_right]
  rw [signed_principal, q39 b k hd hk n, kernel_det, triangle,
    ← mul_assoc ((-1:ℚ)^n), ← pow_add, ← mul_assoc, ← mul_pow]
  norm_num

end Barry
end


/- RobbinsDescent -/
section
namespace Barry
open OMA.S_arxiv_2104_01644 Matrix MvPowerSeries

/-- The rational denominator descends through extension of scalars to ℂ. -/
theorem q53 (K : Bivariate) (hk : BarryMobius.denominator*K=1) (n : ℕ)
    (chart : ∀ L : MvPowerSeries (Fin 2) ℂ, BarryMobius.denominator*L=1 →
      (Matrix.of fun i j : Fin n => BarryRiordan.entry L i.val j.val).det =
      (-27:ℂ)^(n.choose 2)*(Matrix.of fun i j : Fin n => (betaMoment (i.val+j.val):ℂ)).det)
    (betaEval : (Matrix.of fun i j : Fin n => betaMoment (i.val+j.val)).det =
      ∏ j ∈ Finset.range n,(j.factorial:ℚ)*q6 (2/3) j*q6 (4/3) j/q6 2 (n+j-1)) :
    (principal K n).det = (-1:ℚ)^(n.choose 2)*robbins n := by
  let L := map (Rat.castHom ℂ) K
  have hL : BarryMobius.denominator*L=1 := by
    have e := congrArg (map (σ:=Fin 2) (Rat.castHom ℂ)) hk
    simpa [BarryMobius.denominator,L] using e
  have e := chart L hL
  let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => betaMoment (i.val+j.val)
  have hs : (principal K n).map ((↑) : ℚ → ℂ) =
      Matrix.of (fun i j : Fin n => BarryRiordan.entry L i.val j.val) := by
    ext i j
    change _ = coeff _ (map (Rat.castHom ℂ) K)
    rw [coeff_map]
    rfl
  have hb : A.map ((↑) : ℚ → ℂ) =
      Matrix.of (fun i j : Fin n => (betaMoment (i.val+j.val):ℂ)) := rfl
  rw [← hs,← hb,← Rat.cast_det,← Rat.cast_det] at e
  have qr : (principal K n).det = (-27:ℚ)^(n.choose 2)*A.det := by exact_mod_cast e
  rw [qr,show (-27:ℚ)=(-1)*27 by norm_num,mul_pow,mul_assoc]
  congr 1
  rw [show A.det = _ from betaEval]
  exact q28 n

theorem q24 : ∃ K : Bivariate, BarryMobius.denominator*K=1 := by
  let d : Bivariate := BarryMobius.denominator
  exact ⟨invOfUnit d 1, mul_invOfUnit d 1 (by simp [d,BarryMobius.denominator])⟩

/-- Simultaneous coefficient data for both of Barry's registered claims. -/
theorem q40
    (evalK : ∀ K : Bivariate, BarryMobius.denominator*K=1 → ∀ n,
      (principal K n).det=(-1:ℚ)^(n.choose 2)*robbins n) :
    ∃ b : Bivariate, (let x : Bivariate := X 0; let y : Bivariate := X 1;
      (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*b=1+x*y) ∧
      (∀ n : ℕ, (Matrix.of (fun i j : Fin (n+1) => signedEntry b i.val j.val)).det=robbins n) := by
  obtain ⟨K,hK⟩ := q24
  let x : Bivariate := X 0
  let y : Bivariate := X 1
  let b := (1+x*y)*K
  have d : 1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2=BarryMobius.denominator := by
    simp only [BarryMobius.denominator,x,y]; ring
  have h : (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*b=1+x*y := by
    dsimp only [b]; rw [d,mul_left_comm,hK,mul_one]
  refine ⟨b,h,fun n => q63 b K h ?_ n (evalK K hK n)⟩
  change (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*K=1
  rwa [d]

end Barry
end


/- DividedHankel -/
section
/-! The bivariate divided-difference identity for the Hankel coefficient matrix. -/

namespace BarryHankel

variable {R : Type*} [CommRing R]

/-- The coefficient at (i,j) is the coefficient of order i+j in H. -/
noncomputable def kernel (H : PowerSeries R) : MvPowerSeries (Fin 2) R :=
  fun d => PowerSeries.coeff (d 0+d 1) H

@[simp] theorem coeff_kernel (H : PowerSeries R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (kernel H) = PowerSeries.coeff (d 0+d 1) H := rfl

private theorem q89 (d : Fin 2 →₀ ℕ) : d=Finsupp.single 0 (d 0) ↔ d 1=0 := by
  constructor
  · intro h; simpa using DFunLike.congr_fun h 1
  · intro h; ext i; fin_cases i <;> simp [h]

private theorem q90 (d : Fin 2 →₀ ℕ) : d=Finsupp.single 1 (d 1) ↔ d 0=0 := by
  constructor
  · intro h; simpa using DFunLike.congr_fun h 0
  · intro h; ext i; fin_cases i <;> simp [h]

theorem divided_difference (H : PowerSeries R) :
    let x : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    (x-y)*kernel H = PowerSeries.subst x (PowerSeries.X*H) -
      PowerSeries.subst y (PowerSeries.X*H) := by
  dsimp only
  rw [sub_mul]
  apply MvPowerSeries.ext
  intro d
  simp only [map_sub, PowerSeries.coeff_subst_single, q89, q90]
  simp only [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
    Finsupp.single_le_iff, one_mul, coeff_kernel, Finsupp.tsub_apply]
  rcases h0 : d 0 with _ | i <;> rcases h1 : d 1 with _ | j <;>
    simp [PowerSeries.coeff_succ_X_mul, Nat.succ_add, Nat.add_assoc]

end BarryHankel
end


/- RiordanMultiplier -/
section
namespace BarryRiordan
open Finset
variable {R : Type*} [CommRing R]

/-- The bivariate Cauchy product in ordinary pairs of natural q84. -/
theorem q76 (B C : MvPowerSeries (Fin 2) R) (i j : ℕ) :
    entry (B*C) i j =
      ∑ k ∈ range (i+1), ∑ l ∈ range (j+1), entry B k l * entry C (i-k) (j-l) := by
  classical
  have components {a b : Fin 2 →₀ ℕ} (h : a+b=xy i j) :
      a 0 + b 0=i ∧ a 1+b 1=j := by
    exact ⟨by simpa using DFunLike.congr_fun h (0:Fin 2),
      by simpa using DFunLike.congr_fun h (1:Fin 2)⟩
  have second {a b : Fin 2 →₀ ℕ} (h : a+b=xy i j) :
      xy (i-a 0) (j-a 1)=b := by
    obtain ⟨h0,h1⟩ := components h
    ext t
    fin_cases t <;> simp <;> omega
  simp only [entry, MvPowerSeries.coeff_mul]
  rw [← Finset.sum_product']
  apply Finset.sum_bij' (fun ab _ => (ab.1 0,ab.1 1))
    (fun kl _ => (xy kl.1 kl.2, xy (i-kl.1) (j-kl.2)))
  · rintro ⟨a,b⟩ h
    obtain ⟨h0,h1⟩ := components (by simpa using h)
    simp
    omega
  · rintro ⟨k,l⟩ h
    simp at h
    simp
    ext t
    fin_cases t <;> simp <;> omega
  · rintro ⟨a,b⟩ h
    exact Prod.ext (q38 _) (second (by simpa using h))
  · rintro ⟨k,l⟩ h
    simp
  · rintro ⟨a,b⟩ h
    simp [q38, second (by simpa using h)]

/-- Multiplication by independent univariate factors with constant coefficient
one preserves all leading principal minors. -/
theorem q23 (B : MvPowerSeries (Fin 2) R) (a b : PowerSeries R)
    (ha : PowerSeries.constantCoeff a = 1) (hb : PowerSeries.constantCoeff b = 1) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => entry (B * (q1 0 a * q1 1 b)) i.val j.val)).det =
      (Matrix.of (fun i j : Fin n => entry B i.val j.val)).det := by
  have eq (i j : ℕ) : entry (B * (q1 0 a * q1 1 b)) i j =
      q19 (q5 a PowerSeries.X) (entry B) (q5 b PowerSeries.X) i j := by
    rw [q76]
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro l hl
    simp only [entry, q34]
    simp only [q5, PowerSeries.coeff_mul_X_pow', if_pos (show k ≤ i by simpa using hk),
      if_pos (show l ≤ j by simpa using hl)]
    ring
  simp_rw [eq]
  exact q43 (entry B) a _ b _ ha (by simp) (by simp) hb (by simp) (by simp) n

end BarryRiordan
end


/- RiordanScaled -/
section
namespace BarryRiordan
open Finset PowerSeries
variable {R : Type*} [CommRing R]

theorem q30 {U : PowerSeries R} (hU : constantCoeff U=0) (n : ℕ) :
    (Matrix.of (fun i k : Fin n => q5 1 U i.val k.val)).det =
      (coeff 1 U)^(n.choose 2) := by
  rw [Matrix.det_of_isLowerTriangular]
  · obtain ⟨u,rfl⟩ := X_dvd_iff.mpr hU
    simp only [Matrix.of_apply, q5, one_mul, mul_pow, coeff_X_pow_mul',
      le_refl, if_true, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow]
    rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i) n, sum_range_id,
      Nat.choose_two_right]
    have h : coeff 1 (X*u) = constantCoeff u := by
      simp [← coeff_zero_eq_constantCoeff, coeff_succ_X_mul]
    rw [h]
  · intro i k hik
    simpa [q5] using q13 hU (i:=i.val) (k:=k.val) hik

/-- Separate substitutions with arbitrary (possibly noninvertible) slopes.
The size-n determinant is scaled by the product of the slopes to choose(n,2). -/
theorem q44 (B : MvPowerSeries (Fin 2) R) {U V : PowerSeries R}
    (hU : constantCoeff U=0) (hV : constantCoeff V=0) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => entry (MvPowerSeries.subst (q0 U V) B) i.val j.val)).det =
      (coeff 1 U * coeff 1 V)^(n.choose 2) *
      (Matrix.of (fun i j : Fin n => entry B i.val j.val)).det := by
  have tri {W : PowerSeries R} (hw : constantCoeff W=0) (i k : ℕ) (h : i<k) :
      q5 1 W i k = 0 := by simpa [q5] using q13 hw h
  simp_rw [q26 B hU hV]
  rw [q22 _ _ _ (tri hU) (tri hV), Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, q30 hU, q30 hV, mul_pow]
  ring

theorem q54 (B : MvPowerSeries (Fin 2) R) {U : PowerSeries R}
    (hU : constantCoeff U=0) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => entry (MvPowerSeries.subst (q0 U U) B) i.val j.val)).det =
      ((coeff 1 U)^2)^(n.choose 2) *
      (Matrix.of (fun i j : Fin n => entry B i.val j.val)).det := by
  simpa [pow_two] using q44 B hU hU n

end BarryRiordan
end


/- MobiusKernel -/
section
namespace BarryMobius
open PowerSeries BarryRiordan

noncomputable def q11 (J : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => 3 * coeff (k+1) J

theorem q86 (J : PowerSeries ℂ) (hJ : constantCoeff J=1) :
    X*q11 J = 3*(J-1) := by
  ext n
  rcases n with _ | n
  · simp [coeff_zero_eq_constantCoeff,hJ]
  · rw [show (3 : PowerSeries ℂ) = C 3 from (map_ofNat (C (R:=ℂ)) 3).symm,coeff_C_mul]
    simp [q11,coeff_succ_X_mul,coeff_one]

theorem q57 (J : PowerSeries ℂ) (hJ : constantCoeff J=1) (cube : J^3=1+X) :
    ((q1 0 J)^2+q1 0 J*q1 1 J+(q1 1 J)^2)*BarryHankel.kernel (q11 J)=3 := by
  let x := MvPowerSeries.X (R:=ℂ) (0:Fin 2)
  let y := MvPowerSeries.X (R:=ℂ) (1:Fin 2)
  let a := q1 (R:=ℂ) 0 J
  let b' := q1 (R:=ℂ) 1 J
  have first := BarryHankel.divided_difference (q11 J)
  dsimp only at first
  have asub (s : Fin 2) (W : PowerSeries ℂ) : PowerSeries.subst (MvPowerSeries.X s) W=q1 s W := by
    rw [q1,coe_substAlgHom]
  rw [asub,asub] at first
  rw [q86 J hJ] at first
  simp only [map_mul,map_sub,map_one,map_ofNat] at first
  change (x-y)*_=3*(a-1)-3*(b'-1) at first
  have cubes (s : Fin 2) : (q1 s J)^3=1+MvPowerSeries.X s := by
    rw [←map_pow,cube,map_add,map_one,q70]
  have diff : a^3-b'^3=x-y := by
    dsimp only [a,b',x,y]
    rw [cubes,cubes]
    ring
  have nz : x-y≠0 := sub_ne_zero.mpr fun eq =>
    (by decide : (0:Fin 2)≠1) (MvPowerSeries.X_inj.mp eq)
  apply mul_left_cancel₀ nz
  change (x-y)*((a^2+a*b'+b'^2)*_)=_
  linear_combination (a^2+a*b'+b'^2)*first + 3*diff

theorem q64 (J : PowerSeries ℂ) (s : Fin 2) :
    MvPowerSeries.subst (q0 V V) (q1 s J)=q1 s (PowerSeries.subst V J) := by
  have h := q3 V_zero V_zero
  have hv : PowerSeries.HasSubst V := HasSubst.of_constantCoeff_zero' V_zero
  simp only [q1, PowerSeries.coe_substAlgHom]
  conv_lhs => rw [PowerSeries.subst_def]
  rw [MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (S:=ℂ) s).const h]
  simp only [MvPowerSeries.subst_X h]
  change PowerSeries.subst (q0 V V s) J = PowerSeries.subst (MvPowerSeries.X s) (PowerSeries.subst V J)
  rw [PowerSeries.subst_comp_subst_apply hv (PowerSeries.HasSubst.X s)]
  have : q0 V V s = q1 s V := by fin_cases s <;> simp [q0]
  rw [this,q1,coe_substAlgHom]

/-- A simultaneous Möbius change of both axes expresses the rational inverse kernel using
the cubic-root divided difference. Both denominator factors are unipotent multipliers. -/
theorem q81 (J : PowerSeries ℂ) (hJ : constantCoeff J=1) (cube : J^3=1+X)
    (comp : PowerSeries.subst V J=U) (K : MvPowerSeries (Fin 2) ℂ) (hK : denominator*K=1) :
    MvPowerSeries.subst (q0 V V) (BarryHankel.kernel (q11 J)) =
      K*(q1 0 (d^2)*q1 1 (d^2)) := by
  let f := MvPowerSeries.substAlgHom (R:=ℂ) (q3 V_zero V_zero)
  have h := congrArg f (q57 J hJ cube)
  simp only [map_add,map_mul,map_pow,map_ofNat] at h
  simp only [f, MvPowerSeries.coe_substAlgHom,q64,comp] at h
  let F := (q1 0 U)^2+q1 0 U*q1 1 U+(q1 1 U)^2
  have const_axis (s : Fin 2) : MvPowerSeries.constantCoeff (q1 s U)=1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,q9]
    simp [coeff_zero_eq_constantCoeff]
  have nz : F ≠ 0 := by
    intro e
    have eq := congrArg MvPowerSeries.constantCoeff e
    simp [F,const_axis] at eq
    norm_num at eq
  apply mul_left_cancel₀ nz
  rw [show F*(MvPowerSeries.subst (q0 V V) (BarryHankel.kernel (q11 J))) = 3 from h, map_pow, map_pow]
  calc
    3 = (3*denominator)*K := by rw [mul_assoc,hK,mul_one]
    _ = _ := by rw [←q85]; dsimp [F]; ring

end BarryMobius
end


/- ThirdRoot -/
section
/-! The q88 formal cube root of `1+X` with constant term one. -/

namespace Barry
open PowerSeries

noncomputable def thirdRoot : PowerSeries ℂ := binomialSeries ℂ (1/3 : ℚ)

@[simp] theorem thirdRoot_constant : thirdRoot.constantCoeff = 1 := by simp [thirdRoot]

theorem thirdRoot_cube : thirdRoot^3 = 1+X := by
  rw [thirdRoot, pow_succ, pow_two, ← binomialSeries_add, ← binomialSeries_add,
    show (1/3 : ℚ)+1/3+1/3 = ((1:ℕ):ℚ) by norm_num, binomialSeries_nat, pow_one]

private theorem q65 (x : ℚ) (k : ℕ) :
    ((k:ℚ)+1)*Ring.choose x (k+1) = Ring.choose x k*(x-k) := by
  simpa [nsmul_eq_mul, Nat.choose_succ_self_right, Ring.choose_one_right] using
    (Ring.choose_smul_choose x (n:=k+1) (k:=k) (by omega))

private theorem q45 (k : ℕ) :
    3*Ring.choose (1/3:ℚ) (k+1) = (-1:ℚ)^k * betaMoment k := by
  induction k with
  | zero => norm_num [Ring.choose_one_right]
  | succ k ih =>
    rw [q48,pow_succ]
    have h := q65 (1/3:ℚ) (k+1)
    push_cast at h
    have hp : (2:ℚ)+k ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    calc
      _ = 3*(((k:ℚ)+1+1)*Ring.choose (1/3:ℚ) (k+1+1)) := by ring
      _ = -(2/3+(k:ℚ))*(3*Ring.choose (1/3:ℚ) (k+1)) := by rw [h]; ring
      _ = -(2/3+(k:ℚ))*((-1:ℚ)^k * betaMoment k) := by rw [ih]
      _ = _ := by field_simp [hp]

theorem q49 (k : ℕ) :
    3 * PowerSeries.coeff (k+1) thirdRoot = (-1:ℂ)^k * (betaMoment k : ℂ) := by
  rw [thirdRoot,binomialSeries_coeff,Algebra.smul_def,mul_one]
  have h := congrArg (algebraMap ℚ ℂ) (q45 k)
  have hc (a : ℚ) : (algebraMap ℚ ℂ) a = (a : ℂ) := by
    simpa only [Rat.cast_id] using (map_ratCast (algebraMap ℚ ℂ) a)
  simp only [map_mul,map_ofNat,map_pow,map_neg,map_one] at h
  rw [hc (betaMoment k)] at h
  exact h

theorem thirdRoot_subst_cube (U : PowerSeries ℂ) (hU : U.constantCoeff=1) :
    thirdRoot.subst (U^3-1) = U := by
  let F := U^3-1
  have fz : PowerSeries.constantCoeff F = 0 := by simp [F,hU]
  have fs : HasSubst F := HasSubst.of_constantCoeff_zero fz
  let V : PowerSeries ℂ := thirdRoot.subst F
  have oneSub : (1 : PowerSeries ℂ).subst F = 1 := by
    rw [← coe_substAlgHom fs, map_one]
  have v3 : V^3 = U^3 := by
    dsimp only [V]
    rw [← subst_pow fs, thirdRoot_cube, subst_add fs, oneSub, subst_X fs]
    dsimp [F]
    ring
  have vz : V.constantCoeff = 1 := by
    have h := constantCoeff_subst_eq_zero fz (thirdRoot-1)
      (show (thirdRoot-1).constantCoeff=0 by simp)
    rw [subst_sub fs,oneSub,map_sub,map_one] at h
    exact sub_eq_zero.mp h
  have pair : (V-U)*(V^2+V*U+U^2)=0 := by
    calc
      _ = V^3-U^3 := by ring
      _ = 0 := sub_eq_zero.mpr v3
  have nonzero : V^2 + V*U + U^2 ≠ 0 := by
    intro h
    have h' := congrArg PowerSeries.constantCoeff h
    simp [map_add,map_mul,map_pow,vz,hU] at h'
    norm_num at h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp pair).resolve_right nonzero)


end Barry
end


/- ThirdDet -/
section
namespace Barry

/-- The signs on the shifted cube-root coefficients split between the row
and q5 q84, so their product in every determinant term is one. -/
theorem det_signed_beta (n : ℕ) :
    (Matrix.of (fun i j : Fin n =>
      3 * PowerSeries.coeff (i.val+j.val+1) thirdRoot)).det =
    (Matrix.of (fun i j : Fin n => (betaMoment (i.val+j.val) : ℂ))).det := by
  let s (i : Fin n) := (-1 : ℂ)^i.val
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => (betaMoment (i.val+j.val) : ℂ)
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => s j * A i j
  have entry : Matrix.of (fun i j : Fin n =>
      3 * PowerSeries.coeff (i.val+j.val+1) thirdRoot) =
      Matrix.of (fun i j : Fin n => s i * B i j) := by
    ext i j
    simp only [Matrix.of_apply, q49, pow_add, s, B, A]
    ring
  have pair : (∏ i, s i)*(∏ i, s i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    dsimp only [s]
    rw [← mul_pow]
    norm_num
  rw [entry, Matrix.det_mul_column s B]
  change (∏ i, s i) * (Matrix.of (fun i j => s j * A i j)).det = A.det
  rw [Matrix.det_mul_row s A, ← mul_assoc, pair, one_mul]


end Barry
end


/- MobiusDet -/
section
namespace BarryMobius
open BarryRiordan PowerSeries

/-- Coefficient determinant of the reciprocal of Barry's factored rational denominator.
The cubic Möbius coordinate has squared q51 -27. -/
theorem det_inverse (K : MvPowerSeries (Fin 2) ℂ) (hK : denominator*K=1) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => entry K i.val j.val)).det =
      (-27:ℂ)^(n.choose 2) *
        (Matrix.of (fun i j : Fin n => (Barry.betaMoment (i.val+j.val):ℂ))).det := by
  let B := BarryHankel.kernel (q11 Barry.thirdRoot)
  have h := q81 Barry.thirdRoot Barry.thirdRoot_constant Barry.thirdRoot_cube
    (Barry.thirdRoot_subst_cube U q69) K hK
  have s := q54 B V_zero n
  change MvPowerSeries.subst (q0 V V) B =_ at h
  rw [h, q23 _ _ _ (by simp) (by simp),q79,q77] at s
  have entries (i j : ℕ) : entry B i j=3*coeff (i+j+1) Barry.thirdRoot := by
    simp [entry,B,BarryHankel.coeff_kernel,q11]
  simp_rw [entries] at s
  rw [Barry.det_signed_beta] at s
  exact s

end BarryMobius
end


/- BetaEliminate -/
section
namespace Barry

noncomputable def q7 (a b : ℚ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => q10 a b (i.val+j.val)

private theorem q82 (a b : ℚ) (hb : 0<b) (i j : ℕ) :
    q10 a b (i+j+2) - (a+i)/(b+i)*q10 a b (i+j+1) =
    (a*(b-a)/(b*(b+1))/(b+i)) *
      (((j:ℚ)+1)*q10 (a+1) (b+2) (i+j)) := by
  have e : q10 a b (i+j+1)/(b+((i:ℚ)+j)+1) =
      a/(b*(b+1))*q10 (a+1) (b+2) (i+j) := by
    rw [q10, q10, q2, q2]
    have h : q6 (b+1) (i+j) * (b + ((i:ℚ)+j) + 1) = (b+1)*q6 (b+2) (i+j) := by
      convert (q8 (b+1) (i+j)).symm.trans (q2 (b+1) (i+j)) using 1 <;>
        push_cast <;> ring_nf
    have hden := (q27 (a:=b+1) (by positivity) (i+j)).ne'
    have hden' := (q27 (a:=b+2) (by positivity) (i+j)).ne'
    field_simp
    linear_combination (a * q6 (a+1) (i+j)) * (-h)
  rw [show i+j+2=(i+j+1)+1 by omega, q20 a b (i+j+1)]
  push_cast
  calc
    _ = (b-a)/(b+i)*((j:ℚ)+1)*(q10 a b (i+j+1)/(b+(i+j)+1)) := by
      field_simp; ring
    _ = _ := by rw [e]; ring

/-- Eliminate the first q5 using consecutive rows. The interior minor
is a diagonal row and q5 scaling of the matrix at (a+1,b+2). -/
theorem q58 (a b : ℚ) (hb : 0<b) (n : ℕ) :
    (q7 a b (n+1)).det =
      (∏ i : Fin n, a*(b-a)/(b*(b+1))/(b+(i:ℕ))) *
      (∏ j : Fin n, (((j:ℕ):ℚ)+1)) * (q7 (a+1) (b+2) n).det := by
  let A := q7 a b (n+1)
  let c (i : Fin n) : ℚ := (a+i.val)/(b+i.val)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
    Fin.cases (A 0) fun i j => A i.succ j - c i*A i.castSucc j
  have he : A.det = B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_pred c (fun _ => rfl) fun i j => by
      change _ = (_ - _) + _
      ring
  have hm (i : Fin n) : B i.succ 0 = 0 := by
    change q10 a b ((i.val+1)+0) - (a+i.val)/(b+i.val)*q10 a b (i.val+0) = 0
    simp [q20]
  have h00 : B 0 0 = 1 := beta_zero a b
  have reduced : B.det = (B.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [hm, h00]
  let r (i : Fin n) : ℚ := a*(b-a)/(b*(b+1))/(b+i.val)
  let v (j : Fin n) : ℚ := j.val+1
  have lower : B.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j => r i * (Matrix.of (fun i j => v j * q7 (a+1) (b+2) n i j)) i j) := by
    ext i j
    change q10 a b ((i.val+1)+(j.val+1)) - _*q10 a b (i.val+(j.val+1)) = _
    rw [show (i.val+1)+(j.val+1)=i.val+j.val+2 by omega,
      show i.val+(j.val+1)=i.val+j.val+1 by omega]
    exact q82 a b hb i j
  change A.det=_
  rw [he, reduced, lower, Matrix.det_mul_column, Matrix.det_mul_row, mul_assoc]

end Barry
end


/- BetaHankel -/
section
namespace Barry

private def q14 (n : ℕ) (a b : ℚ) (j : ℕ) : ℚ :=
  (j.factorial:ℚ)*q6 a j*q6 (b-a) j/q6 b (n+j-1)

private theorem q55 (n j : ℕ) (hj : j<n) (a b : ℚ) (hb : 0<b) :
    q14 (n+1) a b (j+1) =
      (a*(b-a)/(b*(b+1)))*((j:ℚ)+1)*q14 n (a+1) (b+2) j := by
  unfold q14
  rw [show n+1+(j+1)-1 = (n+j-1+1)+1 by omega, q2 b,
    q2 (b+1), q2 a, q2 (b-a),
    show (b+1)+1=b+2 by ring, show b+2-(a+1)=(b-a)+1 by ring,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have h := (q27 (a:=b+2) (by positivity) (n+j-1)).ne'
  field_simp

/-- The finite Hankel determinant of the q10 q11 (a)_k/(b)_k.
Only b > 0 is needed: the numerator parameters may be arbitrary. -/
theorem q50 (n : ℕ) (a b : ℚ) (hb : 0<b) :
    (q7 a b n).det =
      ∏ j ∈ Finset.range n,
        (j.factorial:ℚ)*q6 a j*q6 (b-a) j/q6 b (n+j-1) := by
  change _ = ∏ j ∈ Finset.range n, q14 n a b j
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [q58 a b hb n, ih _ _ (by positivity), Finset.prod_range_succ']
    have posfac : (∏ j ∈ Finset.range n, q14 (n+1) a b (j+1)) =
        ∏ j ∈ Finset.range n,
          (a*(b-a)/(b*(b+1)))*((j:ℚ)+1)*q14 n (a+1) (b+2) j :=
      Finset.prod_congr rfl fun j hj => q55 n j (Finset.mem_range.mp hj) a b hb
    rw [posfac]
    have first : q14 (n+1) a b 0 = 1/q6 b n := by simp [q14]
    rw [first, Fin.prod_univ_eq_prod_range (fun i => a*(b-a)/(b*(b+1))/(b+(i:ℕ))) n,
      Fin.prod_univ_eq_prod_range (fun j => (j:ℚ)+1) n]
    simp only [Finset.prod_mul_distrib, q6, div_eq_mul_inv, one_mul, Finset.prod_inv_distrib]
    ring

theorem q25 (n : ℕ) :
    (Matrix.of fun i j : Fin n => betaMoment (i.val+j.val)).det =
      ∏ j ∈ Finset.range n,
        (j.factorial:ℚ)*q6 (2/3) j*q6 (4/3) j/q6 2 (n+j-1) := by
  simpa only [q7, betaMoment, show (2:ℚ)-2/3=4/3 by norm_num] using
    q50 n (2/3) 2 (by norm_num)

end Barry
end


/- KernelComplete -/
section
namespace Barry
open OMA.S_arxiv_2104_01644 Matrix MvPowerSeries

/-- The inverse bivariate kernel has the signed Robbins determinant in every size. -/
theorem q56 (K : Bivariate) (hk : BarryMobius.denominator*K=1) (n : ℕ) :
    (principal K n).det = (-1:ℚ)^(n.choose 2)*robbins n :=
  q53 K hk n (fun L hL => BarryMobius.det_inverse L hL n) (q25 n)

/-- The bivariate coefficient determinant in the registered statement. -/
theorem full_second :
    ∃ b : Bivariate, (let x : Bivariate := X 0; let y : Bivariate := X 1;
      (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*b=1+x*y) ∧
      (∀ n : ℕ, (Matrix.of (fun i j : Fin (n+1) => signedEntry b i.val j.val)).det=robbins n) :=
  q40 q56

end Barry
end


/- ResidueDual -/
section
namespace BarryReversion
open PowerSeries
open scoped PowerSeries


private theorem q66 (z : (PowerSeries ℚ)) (n k : ℕ) :
    coeff (k+n) (X^k*z) = coeff n z := by
  rw [Nat.add_comm k n,coeff_X_pow_mul]

private theorem q16 {a g : (PowerSeries ℚ)} (inv : a*g=1) (k : ℕ) :
    a^k*g^k=1 := by rw [←mul_pow,inv,one_pow]

/-- Pairing the derivative of a power of X/g against g^N kills every
subdiagonal entry of the change-of-variable matrix. -/
theorem q71 {a g : (PowerSeries ℚ)} (inv : a*g=1) (k r : ℕ) :
    coeff (k+(r+1)) ((PowerSeries.derivative ℚ) ((X*a)^(k+1))*g^(k+r+2))=0 := by
  have dinv : (PowerSeries.derivative ℚ) a * g + a * (PowerSeries.derivative ℚ) g=0 := by
    simpa [Derivation.leibniz, mul_comm, add_comm] using congrArg (PowerSeries.derivative ℚ) inv
  have deriv : g^2 * (PowerSeries.derivative ℚ) a = -(PowerSeries.derivative ℚ) g := by
    linear_combination g*dinv - (PowerSeries.derivative ℚ) g*inv
  have eq : (PowerSeries.derivative ℚ) ((X*a)^(k+1))*g^(k+r+2) =
      X^k * (C ((k:ℚ)+1) *
          (g^(r+1) - X*(g^r*(PowerSeries.derivative ℚ) g))) := by
    have ak := q16 inv k
    rw [derivative_pow, Nat.add_sub_cancel, mul_pow, Derivation.leibniz,
      derivative_X,smul_eq_mul,smul_eq_mul]
    rw [show (g^(k+r+2))=g^k*g^r*g^2 by simp [pow_add,mul_assoc]]
    have hC : (C ((k:ℚ)+1):(PowerSeries ℚ))=((k:ℕ):(PowerSeries ℚ))+1 := by simp
    rw [hC,Nat.cast_add,Nat.cast_one]
    calc
      _ = X^k * ((k:(PowerSeries ℚ))+1) * (a^k*g^k) *
        (g^r * ((g*a)*g + X*(g^2*(PowerSeries.derivative ℚ) a))) := by ring
      _ = _ := by rw [ak,deriv,show g*a=1 from (mul_comm _ _).trans inv,pow_succ]; ring
  rw [eq,q66,coeff_C_mul,map_sub,
    show X*(g^r*(PowerSeries.derivative ℚ) g)=(X:(PowerSeries ℚ))^1*(g^r*(PowerSeries.derivative ℚ) g) by simp,coeff_X_pow_mul']
  simp only [if_pos (show 1 ≤ r+1 by omega),Nat.add_sub_cancel]
  have diff := coeff_derivative (g^(r+1)) r
  rw [derivative_pow,Nat.add_sub_cancel,
    show (((r+1:ℕ):(PowerSeries ℚ))*g^r*(PowerSeries.derivative ℚ) g)=(C ((r:ℚ)+1):(PowerSeries ℚ))*(g^r*(PowerSeries.derivative ℚ) g) by simp [mul_assoc],coeff_C_mul] at diff
  have hr : (r:ℚ)+1 ≠ 0 := by positivity
  have same : coeff (r+1) (g^(r+1))=coeff r (g^r*(PowerSeries.derivative ℚ) g) := by
    apply (mul_left_cancel₀ hr)
    simpa [mul_comm] using diff.symm
  simp [same]

/-- The diagonal entry equals the order N. -/
theorem q72 {a g : (PowerSeries ℚ)} (inv : a*g=1) (k : ℕ) :
    coeff k ((PowerSeries.derivative ℚ) ((X*a)^(k+1))*g^(k+1))=k+1 := by
  have ak := q16 inv k
  have eq : (PowerSeries.derivative ℚ) ((X*a)^(k+1))*g^(k+1) =
      X^k*(C ((k:ℚ)+1)*(1+X*((PowerSeries.derivative ℚ) a*g))) := by
    rw [derivative_pow,Nat.add_sub_cancel,mul_pow,Derivation.leibniz,derivative_X,
      smul_eq_mul,smul_eq_mul,pow_succ g]
    have hC : (C ((k:ℚ)+1):(PowerSeries ℚ))=((k:ℕ):(PowerSeries ℚ))+1 := by simp
    rw [hC,Nat.cast_add,Nat.cast_one]
    calc
      _ = X^k*((k:(PowerSeries ℚ))+1)*(a^k*g^k)*(a*g+X*((PowerSeries.derivative ℚ) a*g)) := by ring
      _ = _ := by rw [ak,inv]; ring
  rw [eq,coeff_X_pow_mul',if_pos (le_refl k),Nat.sub_self]
  simp

end BarryReversion
end


/- Reversion -/
section
namespace BarryReversion
open PowerSeries Finset
open scoped PowerSeries

private theorem q41 (h a : (PowerSeries ℚ)) (d n : ℕ) (dn : d≤n) :
    coeff d (h.subst (X*a))=∑ k ∈ range (n+1), coeff k h * coeff d ((X*a)^k) := by
  rw [coeff_subst' (.of_constantCoeff_zero' (by simp))]
  apply finsum_eq_sum_of_support_subset
  intro k hsupport
  by_contra! bad
  have lt : d<k := by have := not_lt.mp (fun e => bad (mem_range.mpr e)); omega
  have z : coeff d ((X*a)^k)=0 := by rw [mul_pow,coeff_X_pow_mul',if_neg lt.not_ge]
  exact hsupport (by simp [z])

private theorem q31 (h a v : (PowerSeries ℚ)) (n : ℕ) :
    coeff n (h.subst (X*a)*v)=∑ k ∈ range (n+1), coeff k h * coeff n ((X*a)^k*v) := by
  let T : (PowerSeries ℚ) := ∑ k ∈ range (n+1), C (coeff k h)*(X*a)^k
  have same : coeff n (h.subst (X*a)*v)=coeff n (T*v) := by
    rw [coeff_mul,coeff_mul]
    refine sum_congr rfl fun ⟨d,j⟩ hm => ?_
    have dj := mem_antidiagonal.mp hm
    rw [q41 h a d n (by omega)]
    dsimp only [T]
    simp [map_sum,coeff_C_mul]
  rw [same]
  dsimp only [T]
  rw [sum_mul,map_sum]
  simp only [mul_assoc,coeff_C_mul]

/-- Lagrange inversion for the normalized coefficients used in Barry's registered
statement. The proof pairs a derivative with powers of g after substitution. -/
theorem q32 {g a f : (PowerSeries ℚ)} (inv : a*g=1) (comp : f.subst (X*a)=X) (n : ℕ) :
    coeff (n+1) f = coeff n (g^(n+1))/(n+1:ℕ) := by
  have dual (k : ℕ) (hk : k∈range (n+1)) :
      coeff n ((PowerSeries.derivative ℚ) ((X*a)^(k+1))*g^(n+1))=if k=n then (n:ℚ)+1 else 0 := by
    by_cases e:k=n
    · subst k; simpa using q72 inv n
    · have le : k<n := by have := mem_range.mp hk; omega
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show k+1≤n by omega)
      have nn : n=k+(r+1) := by omega
      rw [if_neg e,nn]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using q71 inv k r
  have dcomp : ((PowerSeries.derivative ℚ) f).subst (X*a) * (PowerSeries.derivative ℚ) (X*a)=1 := by
    rw [←derivative_subst (.of_constantCoeff_zero' (by simp)),comp,derivative_X]
  have eq : coeff n (g^(n+1)) = ∑ k ∈ range (n+1), coeff (k+1) f *
      coeff n ((PowerSeries.derivative ℚ) ((X*a)^(k+1))*g^(n+1)) := by
    calc
      _ = coeff n (((PowerSeries.derivative ℚ) f).subst (X*a) * ((PowerSeries.derivative ℚ) (X*a)*g^(n+1))) := by rw [← mul_assoc,dcomp,one_mul]
      _ = _ := by
        rw [q31]
        apply sum_congr rfl
        intro k _
        rw [coeff_derivative,derivative_pow,Nat.add_sub_cancel]
        have idn : (((k+1:ℕ):(PowerSeries ℚ))*(X*a)^k*(PowerSeries.derivative ℚ) (X*a))*g^(n+1) =
            C ((k:ℚ)+1)*((X*a)^k*((PowerSeries.derivative ℚ) (X*a)*g^(n+1))) := by simp [mul_assoc]
        rw [idn,coeff_C_mul]
        ring
  rw [sum_congr rfl (fun k hk => congrArg (fun x => coeff (k+1) f * x) (dual k hk))] at eq
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.lt_succ_self,if_true] at eq
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero n)).2
  simpa using eq.symm

end BarryReversion
end


/- BarryWitnesses -/
section
/-! The univariate witnesses and rational change of parameter in Barry's
Conjecture 32. The inverse of u/(1-u-u²) is constructed by formal composition. -/

namespace BarryWitnesses

open PowerSeries

private theorem q42 {R : Type*} [CommRing R] (x t g : R)
    (ht : t = x * (1-t-t^2))
    (hg : g * (1+x*t) = 1+x*t-x^2) :
    x * (1-2*t-t^2+t^3) = g*t*(1-t) := by
  let a := 1-t-t^2
  have ha : x*a=t := ht.symm
  have hb : a*(1+x*t) = 1-t := by
    calc
      _ = a + (x*a)*t := by ring
      _ = 1-t := by rw [ha]; dsimp [a]; ring
  calc
    _ = x * (a*(1-t)-t^2) := by dsimp [a]; ring
    _ = x * (a*(a*(1+x*t))-(x*a)^2) := by rw [hb, ha]
    _ = x*a^2*(1+x*t-x^2) := by ring
    _ = g*(x*a)*(a*(1+x*t)) := by rw [← hg]; ring
    _ = g*t*(1-t) := by rw [ha, hb]

/-- The witnesses have unit constant coefficients. Their parameter is the
compositional inverse of X/(1−X−X²), and it rationalizes X/g. -/
theorem exists_parametrization :
    ∃ f g : PowerSeries ℚ,
      let x : PowerSeries ℚ := X
      let t := x*f
      let h := x * (1-x-x^2)⁻¹
      f*(1+x+x^2*f)=1 ∧
      g*(1+x^2*f)=1+x^2*f-x^2 ∧
      constantCoeff f = 1 ∧ constantCoeff g = 1 ∧
      t=x*(1-t-t^2) ∧ PowerSeries.subst h t = x ∧
      PowerSeries.subst t h = x ∧
      x*(1-2*t-t^2+t^3) = g*t*(1-t) := by
  let x : PowerSeries ℚ := X
  let a := 1-x-x^2
  let h := x*a⁻¹
  have a0 : constantCoeff a = 1 := by simp [a,x]
  have h0 : constantCoeff h = 0 := by simp [h,x]
  have h1 : coeff 1 h = 1 := by
    rw [show h = X * a⁻¹ from rfl, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv, a0, inv_one]
  have hu : IsUnit (coeff 1 h) := by rw [h1]; exact isUnit_one
  let t := h.substInvOfIsUnit hu
  have t0 : constantCoeff t = 0 := by simp [t]
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' t0
  have hth : PowerSeries.subst t h = x := subst_substInvOfIsUnit_right h h0 hu
  have hht : PowerSeries.subst h t = x := subst_substInvOfIsUnit_left h h0 hu
  let e : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom ht
  have ex : e x = t := by
    dsimp only [e]; rw [coe_substAlgHom]; exact subst_X ht
  have eh : e h = x := by
    dsimp only [e]; rw [coe_substAlgHom]; exact hth
  have ha : h*a = x := by
    rw [show h = x*a⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel a (by rw [a0]; decide), mul_one]
  have eq : x*(1-t-t^2) = t := by
    have he := congrArg e ha
    simpa only [map_mul, eh, a, map_sub, map_pow, map_one, ex] using he
  let f := 1-t-t^2
  have xf : x*f = t := eq
  have f0 : constantCoeff f = 1 := by simp [f,t0]
  have hf : f*(1+x+x^2*f) = 1 := by
    calc
      _ = f + (x*f) + (x*f)^2 := by ring
      _ = 1 := by rw [xf]; dsimp [f]; ring
  let b := 1+x^2*f
  let g := (b-x^2)*b⁻¹
  have b0 : constantCoeff b = 1 := by simp [b,x]
  have hg : g*b = b-x^2 := by
    rw [show g = (b-x^2)*b⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel b (by rw [b0]; decide), mul_one]
  have g0 : constantCoeff g = 1 := by simp [g, b0, x, constantCoeff_inv]
  have hg' : g*(1+x*t) = 1+x*t-x^2 := by
    simpa only [b, ← xf, pow_two, mul_assoc] using hg
  refine ⟨f, g, hf, hg, f0, g0, ?_⟩
  change x*f=x*(1-(x*f)-(x*f)^2) ∧ PowerSeries.subst h (x*f) = x ∧
    PowerSeries.subst (x*f) h = x ∧ x*(1-2*(x*f)-(x*f)^2+(x*f)^3)=g*(x*f)*(1-x*f)
  rw [xf]
  exact ⟨eq.symm, hht, hth, q42 x t g eq.symm hg'⟩

end BarryWitnesses
end


/- BarryRational -/
section
/-! Uniqueness and the rational expression for the function to be reverted
after the change of variable X ↦ X/(1−X−X²). -/

namespace BarryWitnesses

open PowerSeries

theorem q88 {f g F G : PowerSeries ℚ}
    (hf : f*(1+X+X^2*f)=1) (hg : g*(1+X^2*f)=1+X^2*f-X^2)
    (hF : F*(1+X+X^2*F)=1) (hG : G*(1+X^2*F)=1+X^2*F-X^2) :
    f = F ∧ g = G := by
  have nonzero : 1+X+X^2*(f+F) ≠ 0 := by
    intro e
    simpa using congrArg constantCoeff e
  have h : (f-F)*(1+X+X^2*(f+F))=0 := by linear_combination hf - hF
  have hff : f=F := sub_eq_zero.mp <| (mul_eq_zero.mp h).resolve_right nonzero
  subst F
  have nonzero' : 1+X^2*f ≠ 0 := by
    intro e
    simpa using congrArg constantCoeff e
  exact ⟨rfl, mul_right_cancel₀ nonzero' (hg.trans hG.symm)⟩

/-- Barry's rational input for series reversion, after substituting the
inverse of the parameter X f. This applies to every registered pair. -/
theorem rational_substitution {f g : PowerSeries ℚ}
    (hf : f*(1+X+X^2*f)=1) (hg : g*(1+X^2*f)=1+X^2*f-X^2) :
    let x : PowerSeries ℚ := X
    let h := x*(1-x-x^2)⁻¹
    PowerSeries.subst h (x*g⁻¹) = x*(1-x)*(1-2*x-x^2+x^3)⁻¹ := by
  obtain ⟨F,G,hF,hG,_,g0,_,p,_,cross⟩ := exists_parametrization
  obtain ⟨rfl,rfl⟩ := q88 hf hg hF hG
  let x : PowerSeries ℚ := X
  let t := x*f
  let h := x*(1-x-x^2)⁻¹
  have h0 : HasSubst h := HasSubst.of_constantCoeff_zero' (by simp [h,x])
  let e : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom h0
  have et : e t = x := by dsimp only [e]; rw [coe_substAlgHom]; exact p
  have cancel : g⁻¹*g=1 := PowerSeries.inv_mul_cancel g (by rw [g0]; decide)
  have product : (x*g⁻¹)*(1-2*t-t^2+t^3)=t*(1-t) := by
    calc
      _ = g⁻¹*(x*(1-2*t-t^2+t^3)) := by ring
      _ = g⁻¹*(g*t*(1-t)) := by rw [cross]
      _ = (g⁻¹*g)*(t*(1-t)) := by ring
      _ = _ := by rw [cancel,one_mul]
  change subst h (x*g⁻¹) = x*(1-x)*(1-2*x-x^2+x^3)⁻¹
  apply (eq_mul_inv_iff_mul_eq (by simp [x])).2
  have he := congrArg e product
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, et] at he
  rw [← coe_substAlgHom h0, map_mul]; exact he

end BarryWitnesses
end


/- BarryReversion -/
section
namespace BarryReversion
open PowerSeries OMA.S_arxiv_2104_01644

/-- Lagrange inversion on the actual normalized coefficient definition.
The power series X times the Hankel moment series is the inverse of X/g. -/
theorem q46 (g : (PowerSeries ℚ)) (g0 : constantCoeff g = 1) :
    let H := PowerSeries.mk (revertCoeff g)
    (X*H).subst (X*g⁻¹)=X := by
  intro H
  let U : (PowerSeries ℚ) := X*g⁻¹
  have u0 : U.constantCoeff=0 := by simp [U]
  have u1 : coeff 1 U=1 := by simp [U,constantCoeff_inv,g0]
  have hu : IsUnit (coeff 1 U) := u1 ▸ isUnit_one
  let V := U.substInvOfIsUnit hu
  have comp : V.subst U=X := PowerSeries.subst_substInvOfIsUnit_left U u0 hu
  have eq : X*H=V := by
    ext n
    cases n with
    | zero => simp [V,coeff_zero_eq_constantCoeff_apply]
    | succ n =>
      have h := q32 (g:=g) (a:=g⁻¹) (f:=V)
        (PowerSeries.inv_mul_cancel g (by rw [g0]; decide)) comp n
      simpa only [coeff_succ_X_mul,H,coeff_mk,revertCoeff] using h.symm
  simpa only [eq] using comp

/-- The two rational substitutions controlling the Hankel determinant. -/
theorem q37 {f g : (PowerSeries ℚ)}
    (hf : f*(1+X+X^2*f)=1) (hg : g*(1+X^2*f)=1+X^2*f-X^2) :
    let x : (PowerSeries ℚ) := X
    let H := PowerSeries.mk (revertCoeff g)
    let q := x*(1-x-x^2)⁻¹
    let phi := x*(1-x)*(1-2*x-x^2+x^3)⁻¹
    (x*H).subst phi=q := by
  intro x H q phi
  have g0 : constantCoeff g=1 := by simpa using congrArg constantCoeff hg
  have h0 : HasSubst (X*g⁻¹) := .of_constantCoeff_zero' (by simp)
  have hq : HasSubst q := .of_constantCoeff_zero' (by simp [q,x])
  have hs : (x*g⁻¹).subst q=phi := BarryWitnesses.rational_substitution hf hg
  rw [←hs,←subst_comp_subst_apply h0 hq]
  rw [q46 g g0,subst_X hq]

end BarryReversion
end


/- KernelTransfer -/
section
namespace BarryReversion
open OMA.S_arxiv_2104_01644 BarryRiordan

private theorem q47 {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (x y b T px py qx qy ax ay : R)
    (xy : x-y≠0) (ex : 1-x-x^2≠0) (ey : 1-y-y^2≠0)
    (d : 1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2≠0)
    (bp : (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*b=1+x*y)
    (hT : (px-py)*T=qx-qy)
    (hx : px*(1-2*x-x^2+x^3)=x*(1-x)) (hy : py*(1-2*y-y^2+y^3)=y*(1-y))
    (fx : qx*(1-x-x^2)=x) (fy : qy*(1-y-y^2)=y)
    (mx : ax*(1-x-x^2)=1-2*x-x^2+x^3) (my : ay*(1-y-y^2)=1-2*y-y^2+y^3) :
    T = b*(ax*ay) := by
  let D := 1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2
  let ex' := 1-x-x^2
  let ey' := 1-y-y^2
  let kx := 1-2*x-x^2+x^3
  let ky := 1-2*y-y^2+y^3
  have diff : (x-y)*D=(px-py)*kx*ky := by
    dsimp [D,kx,ky]
    linear_combination -(1-2*y-y^2+y^3)*hx+(1-2*x-x^2+x^3)*hy
  have qdiff : (qx-qy)*ex'*ey'=(x-y)*(1+x*y) := by
    dsimp [ex',ey']
    linear_combination (1-y-y^2)*fx-(1-x-x^2)*fy
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero xy d) ex) ey)
  change ((x-y)*D*ex'*ey')*T=((x-y)*D*ex'*ey')*(b*(ax*ay))
  calc
    _ = ((px-py)*T)*ex'*ey'*(kx*ky) := by rw [diff]; ring
    _ = (x-y)*(1+x*y)*(kx*ky) := by rw [hT,qdiff]
    _ = ((x-y)*D*ex'*ey')*(b*(ax*ay)) := by
      change D*b=1+x*y at bp
      change ax*ex'=kx at mx
      change ay*ey'=ky at my
      rw [←bp,←mx,←my]; ring

private theorem q73 (r : Fin 2) (phi : (PowerSeries ℚ)) (zero : PowerSeries.constantCoeff phi=0)
    (f : (PowerSeries ℚ)) :
    MvPowerSeries.subst (q0 phi phi) (q1 r f) = q1 r (f.subst phi) := by
  have ok := q3 zero zero
  have hphi : PowerSeries.HasSubst phi := .of_constantCoeff_zero' zero
  have hr : q0 phi phi r = q1 r phi := by
    fin_cases r <;> simp [q0]
  simp only [q1,PowerSeries.coe_substAlgHom]
  rw [PowerSeries.subst_comp_subst_apply hphi (.X r)]
  rw [PowerSeries.subst_def (MvPowerSeries.X r), MvPowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.X r).const ok]
  change PowerSeries.subst (MvPowerSeries.subst (q0 phi phi) (MvPowerSeries.X r)) f = _
  rw [MvPowerSeries.subst_X ok,hr,q1,PowerSeries.coe_substAlgHom]

private theorem q4 (r : Fin 2) : q1 r (PowerSeries.X:(PowerSeries ℚ))=MvPowerSeries.X r := by
  exact PowerSeries.substAlgHom_X (.X r)

set_option maxHeartbeats 2000000 in
/-- Reversion and Barry's bivariate numerator yield exactly the same leading
Hankel determinants. -/
theorem hankel_eq_bivariate {f g : (PowerSeries ℚ)}
    (hf : f*(1+PowerSeries.X+PowerSeries.X^2*f)=1)
    (hg : g*(1+PowerSeries.X^2*f)=1+PowerSeries.X^2*f-PowerSeries.X^2)
    (b : Bivariate)
    (hb : let x : Bivariate := MvPowerSeries.X 0; let y : Bivariate := MvPowerSeries.X 1;
      (1-x-y+3*x*y-x*y^2-x^2*y+x^2*y^2)*b=1+x*y) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => revertCoeff g (i.val+j.val))).det = (Barry.principal b n).det := by
  let X : (PowerSeries ℚ) := PowerSeries.X
  let den := 1-X-X^2
  let num := 1-2*X-X^2+X^3
  let phi := X*(1-X)*num⁻¹
  let q := X*den⁻¹
  let w := num*den⁻¹
  let x : Bivariate := MvPowerSeries.X 0
  let y : Bivariate := MvPowerSeries.X 1
  let H : (PowerSeries ℚ) := PowerSeries.mk (revertCoeff g)
  let K := BarryHankel.kernel H
  have hphi : PowerSeries.constantCoeff phi=0 := by simp [phi,X]
  have hlin : PowerSeries.coeff 1 phi=1 := by
    simp [phi,num,X,PowerSeries.coeff_one_mul,PowerSeries.constantCoeff_inv]
  have hw : PowerSeries.constantCoeff w=1 := by simp [w,num,den,X,PowerSeries.constantCoeff_inv]
  have hi (s : (PowerSeries ℚ)) (hc : PowerSeries.constantCoeff s=1) : s⁻¹*s=1 :=
    PowerSeries.inv_mul_cancel s (by rw [hc]; decide)
  have ni : num⁻¹*num=1 := hi _ (by simp [num,X])
  have ei : den⁻¹*den=1 := hi _ (by simp [den,X])
  have pp : phi*num=X*(1-X) := by simp [phi,mul_assoc,ni]
  have qq : q*den=X := by simp [q,mul_assoc,ei]
  have ww : w*den=num := by simp [w,mul_assoc,ei]
  let θ := MvPowerSeries.substAlgHom (R:=ℚ) (q3 hphi hphi)
  have ix (r : Fin 2) : θ (MvPowerSeries.X r) = q1 r phi := by
    dsimp only [θ]
    rw [MvPowerSeries.coe_substAlgHom]
    rw [MvPowerSeries.subst_X (q3 hphi hphi)]
    fin_cases r <;> simp [q0]
  have rf : (X*H).subst phi=q := q37 hf hg
  have tr (r:Fin 2) : θ (PowerSeries.subst (MvPowerSeries.X r) (X*H))=q1 r q := by
    dsimp only [θ]
    rw [MvPowerSeries.coe_substAlgHom]
    have emb : PowerSeries.subst (MvPowerSeries.X r) (X*H) = q1 r (X*H) := by rw [q1,PowerSeries.coe_substAlgHom]
    rw [emb]
    rw [q73 _ _ hphi,rf]
  have basic := congrArg θ (BarryHankel.divided_difference H)
  change θ ((x-y)*K) = θ (PowerSeries.subst x (X*H)-PowerSeries.subst y (X*H)) at basic
  rw [map_mul,map_sub,map_sub,ix 0,ix 1,tr 0,tr 1] at basic
  have diffne : x-y≠0 := by
    intro h
    have eq := congrArg (MvPowerSeries.coeff (Finsupp.single (0:Fin 2) 1)) (sub_eq_zero.mp h)
    have ne : Finsupp.single (0:Fin 2) (1:ℕ) ≠ Finsupp.single (1:Fin 2) 1 := by
      intro hh; have := DFunLike.congr_fun hh (0:Fin 2); simp at this
    norm_num [x,y,MvPowerSeries.X,MvPowerSeries.coeff_monomial,ne,Ne.symm ne] at eq
  have ax2 (r:Fin 2) : q1 r (2:(PowerSeries ℚ)) = (2:Bivariate) := by
    exact map_ofNat (q1 r) 2
  have eqK : θ K=b*(q1 0 w*q1 1 w) := by
    apply q47 x y b (θ K) (q1 0 phi) (q1 1 phi) (q1 0 q) (q1 1 q)
      (q1 0 w) (q1 1 w) diffne
    · intro h; have := congrArg MvPowerSeries.constantCoeff h; simp [x] at this
    · intro h; have := congrArg MvPowerSeries.constantCoeff h; simp [y] at this
    · intro h; have := congrArg MvPowerSeries.constantCoeff h; simp [x,y] at this
    · exact hb
    · exact basic
    · simpa [num,den,X,x,y,q4,ax2] using congrArg (q1 0) pp
    · simpa [num,den,X,x,y,q4,ax2] using congrArg (q1 1) pp
    · simpa [num,den,X,x,y,q4,ax2] using congrArg (q1 0) qq
    · simpa [num,den,X,x,y,q4,ax2] using congrArg (q1 1) qq
    · simpa [num,den,X,x,y,q4,ax2] using congrArg (q1 0) ww
    · simpa [num,den,X,x,y,q4,ax2] using congrArg (q1 1) ww
  have entries (i j : Fin n) : entry K i.val j.val = revertCoeff g (i.val+j.val) := by
    simp [entry,K,BarryHankel.coeff_kernel,H]
  have d := q74 K hphi hlin hphi hlin n
  have θK : MvPowerSeries.subst (q0 phi phi) K = θ K := by dsimp only [θ]; rw [MvPowerSeries.coe_substAlgHom]
  rw [θK] at d
  simp_rw [entries] at d
  rw [eqK] at d
  exact d.symm.trans (q23 b w w hw hw n)

end BarryReversion
end


/- BarrySolution -/
section
open OMA.S_arxiv_2104_01644

/-- Both Robbins determinant identities, with the witnesses in the registered equations. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_01644.main := by
  obtain ⟨b,hb,hd⟩ := Barry.full_second
  obtain ⟨f,g,hf,hg,_⟩ := BarryWitnesses.exists_parametrization
  refine ⟨⟨f,g,hf,hg,fun n => ?_⟩,⟨b,hb,hd⟩⟩
  rw [BarryReversion.hankel_eq_bivariate hf hg b hb]
  have h := hd n
  rw [Barry.signed_principal] at h
  rw [←h,←mul_assoc,←mul_pow]
  norm_num
end
