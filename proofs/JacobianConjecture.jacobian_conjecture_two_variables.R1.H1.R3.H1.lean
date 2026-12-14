import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3
import Mathlib

/-!
# Coprime partial degrees of a plane Jacobian pair

Credit: @mattdax
Uses the merged R1.H1.R3 reduction and its public transport and leading-coefficient
lemmas. Source lines below identify the adapted definitions and basic identities.
SPDX-License-Identifier: Apache-2.0

This proof uses only the degrees in the specified variable. The other
variable plays two different roles, via vanishing order at finite points
and polynomial degree at infinity.

Write the polynomials in K[y][x]. At a root of a leading coefficient
use the weight (a,−1), and at infinity use (a,1) after centering x.
A common maximum over the two supports determines a. On the resulting
faces the logarithmic derivative identity forces a zero to account for
the full x degree, contradicting the existence of a lower x term.
-/

namespace CoprimePlane
open Polynomial
noncomputable section

abbrev Plane (K : Type*) [Field K] := Polynomial (Polynomial K)
variable {K : Type*} [Field K]

/-- The coefficient at the first possible nonzero place in a product. -/
lemma first_term {a b : K[X]} {i j : ℕ} (ha : ∀ k < i, a.coeff k = 0)
    (hb : ∀ k < j, b.coeff k = 0) :
    (a*b).coeff (i+j) = a.coeff i * b.coeff j := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (i,j) (by simp)]
  rintro ⟨k,l⟩ hk hne
  have hkl : k+l = i+j := by simpa using hk
  change a.coeff k * b.coeff l = 0
  by_cases h : k < i
  · rw [ha k h,zero_mul]
  have h' : l < j := by
    by_contra! hh
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [hb l h',mul_zero]

lemma euler_coeff (f : K[X]) (i : ℕ) :
    (X*f.derivative).coeff i = f.coeff i * (i : K) := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Logarithmic derivative equality detects orders of vanishing even
when the two polynomials have very different degrees. -/
theorem order_ratio [CharZero K] {f g : K[X]} {n m : ℕ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : (m : K[X]) * f.derivative * g = (n : K[X]) * f * g.derivative) :
    m * f.natTrailingDegree = n * g.natTrailingDegree := by
  have e : C (m : K) * (X*f.derivative*g) = C (n : K) * (f*(X*g.derivative)) := by
    rw [C_eq_natCast,C_eq_natCast]
    linear_combination X*h
  have hf' (i) (hi : i < f.natTrailingDegree) : (X*f.derivative).coeff i = 0 := by
    rw [euler_coeff,coeff_eq_zero_of_lt_natTrailingDegree hi,zero_mul]
  have hg' (i) (hi : i < g.natTrailingDegree) : (X*g.derivative).coeff i = 0 := by
    rw [euler_coeff,coeff_eq_zero_of_lt_natTrailingDegree hi,zero_mul]
  have t := congrArg (fun r : K[X] => r.coeff (f.natTrailingDegree + g.natTrailingDegree)) e
  rw [coeff_C_mul,coeff_C_mul,
    first_term hf' (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h),
    first_term (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h) hg',
    euler_coeff, euler_coeff] at t
  have z : f.coeff f.natTrailingDegree * g.coeff g.natTrailingDegree ≠ 0 :=
    mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hf)
      (coeff_natTrailingDegree_ne_zero.mpr hg)
  suffices (m : K) * f.natTrailingDegree = (n : K) * g.natTrailingDegree by
    exact_mod_cast this
  apply mul_right_cancel₀ z
  linear_combination t

lemma next_taylor {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hn : 0 < n) (hd : f.natDegree = n) (a : R) :
    (taylor a f).coeff (n-1) = f.coeff (n-1) + n * f.leadingCoeff * a := by
  have hh : hasseDeriv (n-1) f =
      C (f.coeff (n-1)) + C (n * f.leadingCoeff) * X := by
    ext i
    rw [hasseDeriv_coeff, coeff_add]
    rcases i with _|_|i
    · simp
    · rw [show 1+(n-1) = n by omega, ← Nat.choose_symm (by omega : n-1 ≤ n),
        show n-(n-1) = 1 by omega, ← hd]
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i+2+(n-1))]
      simp
  rw [taylor_coeff,hh,eval_add,eval_C,eval_mul,eval_C,eval_X]

lemma deriv_taylor {R : Type*} [CommRing R] (a : R) (p : R[X]) :
    (taylor a p).derivative = taylor a p.derivative := by
  simp [taylor_apply,derivative_comp]

lemma taylor_ratio {f g : K[X]} {n m : ℕ}
    (h : (m : K[X]) * f.derivative * g = (n : K[X]) * f * g.derivative) (a : K) :
    (m : K[X]) * (taylor a f).derivative * taylor a g =
      (n : K[X]) * taylor a f * (taylor a g).derivative := by
  have he (j : ℕ) : taylor a (j : K[X]) = (j : K[X]) := by
    rw [← C_eq_natCast,taylor_C]
  have ht := congrArg (taylor a) h
  rwa [taylor_mul,taylor_mul,taylor_mul,taylor_mul,he,he,← deriv_taylor,← deriv_taylor] at ht


/- ### Weighted faces with either sign in the second variable -/

def cell (i j : ℕ) (c : K) : Plane K := monomial i (monomial j c)

def wt (a b : ℚ) (i j : ℕ) : ℚ := a * i + b * j

def Below (a b d : ℚ) (f : Plane K) : Prop :=
  ∀ i j : ℕ, (f.coeff i).coeff j ≠ 0 → wt a b i j ≤ d

variable {a b d e : ℚ} {f g : Plane K}

lemma Below.zero (a b d : ℚ) : Below a b d (0 : Plane K) := by
  intro i j h
  simp at h

lemma Below.add (hf : Below a b d f) (hg : Below a b d g) : Below a b d (f+g) := by
  intro i j h
  rw [coeff_add,coeff_add] at h
  by_cases he : (f.coeff i).coeff j = 0
  · rw [he,zero_add] at h
    exact hg i j h
  exact hf i j he

lemma Below.atom (i j : ℕ) (c : K) (hw : wt a b i j ≤ d) :
    Below a b d (CoprimePlane.cell i j c) := by
  intro k l h
  rw [CoprimePlane.cell,coeff_monomial] at h
  split_ifs at h with e
  · subst k
    rw [coeff_monomial] at h
    split_ifs at h with e'
    · subst l
      exact hw
    exact (h rfl).elim
  simp at h

lemma Below.induction {P : Plane K → Prop} (hf : Below a b d f)
    (zero : P 0) (add : ∀ p q, Below a b d p → Below a b d q → P p → P q → P (p+q))
    (term : ∀ i j c, wt a b i j ≤ d → P (cell i j c)) : P f := by
  have sums {I : Type} (s : Finset I) (g : I → Plane K)
      (h : ∀ i ∈ s, Below a b d (g i) ∧ P (g i)) :
      Below a b d (∑ i ∈ s, g i) ∧ P (∑ i ∈ s, g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using And.intro (Below.zero a b d) zero
    | insert i s hn ih =>
      obtain ⟨hi,pi⟩ := h i (Finset.mem_insert_self _ _)
      obtain ⟨hs,ps⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      rw [Finset.sum_insert hn]
      exact ⟨hi.add hs,add _ _ hi hs pi ps⟩
  have hsum : ∑ i ∈ f.support, monomial i (f.coeff i) = f := sum_monomial_eq _
  rw [← hsum]
  refine (sums _ _ ?_).2
  intro i _
  have hrow : ∑ j ∈ (f.coeff i).support, cell i j ((f.coeff i).coeff j) =
      monomial i (f.coeff i) := by
    unfold cell
    rw [← map_sum]
    exact congrArg (monomial i) (sum_monomial_eq (f.coeff i))
  rw [← hrow]
  apply sums
  intro j hj
  have hb := hf i j (mem_support_iff.mp hj)
  exact ⟨Below.atom i j _ hb,term i j _ hb⟩

def face (a b d : ℚ) (f : Plane K) : K[X] :=
  f.sum fun i r => r.sum fun j v => if wt a b i j = d then monomial i v else 0

lemma face_zero (a b d : ℚ) : face a b d (0 : Plane K) = 0 := by simp [face]

lemma face_add (f g : Plane K) : face a b d (f+g) = face a b d f + face a b d g := by
  unfold face
  refine sum_add_index _ _ _ (by simp) ?_
  intro i r s
  refine sum_add_index _ _ _ (by simp) ?_
  intro j u v
  split <;> simp

lemma face_cell (i j : ℕ) (c : K) :
    face a b d (cell i j c) = if wt a b i j = d then monomial i c else 0 := by
  simp [face,cell]

lemma cell_mul (i j k l : ℕ) (c h : K) :
    cell i j c * cell k l h = cell (i+k) (j+l) (c*h) := by
  simp only [cell,monomial_mul_monomial]

lemma Below.mul_face (hf : Below a b d f) (hg : Below a b e g) :
    face a b (d+e) (f*g) = face a b d f * face a b e g := by
  refine hf.induction (P := fun p =>
    face a b (d+e) (p*g) = face a b d p * face a b e g) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [add_mul,face_add,face_add,add_mul,hp,hq]
  · intro i j c hc
    refine hg.induction (P := fun p =>
      face a b (d+e) (cell i j c*p) = face a b d (cell i j c) * face a b e p) ?_ ?_ ?_
    · simp [face_zero]
    · intro p q _ _ hp hq
      rw [mul_add,face_add,face_add,mul_add,hp,hq]
    · intro k l u hu
      rw [cell_mul,face_cell,face_cell,face_cell]
      have hwt : wt a b (i+k) (j+l) = wt a b i j + wt a b k l := by
        unfold wt
        push_cast
        ring
      simp only [hwt, show wt a b i j + wt a b k l = d+e ↔
          wt a b i j = d ∧ wt a b k l = e from
        ⟨fun hh => ⟨by linarith,by linarith⟩,fun ⟨h,h'⟩ => by rw [h,h']⟩]
      by_cases h : wt a b i j = d <;> by_cases h' : wt a b k l = e <;>
        simp [h,h',monomial_mul_monomial]

lemma face_sub (f g : Plane K) :
    face a b d (f-g) = face a b d f - face a b d g := by
  rw [eq_sub_iff_add_eq,← face_add,sub_add_cancel]

lemma face_constant (c : K) (h : 0 < d) : face a b d (C (C c)) = 0 := by
  simp [face,wt,h.ne]

lemma Below.dx (hf : Below a b d f) : Below a b (d-a) f.derivative := by
  intro i j h
  rw [coeff_derivative,← Nat.cast_succ,← C_eq_natCast,coeff_mul_C] at h
  have hi := hf (i+1) j (left_ne_zero_of_mul h)
  unfold wt at *
  push_cast at hi
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L16-L17 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L19-L20 (via LTS Wiki)
def dy : Derivation K (Plane K) (Plane K) :=
  PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs

lemma dy_coeff (f : Plane K) (i : ℕ) :
    (dy f).coeff i = (f.coeff i).derivative := rfl

lemma Below.dy_bound (hf : Below a b d f) : Below a b (d-b) (dy f) := by
  intro i j h
  rw [dy_coeff,coeff_derivative] at h
  have hi := hf i (j+1) (left_ne_zero_of_mul h)
  unfold wt at *
  push_cast at hi
  linarith

lemma cell_dx (i j : ℕ) (v : K) :
    (cell i j v).derivative = cell (i-1) j (v*i) := by
  rw [cell,derivative_monomial,← C_eq_natCast,monomial_mul_C]
  rfl

lemma cell_dy (i j : ℕ) (v : K) :
    dy (cell i j v) = cell i (j-1) (v*j) := by
  ext k : 1
  rw [dy_coeff,cell,cell,coeff_monomial,coeff_monomial]
  split <;> simp [derivative_monomial]

lemma Below.face_dx (hf : Below a b d f) :
    face a b (d-a) f.derivative = (face a b d f).derivative := by
  refine hf.induction (P := fun p =>
    face a b (d-a) p.derivative = (face a b d p).derivative) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [map_add,face_add,face_add,map_add,hp,hq]
  intro i j v _
  rw [cell_dx,face_cell,face_cell]
  cases i with
  | zero => split_ifs <;> simp
  | succ i =>
    have he : wt a b (i.succ-1) j = d-a ↔ wt a b (i+1) j = d := by
      simp only [wt,Nat.succ_sub_one,Nat.cast_succ]
      constructor <;> intro h <;> linarith
    simp only [he]
    split <;> simp

lemma Below.euler [CharZero K] (hf : Below a b d f) :
    C (b : K) * face a b (d-b) (dy f) =
      C (d : K) * face a b d f - C (a : K)*X*(face a b d f).derivative := by
  refine hf.induction (P := fun p => C (b : K) * face a b (d-b) (dy p) =
    C (d : K) * face a b d p - C (a : K)*X*(face a b d p).derivative) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [map_add,face_add,face_add,map_add,mul_add,hp,hq]
    ring
  intro i j v hj
  rw [cell_dy,face_cell,face_cell]
  have hh : monomial i (v*j) = (j : K[X])*monomial i v := by
    rw [← C_eq_natCast,C_mul_monomial,mul_comm]
  have h₀ : X * (monomial i v).derivative = (i : K[X]) * monomial i v := by
    ext k
    rw [euler_coeff,← C_eq_natCast,coeff_C_mul,coeff_monomial]
    split_ifs with he
    · subst k
      ring
    simp
  rw [hh]
  by_cases h : wt a b i j = d
  · have hcast : C (d : K) = C (a : K)*i + C (b : K)*j := by
      rw [← h,wt]
      push_cast
      simp
    simp only [if_pos h,mul_assoc (C (a : K)) X,h₀]
    cases j with
    | zero => simp [hcast,mul_assoc]
    | succ j =>
      have hj' : wt a b i (j.succ-1) = d-b := by
        simp only [wt,Nat.succ_sub_one,Nat.cast_succ] at h ⊢
        linarith
      rw [if_pos hj',hcast]
      ring
  simp only [if_neg h,map_zero,mul_zero,sub_zero]
  cases j with
  | zero => simp
  | succ j =>
    have hj' : wt a b i (j.succ-1) ≠ d-b := by
      simp only [wt,Nat.succ_sub_one,Nat.cast_succ] at hj h ⊢
      intro he
      apply h
      linarith
    rw [if_neg hj',mul_zero]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L44-L44 (via LTS Wiki)
/-- Sign convention of the reduction, with the outer variable written first. -/
def jac (f g : Plane K) := dy f*g.derivative - f.derivative*dy g

lemma face_relation [CharZero K] {c : K} {u : ℚ} {n m : ℕ}
    (hu : 0 < u) (hd : a+b < (n : ℚ)*u + m*u)
    (hf : Below a b ((n : ℚ)*u) f) (hg : Below a b ((m : ℚ)*u) g)
    (h : jac f g = C (C c)) :
    (m : K[X]) * (face a b (n*u) f).derivative * face a b (m*u) g =
      (n : K[X]) * face a b (n*u) f * (face a b (m*u) g).derivative := by
  have hz : face a b ((n*u-b)+(m*u-a)) (jac f g) = 0 := by
    rw [h,face_constant _ (by linarith)]
  rw [jac,face_sub,hf.dy_bound.mul_face hg.dx,
    show (n*u-b)+(m*u-a) = (n*u-a)+(m*u-b) by ring,
    hf.dx.mul_face hg.dy_bound,hf.face_dx,hg.face_dx] at hz
  have hn := hf.euler
  have hm := hg.euler
  have cast (j : ℕ) : C ((↑((j : ℚ)*u)) : K) = j * C (u : K) := by
    simp
  rw [cast] at hn hm
  have hu' : C (u : K) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast hu.ne')
  apply mul_left_cancel₀ hu'
  linear_combination (face a b (m*u) g).derivative * hn -
    (face a b (n*u) f).derivative * hm - C (b : K) * hz

lemma Below.face_coeff (hf : Below a b d f) (hb : b ≠ 0) {i j : ℕ}
    (h : wt a b i j = d) : (face a b d f).coeff i = (f.coeff i).coeff j := by
  refine hf.induction (P := fun p =>
    (face a b d p).coeff i = (p.coeff i).coeff j) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [face_add,coeff_add,coeff_add,coeff_add,hp,hq]
  intro k l v _
  rw [face_cell, cell, coeff_monomial]
  by_cases e : k = i
  · subst k
    have he : wt a b i l = d ↔ l = j := by
      rw [← h,wt,wt,add_right_inj,mul_right_inj' hb,Nat.cast_inj]
    simp only [he,if_true,coeff_monomial]
    split <;> simp
  split <;> simp [coeff_monomial,e]

lemma Below.of_face_coeff (hf : Below a b d f) (hb : b ≠ 0) {i : ℕ}
    (h : (face a b d f).coeff i ≠ 0) :
    ∃ j, wt a b i j = d ∧ (f.coeff i).coeff j ≠ 0 := by
  suffices hw : ∃ j, wt a b i j = d by
    obtain ⟨j, hj⟩ := hw
    exact ⟨j,hj,by rwa [hf.face_coeff hb hj] at h⟩
  by_contra! he
  apply h
  refine hf.induction (P := fun p => (face a b d p).coeff i = 0) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [face_add,coeff_add,hp,hq,add_zero]
  intro k l v _
  rw [face_cell]
  by_cases h' : k = i
  · subst k
    rw [if_neg (he l),coeff_zero]
  split <;> simp [coeff_monomial,h']

lemma Below.face_degree {n j : ℕ} (hf : Below a b d f) (hb : b ≠ 0)
    (hn : f.natDegree = n) (ht : wt a b n j = d) (hc : (f.coeff n).coeff j ≠ 0) :
    (face a b d f).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [hf.face_coeff hb ht])
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra h
  obtain ⟨j,_,hc'⟩ := hf.of_face_coeff hb h
  rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),coeff_zero] at hc'
  exact hc' rfl

lemma positive_order {p : K[X]} (hp : p ≠ 0) (h : p.coeff 0 = 0) :
    0 < p.natTrailingDegree := by
  by_contra! h'
  apply coeff_natTrailingDegree_ne_zero.mpr hp
  rwa [Nat.eq_zero_of_le_zero h']

/-- A weighted edge can have no terms below both top indices if
its first face vanishes at zero and the two degrees are coprime. -/
lemma full_orders [CharZero K] {p q : K[X]} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hcop : Nat.Coprime n m)
    (hp : p.natDegree = n) (hq : q.natDegree = m)
    (h : (m : K[X]) * p.derivative * q = (n : K[X]) * p * q.derivative)
    (h₀ : p.coeff 0 = 0) :
    p.natTrailingDegree = n ∧ q.natTrailingDegree = m := by
  have hp' : p ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
  have hq' : q ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
  have he := order_ratio hp' hq' h
  have hd : n ∣ p.natTrailingDegree := hcop.dvd_of_dvd_mul_left ⟨_,he⟩
  have ht := Nat.le_of_dvd (positive_order hp' h₀) hd
  have hl := natTrailingDegree_le_natDegree p
  have e : p.natTrailingDegree = n := by omega
  rw [e,mul_comm] at he
  exact ⟨e, (Nat.eq_of_mul_eq_mul_left hn he).symm⟩

lemma centered_zero [CharZero K] [IsAlgClosed K] {p q : K[X]} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hcop : Nat.Coprime n m)
    (hp : p.natDegree = n) (hq : q.natDegree = m)
    (h : (m : K[X]) * p.derivative * q = (n : K[X]) * p * q.derivative)
    (hc : p.coeff (n-1) = 0) : p.coeff 0 = 0 := by
  have hp' : 0 < p.natDegree := hp.symm ▸ hn
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hp').ne'
  have hz : (taylor r p).coeff 0 = 0 := by rw [taylor_coeff_zero]; exact hr
  have he := (full_orders hn hm hcop ((natDegree_taylor p r).trans hp)
    ((natDegree_taylor q r).trans hq) (taylor_ratio h r) hz).1
  have hh : (taylor r p).coeff (n-1) = 0 :=
    coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  rw [next_taylor hn hp,hc,zero_add] at hh
  have hnl : (n : K)*p.leadingCoeff ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp'))
  have er := (mul_eq_zero.mp hh).resolve_left hnl
  simpa [er] using hz


/- ### Supporting a pair by a common weight -/

lemma origin {c : K} (hc : c ≠ 0) (h : jac f g = C (C c)) :
    ((f.coeff 1).coeff 0 ≠ 0 ∨ (g.coeff 1).coeff 0 ≠ 0) ∧
    ((f.coeff 0).coeff 1 ≠ 0 ∨ (g.coeff 0).coeff 1 ≠ 0) := by
  have he := congrArg (fun p : Plane K => (p.coeff 0).coeff 0) h
  simp [jac,dy_coeff,coeff_derivative] at he
  constructor <;> by_contra! hh <;> apply hc <;> rw [← he,hh.1,hh.2] <;> ring

def sites (f : Plane K) : Finset (ℕ × ℕ) :=
  f.support.biUnion fun i => (f.coeff i).support.image (fun j => (i,j))

lemma mem_sites {i j : ℕ} : (i,j) ∈ sites f ↔ (f.coeff i).coeff j ≠ 0 := by
  simp only [sites,Finset.mem_biUnion,Finset.mem_image,Prod.mk.injEq,mem_support_iff]
  constructor
  · rintro ⟨k,_,l,h,rfl,rfl⟩
    exact h
  · intro h
    have hi : f.coeff i ≠ 0 := by
      intro he
      simp [he] at h
    exact ⟨i,hi,j,h,rfl,rfl⟩

def slopes (f : Plane K) (n : ℕ) (b z : ℚ) : Finset ℚ :=
  ((sites f).filter fun p => p.1 < n).image fun p =>
    (b * p.2 - n*z) / ((n : ℚ) - p.1)

lemma mem_slopes {n : ℕ} {z : ℚ} :
    a ∈ slopes f n b z ↔
      ∃ i j : ℕ, i < n ∧ (f.coeff i).coeff j ≠ 0 ∧ wt a b i j = n*(a+z) := by
  simp only [slopes,Finset.mem_image,Finset.mem_filter,Prod.exists,mem_sites]
  constructor
  · rintro ⟨i,j,⟨hc,hi⟩,he⟩
    have ht : (i : ℚ) < n := by exact_mod_cast hi
    rw [div_eq_iff (sub_pos.mpr ht).ne'] at he
    exact ⟨i,j,hi,hc,by unfold wt; linarith⟩
  · rintro ⟨i,j,hi,hc,he⟩
    have ht : (i : ℚ) < n := by exact_mod_cast hi
    refine ⟨i,j,⟨hc,hi⟩, (div_eq_iff (sub_pos.mpr ht).ne').mpr ?_⟩
    unfold wt at he
    linarith

variable {n m : ℕ} {z : ℚ}

structure Top (f : Plane K) (n : ℕ) (b z : ℚ) : Prop where
  degree : f.natDegree = n
  bound : ∀ j : ℕ, (f.coeff n).coeff j ≠ 0 → b*j ≤ n*z
  attains : ∃ j : ℕ, (f.coeff n).coeff j ≠ 0 ∧ b*j = n*z

lemma Top.supporting (ht : Top f n b z) (h : ∀ t ∈ slopes f n b z, t ≤ a) :
    Below a b (n*(a+z)) f := by
  intro i j hc
  have hi : i ≤ n := by
    by_contra! hi
    rw [coeff_eq_zero_of_natDegree_lt (by have := ht.degree; omega : f.natDegree < i),
      coeff_zero] at hc
    exact hc rfl
  rcases hi.eq_or_lt with h' | h'
  · subst i
    unfold wt
    linarith [ht.bound j hc]
  have hm : (b*j - n*z) / ((n : ℚ) - i) ∈ slopes f n b z :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨mem_sites.mpr hc,h'⟩,rfl⟩
  have hi' : (i : ℚ) < n := by exact_mod_cast h'
  have he := (div_le_iff₀ (sub_pos.mpr hi')).mp (h _ hm)
  unfold wt
  linarith

lemma Top.degree_face (ht : Top f n b z) (hb : b ≠ 0)
    (h : Below a b (n*(a+z)) f) : (face a b (n*(a+z)) f).natDegree = n := by
  obtain ⟨j,hj,he⟩ := ht.attains
  exact h.face_degree hb ht.degree (by unfold wt; linarith) hj

lemma slopes_nonempty (hn : 1 < n) (hc : (f.coeff 1).coeff 0 ≠ 0) (b z : ℚ) :
    (slopes f n b z).Nonempty :=
  Finset.image_nonempty.mpr ⟨(1,0),Finset.mem_filter.mpr ⟨mem_sites.mpr hc,hn⟩⟩

lemma lower_term (hb : b ≠ 0) (h : Below a b (n*(a+z)) f)
    (hs : a ∈ slopes f n b z) : (face a b (n*(a+z)) f).natTrailingDegree < n := by
  obtain ⟨i,j,hi,hc,he⟩ := mem_slopes.mp hs
  rw [← h.face_coeff hb he] at hc
  exact lt_of_le_of_lt (natTrailingDegree_le_of_ne_zero hc) hi

lemma support_pair {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hn : 1 < n) (hm : 1 < m)
    (hf : Top f n b z) (hg : Top g m b z) (hb : b ≠ 0) :
    ∃ a : ℚ, Below a b (n*(a+z)) f ∧ Below a b (m*(a+z)) g ∧
      ((face a b (n*(a+z)) f).natTrailingDegree < n ∨
       (face a b (m*(a+z)) g).natTrailingDegree < m) := by
  let S := slopes f n b z ∪ slopes g m b z
  have hs : S.Nonempty := by
    rcases (origin hc hj).1 with h|h
    · exact (slopes_nonempty hn h b z).mono Finset.subset_union_left
    · exact (slopes_nonempty hm h b z).mono Finset.subset_union_right
  let a := S.max' hs
  have hp : Below a b (n*(a+z)) f :=
    hf.supporting (fun _ h => Finset.le_max' S _ (Finset.mem_union_left _ h))
  have hq : Below a b (m*(a+z)) g :=
    hg.supporting (fun _ h => Finset.le_max' S _ (Finset.mem_union_right _ h))
  refine ⟨a,hp,hq,?_⟩
  exact (Finset.mem_union.mp (S.max'_mem hs)).imp (lower_term hb hp) (lower_term hb hq)

lemma x_bound {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below a b d f) (hg : Below a b e g) : a ≤ d ∨ a ≤ e := by
  rcases (origin hc hj).1 with h|h
  · left; simpa [wt] using hf 1 0 h
  · right; simpa [wt] using hg 1 0 h

lemma y_bound {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below a b d f) (hg : Below a b e g) : b ≤ d ∨ b ≤ e := by
  rcases (origin hc hj).2 with h|h
  · left; simpa [wt] using hf 0 1 h
  · right; simpa [wt] using hg 0 1 h


/- ### The two signs of the second weight -/

variable [CharZero K]

lemma no_finite_edge {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hn : 1 < n) (hm : 1 < m) (hcop : Nat.Coprime n m)
    (hf : Top f n (-1) z) (hg : Top g m (-1) z) (hz : z < 0) : False := by
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  obtain ⟨a,hp,hq,hlt⟩ := support_pair hc hj hn hm hf hg hb
  have hn' : (1 : ℚ) < n := by exact_mod_cast hn
  have hm' : (1 : ℚ) < m := by exact_mod_cast hm
  have hbound := x_bound hc hj hp hq
  have hu : 0 < a+z := by
    by_contra! hl
    rcases hbound with h|h
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hn').le hl]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hm').le hl]
  have hpn : 0 < (n : ℚ)*(a+z) := mul_pos (by linarith) hu
  have hqm : 0 < (m : ℚ)*(a+z) := mul_pos (by linarith) hu
  have hd : a+(-1) < (n : ℚ)*(a+z) + m*(a+z) := by
    rcases hbound with h|h <;> linarith
  have hzero : (face a (-1) (n*(a+z)) f).coeff 0 = 0 := by
    by_contra he
    obtain ⟨j,hj',_⟩ := hp.of_face_coeff hb he
    simp only [wt,Nat.cast_zero,mul_zero,zero_add] at hj'
    linarith [Nat.cast_nonneg (α := ℚ) j]
  obtain ⟨e₁,e₂⟩ := full_orders (by omega : 0 < n) (by omega : 0 < m) hcop
    (hf.degree_face hb hp) (hg.degree_face hb hq) (face_relation hu hd hp hq hj) hzero
  exact hlt.elim (Nat.ne_of_lt · e₁) (Nat.ne_of_lt · e₂)

lemma no_infinite_edge [IsAlgClosed K] {c : K} (hc : c ≠ 0)
    (hj : jac f g = C (C c)) (hn : 1 < n) (hm : 1 < m) (hcop : Nat.Coprime n m)
    (hf : Top f n 1 0) (hg : Top g m 1 0) (hcent : f.coeff (n-1) = 0) : False := by
  have hb : (1 : ℚ) ≠ 0 := one_ne_zero
  obtain ⟨a,hp,hq,hlt⟩ := support_pair hc hj hn hm hf hg hb
  have hn' : (1 : ℚ) < n := by exact_mod_cast hn
  have hm' : (1 : ℚ) < m := by exact_mod_cast hm
  have hbound := y_bound hc hj hp hq
  have hu : 0 < a+0 := by
    by_contra! hl
    rcases hbound with h|h
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hl]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hl]
  have hd : a+1 < (n : ℚ)*(a+0) + m*(a+0) := by
    rcases hbound with h|h
    · linarith [mul_lt_mul_of_pos_right hm' hu]
    · linarith [mul_lt_mul_of_pos_right hn' hu]
  have hzero : (face a 1 (n*(a+0)) f).coeff (n-1) = 0 := by
    by_contra he
    obtain ⟨j,_,hj'⟩ := hp.of_face_coeff hb he
    simp [hcent] at hj'
  have he := face_relation hu hd hp hq hj
  have h₀ := centered_zero (by omega : 0 < n) (by omega : 0 < m) hcop
    (hf.degree_face hb hp) (hg.degree_face hb hq) he hzero
  obtain ⟨e₁,e₂⟩ := full_orders (by omega : 0 < n) (by omega : 0 < m) hcop
    (hf.degree_face hb hp) (hg.degree_face hb hq) he h₀
  exact hlt.elim (Nat.ne_of_lt · e₁) (Nat.ne_of_lt · e₂)


/- ### Coordinate changes and extension of scalars -/

omit [CharZero K] in
lemma jac_map {L : Type*} [Field L] (σ : K[X] →+* L[X])
    (hσ : ∀ p : K[X], (σ p).derivative = σ p.derivative) (f g : Plane K) :
    jac (f.map σ) (g.map σ) = (jac f g).map σ := by
  have hdy (p : Plane K) : dy (p.map σ) = (dy p).map σ := by
    ext i : 1
    rw [dy_coeff,coeff_map,hσ,coeff_map,dy_coeff]
  rw [jac,jac,hdy,hdy,derivative_map,derivative_map,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_mul]

section Shear

omit [CharZero K]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L22-L25 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L27-L30 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L32-L36 (via LTS Wiki)
lemma dy_C (p : K[X]) : dy (C p) = C p.derivative := by
  ext n
  simp only [dy_coeff, coeff_C]
  split_ifs <;> simp

lemma dy_X : dy (X : Plane K) = 0 := by
  ext n
  simp only [dy_coeff, coeff_X, coeff_zero]
  split_ifs <;> simp

lemma dy_mul (p q : Plane K) : dy (p*q) = dy p*q+p*dy q := by
  calc
    _ = p*dy q+q*dy p := (dy : Derivation K (Plane K) (Plane K)).leibniz p q
    _ = _ := by ring

lemma dy_shift (r : K[X]) (p : Plane K) :
    dy (taylor r p) = taylor r (dy p) + C r.derivative * taylor r p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,map_add,map_add,map_add,map_add]
    ring
  | monomial n v =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => simp [dy_C]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,taylor_mul,dy_mul,ih,dy_mul (C v * X^n) X,
        derivative_mul (f := C v * X^n) (g := X)]
      simp only [dy_X,derivative_X,taylor_X,map_add,taylor_mul,
        dy_C,add_zero,mul_zero,mul_one,zero_add]
      ring

lemma jac_shift (r : K[X]) (p q : Plane K) :
    jac (taylor r p) (taylor r q) = taylor r (jac p q) := by
  rw [jac,jac,dy_shift,dy_shift,deriv_taylor,deriv_taylor,map_sub,taylor_mul,taylor_mul]
  ring

end Shear


omit [CharZero K] in
lemma finite_top (hn : 0 < n) (hd : f.natDegree = n)
    (hz : -(f.leadingCoeff.natTrailingDegree : ℚ) = n*z) :
    Top f n (-1) z := by
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  rw [← hd] at hz ⊢
  refine ⟨rfl,?_,?_⟩
  · intro j hj
    rw [coeff_natDegree] at hj
    rw [← hz,neg_one_mul,neg_le_neg_iff]
    exact_mod_cast natTrailingDegree_le_of_ne_zero hj
  · refine ⟨f.leadingCoeff.natTrailingDegree,?_,?_⟩
    · rw [coeff_natDegree]
      exact coeff_natTrailingDegree_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
    rw [neg_one_mul,hz]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L470-L492 (via LTS Wiki)
lemma no_zero_at_origin {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hn : 1 < n) (hm : 1 < m) (hcop : Nat.Coprime n m)
    (hf : f.natDegree = n) (hg : g.natDegree = m) :
    f.leadingCoeff.coeff 0 ≠ 0 := by
  intro h0
  have hn' : 0 < f.natDegree := by omega
  have hm' : 0 < g.natDegree := by omega
  have hp := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn')
  have hq := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hm')
  have hl := LinearCoordinate.leading_relation f g c hn' hm' hj
  have he := order_ratio hp hq hl
  rw [hf,hg] at he
  have her : (m : ℚ) * f.leadingCoeff.natTrailingDegree =
      (n : ℚ) * g.leadingCoeff.natTrailingDegree := by exact_mod_cast he
  let z := -(f.leadingCoeff.natTrailingDegree : ℚ)/(n : ℚ)
  have hnq : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hu : z < 0 := div_neg_of_neg_of_pos
    (neg_neg_of_pos (by exact_mod_cast positive_order hp h0)) hnq
  have hf' : -(f.leadingCoeff.natTrailingDegree : ℚ) = n*z := by
    dsimp [z]
    field_simp
  have hg' : -(g.leadingCoeff.natTrailingDegree : ℚ) = m*z := by
    dsimp [z]
    field_simp
    linarith
  exact no_finite_edge hc hj hn hm hcop (finite_top (by omega) hf hf')
    (finite_top (by omega) hg hg') hu

lemma leading_constant [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hn : 1 < n) (hm : 1 < m) (hcop : Nat.Coprime n m)
    (hf : f.natDegree = n) (hg : g.natDegree = m) :
    f.leadingCoeff.natDegree = 0 := by
  by_contra hdeg
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root f.leadingCoeff
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)).ne'
  let σ : K[X] →+* K[X] := (taylorAlgHom r).toRingHom
  have hi : Function.Injective σ := taylor_injective r
  have hσ : ∀ p : K[X], (σ p).derivative = σ p.derivative := deriv_taylor r
  have h' : jac (f.map σ) (g.map σ) = C (C c) := by
    rw [jac_map σ hσ,hj,map_C]
    change C (taylor r (C c)) = _
    rw [taylor_C]
  have hz := no_zero_at_origin hc h' hn hm hcop
    ((natDegree_map_eq_of_injective hi f).trans hf)
    ((natDegree_map_eq_of_injective hi g).trans hg)
  rw [leadingCoeff_map_of_injective hi] at hz
  apply hz
  change (taylor r f.leadingCoeff).coeff 0 = 0
  rw [taylor_coeff_zero]
  exact hr

omit [CharZero K] in
lemma constant_top (hn : 0 < n) (hd : f.natDegree = n)
    (hc : f.leadingCoeff.natDegree = 0) : Top f n 1 0 := by
  have h : f.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega))
  rw [← hd]
  refine ⟨rfl,?_,?_⟩
  · intro j hj
    rw [coeff_natDegree] at hj
    have he := le_natDegree_of_ne_zero hj
    have : j = 0 := by omega
    simp [this]
  refine ⟨0,?_,by simp⟩
  rw [coeff_natDegree,← hc,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr h


/-- The two partial degrees of a Keller pair cannot be coprime if
they are both at least two. The first polynomial can be centered
after the finite-root argument has made its leading coefficient a unit. -/
theorem impossible_closed [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hn : 1 < n) (hm : 1 < m) (hcop : Nat.Coprime n m)
    (hf : f.natDegree = n) (hg : g.natDegree = m) : False := by
  have hf' := leading_constant hc hj hn hm hcop hf hg
  have hgj : jac g f = C (C (-c)) := by
    rw [map_neg,map_neg,← hj,jac,jac]
    ring
  have hg' := leading_constant (neg_ne_zero.mpr hc) hgj hm hn hcop.symm hg hf
  obtain ⟨k,hk⟩ := natDegree_eq_zero.mp hf'
  have hk' : k ≠ 0 := by
    intro h0
    have hf0 : f.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega))
    exact hf0 (by rw [← hk,h0,map_zero])
  have hn' : 0 < n := by omega
  have hs : (n : K)*k ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn'.ne') hk'
  let r := -(C ((n : K)*k)⁻¹ * f.coeff (n-1))
  have hj' : jac (taylor r f) (taylor r g) = C (C c) := by
    rw [jac_shift,hj,taylor_C]
  refine no_infinite_edge hc hj' hn hm hcop
    (constant_top hn' ((natDegree_taylor f r).trans hf) (by rwa [leadingCoeff_taylor]))
    (constant_top (by omega) ((natDegree_taylor g r).trans hg) (by rwa [leadingCoeff_taylor])) ?_
  have he : (n : K[X])*f.leadingCoeff * C ((n : K)*k)⁻¹ = 1 := by
    rw [← hk,← C_eq_natCast,← map_mul,← map_mul,mul_inv_cancel₀ hs,map_one]
  rw [next_taylor hn' hf]
  dsimp [r]
  rw [mul_neg,← mul_assoc,he,one_mul,add_neg_cancel]

theorem impossible {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hn : 1 < n) (hm : 1 < m) (hcop : Nat.Coprime n m)
    (hf : f.natDegree = n) (hg : g.natDegree = m) : False := by
  let ι := algebraMap K (AlgebraicClosure K)
  let σ := Polynomial.mapRingHom ι
  have hi : Function.Injective σ := Polynomial.map_injective ι ι.injective
  have hσ : ∀ p : K[X], (σ p).derivative = σ p.derivative := fun p => derivative_map p ι
  have h' : jac (f.map σ) (g.map σ) = C (C (ι c)) := by
    rw [jac_map σ hσ,hj,map_C]
    exact congrArg C (Polynomial.map_C ι)
  exact impossible_closed ((map_ne_zero_iff ι ι.injective).mpr hc) h' hn hm hcop
    ((natDegree_map_eq_of_injective hi f).trans hf)
    ((natDegree_map_eq_of_injective hi g).trans hg)


/- ### Return to the specified coordinate -/

section Transport

omit [CharZero K]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L266-L268 (via LTS Wiki)
def nested : MvPolynomial (Fin 2) K ≃ₐ[K] Plane K :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L585-L590 (via LTS Wiki)
lemma nested_degree (p : MvPolynomial (Fin 2) K) :
    (nested p).natDegree = MvPolynomial.degreeOf 0 p := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 p)).natDegree = _
  rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective,
    MvPolynomial.natDegree_finSuccEquiv]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L270-L271 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L302-L308 (via LTS Wiki)
lemma nested_jac (F : MvPolynomial.RegularFunction K (Fin 2) (Fin 2))
    (c : K) (h : F.Jacobian.det = MvPolynomial.C c) :
    jac (nested (F 0)) (nested (F 1)) = C (C (-c)) := by
  have he : nested F.Jacobian.det = -jac (nested (F 0)) (nested (F 1)) :=
    LinearCoordinate.nested_jacobian F
  have he' : nested (K := K) (MvPolynomial.C c) = C (C c) :=
    (nested (K := K)).commutes c
  rw [h,he'] at he
  rw [map_neg,map_neg,he,neg_neg]

end Transport

end

end CoprimePlane

theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3.H1 := by
  intro k _ _ F h hn hm _ _ hcop
  obtain ⟨c,hc,hj⟩ := h
  exact False.elim (CoprimePlane.impossible (neg_ne_zero.mpr hc)
    (CoprimePlane.nested_jac F c hj) hn hm hcop
    (CoprimePlane.nested_degree (F 0)) (CoprimePlane.nested_degree (F 1)))

