import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1
import Mathlib

/-!
# A common lower edge of a polynomial Jacobian pair
Credit: @mattdax
SPDX-License-Identifier: Apache-2.0

Weighted face calculus adapted from the coprime-degree argument by the same author
in PR 261795. All the needed lemmas are included here.

Start at a leading x coefficient with high order in y. Follow successive
supporting lines of weight (a,−1) with a>1. A dimension argument produces
an auxiliary polynomial whose leading bracket with the principal face
is nonzero and has zero second leading bracket. Counting multiplicities
gives a lattice point on the ray through the top of each edge. The last
edge before the diagonal is crossed gives all the required inequalities.
The last nonzero leading bracket construction follows the idea of
J. A. Guccione, J. J. Guccione and C. Valqui, arXiv 1401.1784,
Lemma 2.2 and Theorem 2.6.
-/

namespace PlaneFaces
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

lemma deriv_taylor {R : Type*} [CommRing R] (a : R) (p : R[X]) :
    (taylor a p).derivative = taylor a p.derivative := by
  simp [taylor_apply,derivative_comp]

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
    Below a b d (PlaneFaces.cell i j c) := by
  intro k l h
  rw [PlaneFaces.cell,coeff_monomial] at h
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

lemma Below.mono (hf : Below a b d f) (h : d ≤ e) : Below a b e f :=
  fun i j hij => (hf i j hij).trans h

lemma Below.sub (hf : Below a b d f) (hg : Below a b d g) : Below a b d (f-g) := by
  intro i j h
  rw [coeff_sub,coeff_sub] at h
  by_cases he : (f.coeff i).coeff j = 0
  · rw [he,zero_sub,neg_ne_zero] at h
    exact hg i j h
  exact hf i j he

lemma Below.mul (hf : Below a b d f) (hg : Below a b e g) : Below a b (d+e) (f*g) := by
  refine hf.induction (P := fun p => Below a b (d+e) (p*g)) ?_ ?_ ?_
  · rw [zero_mul]; exact Below.zero _ _ _
  · intro p q _ _ hp hq
    rw [add_mul]
    exact hp.add hq
  intro i j c hc
  refine hg.induction (P := fun p => Below a b (d+e) (cell i j c*p)) ?_ ?_ ?_
  · rw [mul_zero]; exact Below.zero _ _ _
  · intro p q _ _ hp hq
    rw [mul_add]
    exact hp.add hq
  intro k l v hv
  rw [cell_mul]
  apply Below.atom
  unfold wt at *
  push_cast
  linarith

lemma Below.scalar (a b : ℚ) (v : K) : Below a b 0 (C (C v)) := by
  simpa [cell] using Below.atom (a := a) (b := b) (d := 0) 0 0 v (by simp [wt])

lemma Below.pow (hf : Below a b d f) (n : ℕ) : Below a b (n*d) (f^n) := by
  induction n with
  | zero => simpa using Below.scalar a b (1 : K)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

lemma Below.bracket (hf : Below a b d f) (hg : Below a b e g) :
    Below a b (d+e-(a+b)) (jac f g) := by
  exact ((hf.dy_bound.mul hg.dx).mono (by linarith)).sub
    ((hf.dx.mul hg.dy_bound).mono (by linarith))

lemma top_exists (a b : ℚ) (f : Plane K) (hf : f ≠ 0) :
    ∃ d : ℚ, Below a b d f ∧ ∃ i j : ℕ, wt a b i j = d ∧ (f.coeff i).coeff j ≠ 0 := by
  have hs : (sites f).Nonempty := by
    obtain ⟨i,hi⟩ := (support_nonempty.mpr hf)
    obtain ⟨j,hj⟩ := support_nonempty.mpr (mem_support_iff.mp hi)
    exact ⟨(i,j),mem_sites.mpr (mem_support_iff.mp hj)⟩
  obtain ⟨⟨i,j⟩,h,hmax⟩ := (sites f).exists_max_image (fun p => wt a b p.1 p.2) hs
  exact ⟨wt a b i j,fun k l hkl => hmax (k,l) (mem_sites.mpr hkl),i,j,rfl,mem_sites.mp h⟩

/- Leading weights exist for each nonzero polynomial, including signed weights. -/

structure Lead (a b d : ℚ) (f : Plane K) : Prop where
  bound : Below a b d f
  nz : face a b d f ≠ 0

lemma Below.lead (hf : Below a b d f) (hb : b ≠ 0)
    {i j : ℕ} (hw : wt a b i j = d) (h : (f.coeff i).coeff j ≠ 0) :
    Lead a b d f := by
  refine ⟨hf,fun he => h ?_⟩
  rw [← hf.face_coeff hb hw,he,coeff_zero]

lemma lead_exists (a : ℚ) (hb : b ≠ 0) (hf : f ≠ 0) : ∃ d, Lead a b d f := by
  obtain ⟨d,hd,i,j,hw,h⟩ := top_exists a b f hf
  exact ⟨d,hd.lead hb hw h⟩

lemma Lead.upper (hf : Lead a b d f) (hb : b ≠ 0) :
    ∃ j : ℕ, wt a b (face a b d f).natDegree j = d ∧
      (f.coeff (face a b d f).natDegree).coeff j ≠ 0 := by
  apply hf.bound.of_face_coeff hb
  rw [coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hf.nz

lemma Lead.lower (hf : Lead a b d f) (hb : b ≠ 0) :
    ∃ j : ℕ, wt a b (face a b d f).natTrailingDegree j = d ∧
      (f.coeff (face a b d f).natTrailingDegree).coeff j ≠ 0 :=
  hf.bound.of_face_coeff hb (coeff_natTrailingDegree_ne_zero.mpr hf.nz)

lemma Lead.ne (hf : Lead a b d f) : f ≠ 0 := by
  rintro rfl
  exact hf.nz (face_zero _ _ _)

variable [CharZero K]

def bracketForm (d e : ℚ) (p q : K[X]) : K[X] :=
  C (d : K)*p*q.derivative - C (e : K)*p.derivative*q

lemma face_jac (hf : Below a b d f) (hg : Below a b e g) :
    C (b : K)*face a b (d+e-(a+b)) (jac f g) =
    bracketForm d e (face a b d f) (face a b e g) := by
  rw [jac,face_sub,show d+e-(a+b) = (d-b)+(e-a) by ring,
    hf.dy_bound.mul_face hg.dx,show (d-b)+(e-a) = (d-a)+(e-b) by ring,
    hf.dx.mul_face hg.dy_bound,hf.face_dx,hg.face_dx,bracketForm]
  linear_combination (face a b e g).derivative * hf.euler -
    (face a b d f).derivative * hg.euler

lemma jac_lead (hf : Lead a b d f) (hg : Lead a b e g)
    (hn : bracketForm d e (face a b d f) (face a b e g) ≠ 0) :
    Lead a b (d+e-(a+b)) (jac f g) := by
  refine ⟨hf.bound.bracket hg.bound, ?_⟩
  rw [← face_jac hf.bound hg.bound] at hn
  exact right_ne_zero_of_mul hn

omit [CharZero K] in
lemma degree_bracket (d e : ℚ) (p q : K[X]) :
    (X * bracketForm d e p q).natDegree ≤ p.natDegree + q.natDegree ∧
    (X * bracketForm d e p q).coeff (p.natDegree + q.natDegree) =
      ((d : K)*q.natDegree - (e : K)*p.natDegree) * p.leadingCoeff * q.leadingCoeff := by
  have hX (u : K[X]) : (X*u.derivative).natDegree ≤ u.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [euler_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]
  have he : X * bracketForm d e p q = C (d : K)*(p*(X*q.derivative)) -
      C (e : K)*(X*p.derivative*q) := by unfold bracketForm; ring
  rw [he]
  constructor
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le.trans (Nat.add_le_add_left (hX q) _)))
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le.trans (Nat.add_le_add_right (hX p) _)))
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le le_rfl (hX q),
    coeff_mul_add_eq_of_natDegree_le (hX p) le_rfl,euler_coeff,euler_coeff,
    coeff_natDegree,coeff_natDegree]
  ring

lemma leading_align {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (X * bracketForm d e p q).coeff (p.natDegree + q.natDegree) = 0) :
    d*q.natDegree = e*p.natDegree := by
  rw [(degree_bracket d e p q).2] at h
  have h' := (mul_eq_zero.mp h).resolve_right (leadingCoeff_ne_zero.mpr hq)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (leadingCoeff_ne_zero.mpr hp))
  exact_mod_cast he

lemma align {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (h : bracketForm d e p q = 0) :
    d*q.natDegree = e*p.natDegree :=
  leading_align hp hq (by rw [h,mul_zero,coeff_zero])

/- A finite-dimensional argument in the subalgebra generated by a Jacobian pair. -/

section Operators

omit [CharZero K]

def ham (f : Plane K) : Module.End K (Plane K) where
  toFun := jac f
  map_add' := by
    intro p q
    simp only [jac,map_add]
    ring
  map_smul' := by
    intro r p
    have h : dy (r • p) = r • dy p := by
      ext i : 1
      rw [dy_coeff,coeff_smul,derivative_smul,coeff_smul,dy_coeff]
    simp only [jac,RingHom.id_apply,derivative_smul,h,mul_smul_comm,smul_sub]

lemma ham_apply (f g : Plane K) : ham f g = jac f g := rfl

lemma ham_mul (f g p : Plane K) : ham f (g*p) = ham f g*p + g*ham f p := by
  simp only [ham_apply,jac,derivative_mul,Derivation.leibniz,smul_eq_mul]
  ring

lemma ham_pow (f g : Plane K) (j : ℕ) :
    ham f (g^j) = j*g^(j-1)*ham f g := by
  simp only [ham_apply,jac,derivative_pow,Derivation.leibniz_pow,C_eq_natCast,
    nsmul_eq_mul,smul_eq_mul]
  ring

lemma ham_self (f : Plane K) : ham f f = 0 := by rw [ham_apply,jac]; ring

lemma scalar_mul (v : K) (p : Plane K) : C (C v)*p = v • p := by
  ext i j
  rw [coeff_C_mul,coeff_C_mul,coeff_smul,coeff_smul,smul_eq_mul]

lemma ham_monomial {c : K} (h : jac f g = C (C c)) (i j : ℕ) :
    ham f (f^i*g^(j+1)) = (((j+1 : ℕ) : K)*c) • (f^i*g^j) := by
  rw [ham_mul,ham_pow,ham_pow,ham_self,ham_apply,h,Nat.add_sub_cancel,← scalar_mul]
  simp only [map_mul,C_eq_natCast]
  ring

lemma ham_iter_eq {c : K} (h : jac f g = C (C c)) (i j : ℕ) :
    (ham f ^ j) (f^i*g^j) = ((j.factorial : K)*c^j) • f^i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (ham f),Module.End.mul_apply,ham_monomial h,map_smul,ih,
      ← mul_smul,Nat.factorial_succ,pow_succ]
    push_cast
    congr 1
    ring

lemma ham_iter_zero {c : K} (h : jac f g = C (C c)) (i j t : ℕ) (ht : j < t) :
    (ham f ^ t) (f^i*g^j) = 0 := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le ht
  rw [hs,Nat.add_comm,pow_add,Module.End.mul_apply,pow_succ' (ham f),Module.End.mul_apply,
    ham_iter_eq h,map_smul,ham_pow,ham_self]
  simp

end Operators

abbrev Box (N : ℕ) := Fin (N+1) × Fin (N+1)

def mix {N : ℕ} (f g : Plane K) : (Box N → K) →ₗ[K] Plane K where
  toFun A := ∑ p : Box N, A p • (f ^ (p.1 : ℕ) * g ^ (p.2 : ℕ))
  map_add' := by intro A B; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro r A; simp [Finset.smul_sum,mul_smul]

omit [CharZero K] in
lemma mix_apply {N : ℕ} (f g : Plane K) (A : Box N → K) :
    mix f g A = ∑ p : Box N, A p • (f ^ (p.1 : ℕ) * g ^ (p.2 : ℕ)) := rfl

omit [CharZero K] in
lemma jac_flip {c : K} (h : jac f g = C (C c)) : jac g f = C (C (-c)) := by
  rw [map_neg,map_neg,← h,jac,jac]
  ring

lemma mix_ne {c : K} {N : ℕ} (hc : c ≠ 0) (h : jac f g = C (C c))
    {A : Box N → K} (hA : A ≠ 0) : mix f g A ≠ 0 := by
  classical
  let S := Finset.univ.filter fun p : Box N => A p ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hA
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨v,hv,hvmax⟩ := S.exists_max_image (fun p => p.2) hS
  let T := S.filter fun p => p.2 = v.2
  have hv' : v ∈ T := Finset.mem_filter.mpr ⟨hv,rfl⟩
  obtain ⟨z,hz,hzmax⟩ := T.exists_max_image (fun p => p.1) ⟨v,hv'⟩
  obtain ⟨hzS,hzv⟩ := Finset.mem_filter.mp hz
  have hAz : A z ≠ 0 := (Finset.mem_filter.mp hzS).2
  have hh (p : Box N) (_ : p ∈ Finset.univ) (hne : p ≠ z) :
      A p • ((ham g ^ (z.1 : ℕ)) ((ham f ^ (z.2 : ℕ))
        (f^(p.1 : ℕ) * g^(p.2 : ℕ)))) = 0 := by
    by_cases hp : A p = 0
    · simp [hp]
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
    have hj : p.2 ≤ z.2 := hzv.symm ▸ hvmax p hpS
    rcases hj.eq_or_lt with e|lt
    · have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hpS,e.trans hzv⟩
      have hi : p.1 < z.1 := lt_of_le_of_ne (hzmax p hpT)
        (fun he => hne (Prod.ext he e))
      have hu := ham_iter_zero (jac_flip h) 0 p.1 z.1 hi
      simp only [pow_zero,one_mul] at hu
      rw [e,ham_iter_eq h,map_smul,hu,smul_zero,smul_zero]
    rw [ham_iter_zero h _ _ _ lt,map_zero,smul_zero]
  intro he
  have hz' := congrArg (fun r => (ham g ^ (z.1 : ℕ)) ((ham f ^ (z.2 : ℕ)) r)) he
  simp only [mix_apply,map_sum,map_smul,map_zero] at hz'
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) hh,ham_iter_eq h,map_smul] at hz'
  have hu := ham_iter_eq (jac_flip h) 0 z.1
  simp only [pow_zero,one_mul] at hu
  rw [hu] at hz'
  have hn (j : ℕ) : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (smul_ne_zero hAz (smul_ne_zero (mul_ne_zero (hn _) (pow_ne_zero _ hc))
    (smul_ne_zero (mul_ne_zero (hn _) (pow_ne_zero _ (neg_ne_zero.mpr hc)))
      (one_ne_zero : (1 : Plane K) ≠ 0)))) hz'

omit [CharZero K] in
lemma mix_killed {c : K} {N : ℕ} (h : jac f g = C (C c)) (A : Box N → K) :
    (ham f ^ (N+1)) (mix f g A) = 0 := by
  rw [mix_apply,map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [map_smul,ham_iter_zero h _ _ _ p.2.isLt,smul_zero]

omit [CharZero K] in
lemma mix_size {N : ℕ} (A : Box N → K) (hf : Below 1 1 d f) (hg : Below 1 1 e g)
    (hd : 0 ≤ d) (he : 0 ≤ e) : Below 1 1 ((N : ℚ)*(d+e)) (mix f g A) := by
  rw [mix_apply]
  suffices aux : ∀ S : Finset (Box N),
      Below 1 1 ((N : ℚ)*(d+e)) (∑ p ∈ S, A p • (f ^ (p.1 : ℕ) * g ^ (p.2 : ℕ))) from
    aux _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Below.zero _ _ _
  | insert p S hp ih =>
    rw [Finset.sum_insert hp,← scalar_mul]
    refine Below.add (Below.mono ((Below.scalar 1 1 _).mul ((hf.pow _).mul (hg.pow _))) ?_) ih
    rw [zero_add,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ p.1.isLt)) hd)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.isLt)) he)

omit [CharZero K] in
lemma total_bound (f : Plane K) : ∃ N : ℕ, Below 1 1 N f := by
  by_cases h : f = 0
  · subst f
    exact ⟨0,Below.zero _ _ _⟩
  obtain ⟨d,hf,i,j,hij,_⟩ := top_exists 1 1 f h
  exact ⟨i+j,by simpa [← hij,wt] using hf⟩

/-- Coefficient projection on the ray of the upper endpoint, indexed
by ordinary total degree. -/
def ray (K : Type*) [Field K] (u v N : ℕ) : Plane K →ₗ[K] (Fin N → K) where
  toFun p k := (p.coeff (k.val*u/(u+v))).coeff (k.val*v/(u+v))
  map_add' := by intro p q; ext k; simp
  map_smul' := by intro r p; ext k; simp [coeff_smul]

lemma off_ray {c : K} (hc : c ≠ 0) (h : jac f g = C (C c)) {u v : ℕ}
    (huv : 0 < u+v) : ∃ (H : Plane K) (t : ℕ), H ≠ 0 ∧ (ham f ^ t) H = 0 ∧
      ∀ i j : ℕ, v*i = u*j → (H.coeff i).coeff j = 0 := by
  obtain ⟨B,hB⟩ := total_bound f
  obtain ⟨D,hD⟩ := total_bound g
  let N := B+D+1
  let T := N*(B+D)+1
  let L : (Box N → K) →ₗ[K] (Fin T → K) := (ray K u v T).comp (mix f g)
  have hd : Module.finrank K (Fin T → K) < Module.finrank K (Box N → K) := by
    simp only [Module.finrank_pi,Fintype.card_fin,Box,Fintype.card_prod]
    dsimp [T,N]
    nlinarith
  obtain ⟨A,hA,hA'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := L) hd)
  have hz : ray K u v T (mix f g A) = 0 := hA
  refine ⟨mix f g A,N+1,mix_ne hc h hA',mix_killed h A,?_⟩
  intro i j he
  by_contra hn
  have hm := mix_size A hB hD (Nat.cast_nonneg B) (Nat.cast_nonneg D) i j hn
  have hle : i+j ≤ N*(B+D) := by
    simp only [wt,one_mul] at hm
    exact_mod_cast hm
  let k : Fin T := ⟨i+j,Nat.lt_succ_of_le hle⟩
  have hi : k.val*u/(u+v) = i := by
    have heq : k.val*u = i*(u+v) := by
      change (i+j)*u = _
      nlinarith
    rw [heq,Nat.mul_div_cancel _ huv]
  have hj : k.val*v/(u+v) = j := by
    have heq : k.val*v = j*(u+v) := by
      change (i+j)*v = _
      nlinarith
    rw [heq,Nat.mul_div_cancel _ huv]
  have h0 := congrFun hz k
  change ((mix f g A).coeff (k.val*u/(u+v))).coeff (k.val*v/(u+v)) = 0 at h0
  rw [hi,hj] at h0
  exact hn h0

lemma not_aligned (hf : Lead a b d f) (hg : Lead a b e g) (hb : b ≠ 0)
    {u v : ℕ} (hu : (face a b d f).natDegree = u) (hv : wt a b u v = d)
    (h : ∀ i j : ℕ, v*i = u*j → (g.coeff i).coeff j = 0) :
    bracketForm d e (face a b d f) (face a b e g) ≠ 0 := by
  intro hz
  obtain ⟨j,hj,hc⟩ := hg.upper hb
  have he := align hf.nz hg.nz hz
  generalize (face a b e g).natDegree = i at hj hc he
  rw [hu,← hv,← hj] at he
  apply hc
  apply h
  unfold wt at he
  suffices hv' : (v : ℚ)*i = u*(j : ℚ) by exact_mod_cast hv'
  apply mul_left_cancel₀ hb
  linarith

lemma last_bracket (hf : Lead a b d f) (hg : Lead a b e g)
    (hne : bracketForm d e (face a b d f) (face a b e g) ≠ 0)
    {t : ℕ} (hkill : (ham f ^ t) g = 0) :
    ∃ (H : Plane K) (h : ℚ), Lead a b h H ∧ Lead a b (d+h-(a+b)) (jac f H) ∧
      bracketForm d (d+h-(a+b)) (face a b d f)
        (face a b (d+h-(a+b)) (jac f H)) = 0 := by
  induction t generalizing g e with
  | zero =>
    rw [pow_zero] at hkill
    exact (hg.ne hkill).elim
  | succ t ih =>
    have hj := jac_lead hf hg hne
    by_cases hz : bracketForm d (d+e-(a+b)) (face a b d f)
        (face a b (d+e-(a+b)) (jac f g)) = 0
    · exact ⟨g,e,hg,hj,hz⟩
    rw [pow_succ,Module.End.mul_apply,ham_apply] at hkill
    exact ih hj hz hkill

theorem witness {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead a b d f) (hd : 0 < d) (hb : b ≠ 0) :
    ∃ (H : Plane K) (h : ℚ), Lead a b h H ∧ Lead a b (d+h-(a+b)) (jac f H) ∧
      bracketForm d (d+h-(a+b)) (face a b d f)
        (face a b (d+h-(a+b)) (jac f H)) = 0 := by
  obtain ⟨v,hv,_⟩ := hf.upper hb
  have hp : 0 < (face a b d f).natDegree + v := by
    by_contra! h
    have he : (face a b d f).natDegree = 0 := by omega
    have he' : v = 0 := by omega
    simp [wt,he,he',hd.ne] at hv
  obtain ⟨H,t,hn,hk,hr⟩ := off_ray hc hj hp
  obtain ⟨e,hH⟩ := lead_exists a hb hn
  exact last_bracket hf hH (not_aligned hf hH hb rfl hv hr) hk

/- The auxiliary bracket detects each distinct root of the principal face. -/

variable {p q v : K[X]}

lemma trailing_align (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (X * bracketForm d e p q).coeff (p.natTrailingDegree + q.natTrailingDegree) = 0) :
    d*q.natTrailingDegree = e*p.natTrailingDegree := by
  have he : X * bracketForm d e p q = C (d : K)*(p*(X*q.derivative)) -
      C (e : K)*(X*p.derivative*q) := by unfold bracketForm; ring
  have hX (u : K[X]) (i : ℕ) (hi : i < u.natTrailingDegree) :
      (X*u.derivative).coeff i = 0 := by
    rw [euler_coeff,coeff_eq_zero_of_lt_natTrailingDegree hi,zero_mul]
  rw [he,coeff_sub,coeff_C_mul,coeff_C_mul,
    first_term (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h) (hX q),
    first_term (hX p) (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h),
    euler_coeff,euler_coeff] at h
  suffices (d : K)*q.natTrailingDegree = (e : K)*p.natTrailingDegree by exact_mod_cast this
  apply mul_right_cancel₀ (mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hp)
    (coeff_natTrailingDegree_ne_zero.mpr hq))
  linear_combination h

lemma align_trailing (hp : p ≠ 0) (hq : q ≠ 0) (h : bracketForm d e p q = 0) :
    d*q.natTrailingDegree = e*p.natTrailingDegree :=
  trailing_align hp hq (by rw [h,mul_zero,coeff_zero])

omit [CharZero K] in
lemma taylor_bracket (d e : ℚ) (p q : K[X]) (r : K) :
    taylor r (bracketForm d e p q) = bracketForm d e (taylor r p) (taylor r q) := by
  simp only [bracketForm,map_sub,taylor_mul,taylor_C,deriv_taylor]

lemma at_zero {σ : ℚ} {c : K} (hd : 0 < d) (hs : 0 < σ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v)
    (hw : bracketForm d (d+e-σ) p v = 0) :
    v.natTrailingDegree + (if 0 < p.natTrailingDegree then 1 else 0) ≤
      p.natTrailingDegree + q.natTrailingDegree := by
  have h := align_trailing hp hv hw
  split_ifs with ht
  · by_contra! hlt
    have hl : p.natTrailingDegree + q.natTrailingDegree ≤ v.natTrailingDegree := by omega
    have hi : (X * bracketForm d e p q).coeff
        (p.natTrailingDegree + q.natTrailingDegree) = 0 := by
      rw [he,mul_left_comm,coeff_C_mul]
      generalize p.natTrailingDegree + q.natTrailingDegree = i at hl ⊢
      cases i with
      | zero => simp
      | succ i =>
        rw [coeff_X_mul,coeff_eq_zero_of_lt_natTrailingDegree hl,mul_zero]
    have he' := trailing_align hp hq hi
    have ht' : 0 < (p.natTrailingDegree : ℚ) := by exact_mod_cast ht
    have hl' : (p.natTrailingDegree : ℚ) + q.natTrailingDegree ≤ v.natTrailingDegree :=
      by exact_mod_cast hl
    linarith [mul_pos hs ht',mul_le_mul_of_nonneg_left hl' hd.le]
  have ht' : p.natTrailingDegree = 0 := by omega
  rw [ht',Nat.cast_zero,mul_zero] at h
  have : v.natTrailingDegree = 0 := by exact_mod_cast (mul_eq_zero.mp h).resolve_left hd.ne'
  omega

lemma count_bound [IsAlgClosed K] [DecidableEq K] {σ : ℚ} {c : K}
    (hd : 0 < d) (hs : 0 < σ) (hp : p ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v) (hw : bracketForm d (d+e-σ) p v = 0) :
    v.natDegree + p.roots.toFinset.card ≤ p.natDegree + q.natDegree := by
  have hle : v.roots + p.roots.dedup ≤ p.roots + q.roots := by
    apply Multiset.le_iff_count.mpr
    intro r
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_dedup]
    simp only [← Multiset.count_pos,count_roots,rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
    have hz := congrArg (taylor r) he
    rw [taylor_bracket,taylor_mul,taylor_C] at hz
    have hz' := congrArg (taylor r) hw
    rw [taylor_bracket,map_zero] at hz'
    exact at_zero hd hs (mt (taylor_eq_zero r p).mp hp)
      (mt (taylor_eq_zero r q).mp hq) (mt (taylor_eq_zero r v).mp hv) hz hz'
  have h := Multiset.card_le_card hle
  rw [Multiset.card_add,Multiset.card_add] at h
  rw [(IsAlgClosed.splits v).natDegree_eq_card_roots,
    (IsAlgClosed.splits p).natDegree_eq_card_roots,
    (IsAlgClosed.splits q).natDegree_eq_card_roots]
  exact h

omit [CharZero K] in
lemma large_root [IsAlgClosed K] [DecidableEq K] (hp : 0 < p.natDegree)
    {k : ℕ} (hk : p.roots.toFinset.card ≤ k) :
    ∃ r : K, p.natDegree ≤ k*(taylor r p).natTrailingDegree := by
  have he := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have hs : p.roots.toFinset.Nonempty := by
    rw [he] at hp
    obtain ⟨r,hr⟩ := Multiset.card_pos_iff_exists_mem.mp hp
    exact ⟨r,Multiset.mem_toFinset.mpr hr⟩
  obtain ⟨r,_,hr⟩ := p.roots.toFinset.exists_max_image (fun x => p.roots.count x) hs
  refine ⟨r,?_⟩
  calc
    p.natDegree = ∑ s ∈ p.roots.toFinset, p.roots.count s :=
      he.trans p.roots.toFinset_sum_count_eq.symm
    _ ≤ ∑ _s ∈ p.roots.toFinset, p.roots.count r := Finset.sum_le_sum hr
    _ = p.roots.toFinset.card * (taylor r p).natTrailingDegree := by
      rw [Finset.sum_const,smul_eq_mul,count_roots,rootMultiplicity_eq_natTrailingDegree,
        taylor_apply]
    _ ≤ _ := Nat.mul_le_mul_right _ hk

lemma align_y {i j u v : ℕ} (hb : b ≠ 0)
    (hf : wt a b i j = d) (hg : wt a b u v = e)
    (h : d*u = e*i) : d*v = e*j := by
  apply mul_left_cancel₀ hb
  unfold wt at hf hg
  linear_combination d*hg - e*hf - a*h

lemma lower_degree_align {c : K} (hc : c ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v)
    (h : v.natDegree + 1 < p.natDegree + q.natDegree) :
    d*q.natDegree = e*p.natDegree := by
  refine leading_align hp hq ?_
  apply coeff_eq_zero_of_natDegree_lt
  rwa [he,natDegree_X_mul (mul_ne_zero (C_ne_zero.mpr hc) hv),natDegree_C_mul hc]

lemma difference_scale {σ : ℚ} {u v w : ℕ} (hd : 0 < d) (hs : 0 < σ)
    (hf : d*v = e*u) (hg : d*w = (d+e-σ)*u) :
    d*(↑(u+v-w : ℕ) : ℚ) = σ*u := by
  have hle : (w : ℚ) ≤ u+v := by
    apply le_of_mul_le_mul_left _ hd
    linarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℚ) u)]
  have hle' : w ≤ u+v := by exact_mod_cast hle
  rw [Nat.cast_sub hle',Nat.cast_add]
  linarith

/-- The projected upper face either has just one distinct root, or
the ray through its upper endpoint meets a second lattice point
on the line of weight a+b. -/
theorem face_size [IsAlgClosed K] [DecidableEq K] {c : K} (hc : c ≠ 0)
    (hj : jac f g = C (C c)) (hf : Lead a b d f)
    (hd : 0 < d) (hb : b ≠ 0) (hs : 0 < a+b)
    {i j : ℕ} (hi : (face a b d f).natDegree = i) (hw : wt a b i j = d) :
    ∃ k : ℕ, (face a b d f).roots.toFinset.card ≤ k ∧
      (k = 1 ∨ (2 ≤ k ∧ d*k = (a+b)*i ∧ ∃ l : ℕ, d*l = (a+b)*j)) := by
  obtain ⟨H,h,hh,hv,hz⟩ := witness hc hj hf hd hb
  let p := face a b d f
  let q := face a b h H
  let v := face a b (d+h-(a+b)) (jac f H)
  have he : bracketForm d h p q = C (b : K)*v := (face_jac hf.bound hh.bound).symm
  have hv' : v ≠ 0 := hv.nz
  have hb' : (b : K) ≠ 0 := by exact_mod_cast hb
  have hcnt : v.natDegree + p.roots.toFinset.card ≤ p.natDegree + q.natDegree :=
    count_bound hd hs hf.nz hh.nz hv' he hz
  by_cases h1 : p.roots.toFinset.card ≤ 1
  · exact ⟨1,h1,.inl rfl⟩
  have hlt : v.natDegree + 1 < p.natDegree + q.natDegree := by omega
  have ht := lower_degree_align hb' hf.nz hh.nz hv' he hlt
  have ht' := align hf.nz hv' hz
  obtain ⟨l,hl,_⟩ := hh.upper hb
  obtain ⟨m,hm,_⟩ := hv.upper hb
  rw [← hi] at hw
  have h₁ := align_y hb hw hl ht
  have h₂ := align_y hb hw hm ht'
  refine ⟨p.natDegree+q.natDegree-v.natDegree,?_,.inr ⟨?_,?_,
    ⟨j+l-m,difference_scale hd hs h₁ h₂⟩⟩⟩
  · change p.roots.toFinset.card ≤ _
    omega
  · omega
  rw [← hi]
  exact difference_scale hd hs ht ht'

/- Moving the supporting line. The two polygons are scaled by r and s. -/

variable {A : ℚ} {z r s u v i j : ℕ}

section Support

omit [CharZero K]

lemma wt_scale (a b : ℚ) (z u v : ℕ) :
    wt a b (z*u) (z*v) = z * wt a b u v := by
  unfold wt
  push_cast
  ring

structure Anchor (A b : ℚ) (z u v : ℕ) (f : Plane K) : Prop where
  bound : Below A b (z*wt A b u v) f
  site : (f.coeff (z*u)).coeff (z*v) ≠ 0
  lower : ∀ i j : ℕ, i < z*u → (f.coeff i).coeff j ≠ 0 →
    wt A b i j < z*wt A b u v

structure Crest (a b : ℚ) (z u v : ℕ) (f : Plane K) : Prop where
  bound : Below a b (z*wt a b u v) f
  site : (f.coeff (z*u)).coeff (z*v) ≠ 0
  degree : (face a b (z*wt a b u v) f).natDegree = z*u

lemma Crest.lead (h : Crest a b z u v f) (hb : b ≠ 0) :
    Lead a b (z*wt a b u v) f :=
  h.bound.lead hb (wt_scale a b z u v) h.site

def tilt (b : ℚ) (n l i j : ℕ) : ℚ := b*(j-(l : ℚ))/(n-(i : ℚ))

lemma tilt_le {n l i j : ℕ} (hi : i < n) :
    tilt b n l i j ≤ a ↔ wt a b i j ≤ wt a b n l := by
  have h : (i : ℚ) < n := by exact_mod_cast hi
  rw [tilt,div_le_iff₀ (sub_pos.mpr h),wt,wt]
  constructor <;> intro h' <;> linarith

lemma tilt_lt {n l i j : ℕ} (hi : i < n) :
    tilt b n l i j < a ↔ wt a b i j < wt a b n l := by
  have h : (i : ℚ) < n := by exact_mod_cast hi
  rw [tilt,div_lt_iff₀ (sub_pos.mpr h),wt,wt]
  constructor <;> intro h' <;> linarith

def choices (f : Plane K) (b : ℚ) (n l : ℕ) : Finset ℚ :=
  ((sites f).filter fun p => p.1 < n).image fun p => tilt b n l p.1 p.2

lemma mem_choices {n l : ℕ} :
    a ∈ choices f b n l ↔
      ∃ i j : ℕ, i < n ∧ (f.coeff i).coeff j ≠ 0 ∧ tilt b n l i j = a := by
  simp only [choices,Finset.mem_image,Finset.mem_filter,Prod.exists,mem_sites]
  exact ⟨fun ⟨i,j,⟨h,h'⟩,e⟩ => ⟨i,j,h',h,e⟩,fun ⟨i,j,h,h',e⟩ => ⟨i,j,⟨h',h⟩,e⟩⟩

lemma Anchor.smaller (h : Anchor A b z u v f) (ha : a ∈ choices f b (z*u) (z*v)) :
    a < A := by
  obtain ⟨i,j,hi,hc,he⟩ := mem_choices.mp ha
  rw [← he,tilt_lt hi,wt_scale]
  exact h.lower i j hi hc

lemma Anchor.bound_right (h : Anchor A b z u v f) (ha : a < A)
    {i j : ℕ} (hi : z*u < i) (hc : (f.coeff i).coeff j ≠ 0) :
    wt a b i j < z*wt a b u v := by
  have he := h.bound i j hc
  rw [← wt_scale] at he ⊢
  have h' : ((z*u : ℕ) : ℚ) < i := by exact_mod_cast hi
  unfold wt at he ⊢
  linarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr h')]

lemma Anchor.move (h : Anchor A b z u v f) (ha : a < A) (hb : b ≠ 0)
    (ht : ∀ t ∈ choices f b (z*u) (z*v), t ≤ a) : Crest a b z u v f := by
  have hp : Below a b (z*wt a b u v) f := by
    intro i j hc
    rcases lt_trichotomy i (z*u) with hi|hi|hi
    · rw [← wt_scale,← tilt_le hi]
      exact ht _ (mem_choices.mpr ⟨i,j,hi,hc,rfl⟩)
    · subst i
      have he := h.bound _ _ hc
      rw [← wt_scale] at he ⊢
      unfold wt at he ⊢
      linarith
    exact (h.bound_right ha hi hc).le
  refine ⟨hp,h.site, natDegree_eq_of_le_of_coeff_ne_zero ?_
    (by rw [hp.face_coeff hb (wt_scale a b z u v)]; exact h.site)⟩
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  by_contra he
  obtain ⟨j,hw,hc⟩ := hp.of_face_coeff hb he
  exact (h.bound_right ha hi hc).ne hw

lemma Crest.tie (h : Crest a b z u v f) (hb : b ≠ 0)
    (ha : a ∈ choices f b (z*u) (z*v)) :
    (face a b (z*wt a b u v) f).natTrailingDegree < z*u := by
  obtain ⟨i,j,hi,hc,he⟩ := mem_choices.mp ha
  have hw : wt a b i j = z*wt a b u v := by
    rw [← wt_scale]
    exact le_antisymm ((tilt_le hi).mp he.le) (not_lt.mp (mt (tilt_lt hi).mpr he.not_lt))
  rw [← h.bound.face_coeff hb hw] at hc
  exact lt_of_le_of_lt (natTrailingDegree_le_of_ne_zero hc) hi

lemma next_line {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hu : 0 < u) (hb : b ≠ 0)
    (hf : Anchor A b r u v f) (hg : Anchor A b s u v g) :
    ∃ a : ℚ, a < A ∧ Crest a b r u v f ∧ Crest a b s u v g ∧
      ((face a b (r*wt a b u v) f).natTrailingDegree < r*u ∨
       (face a b (s*wt a b u v) g).natTrailingDegree < s*u) := by
  let S := choices f b (r*u) (r*v) ∪ choices g b (s*u) (s*v)
  have hS : S.Nonempty := by
    rcases (origin hc hj).1 with h|h
    · exact ⟨_,Finset.mem_union_left _ (mem_choices.mpr
        ⟨1,0,lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hu),h,rfl⟩)⟩
    exact ⟨_,Finset.mem_union_right _ (mem_choices.mpr
      ⟨1,0,lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hu),h,rfl⟩)⟩
  let a := S.max' hS
  have hsel := Finset.mem_union.mp (S.max'_mem hS)
  have ha : a < A := hsel.elim hf.smaller hg.smaller
  have hp := hf.move ha hb (fun _ h => Finset.le_max' S _ (Finset.mem_union_left _ h))
  have hq := hg.move ha hb (fun _ h => Finset.le_max' S _ (Finset.mem_union_right _ h))
  exact ⟨a,ha,hp,hq,hsel.imp (hp.tie hb) (hq.tie hb)⟩

end Support

omit [CharZero K] in
lemma split_ratio (hr : 0 < r) (hcop : Nat.Coprime r s) {x y : ℕ}
    (he : s*x = r*y) : ∃ i : ℕ, x = r*i ∧ y = s*i := by
  have hd : r ∣ x := hcop.dvd_of_dvd_mul_left ⟨_,he⟩
  obtain ⟨i,hi⟩ := hd
  rw [hi,mul_left_comm] at he
  exact ⟨i,hi,(Nat.eq_of_mul_eq_mul_left hr he).symm⟩

omit [CharZero K] in
lemma Crest.bottom (h : Crest a b z u v f) (hb : b ≠ 0)
    (hi : (face a b (z*wt a b u v) f).natTrailingDegree = z*i)
    (hc : (f.coeff (z*i)).coeff (z*j) ≠ 0) (he : wt a b i j = wt a b u v) :
    Anchor a b z i j f := by
  have h' := h.bound
  refine ⟨by rwa [he],hc,?_⟩
  intro k l hk hkl
  rw [he]
  refine lt_of_le_of_ne (h' k l hkl) ?_
  intro hw
  rw [← h'.face_coeff hb hw] at hkl
  exact hkl (coeff_eq_zero_of_lt_natTrailingDegree (by omega))

lemma next_anchor {c : K} (hj : jac f g = C (C c))
    (hr : 0 < r) (hcop : Nat.Coprime r s) (hb : b ≠ 0)
    (hf : Crest a b r u v f) (hg : Crest a b s u v g)
    (ht : (face a b (r*wt a b u v) f).natTrailingDegree < r*u ∨
          (face a b (s*wt a b u v) g).natTrailingDegree < s*u)
    (hp : 0 < wt a b u v) (hd : a+b < (r : ℚ)*wt a b u v + s*wt a b u v) :
    ∃ i j : ℕ, i < u ∧ wt a b i j = wt a b u v ∧
      (face a b (r*wt a b u v) f).natTrailingDegree = r*i ∧
      (face a b (s*wt a b u v) g).natTrailingDegree = s*i ∧
      Anchor a b r i j f ∧ Anchor a b s i j g := by
  have lf := hf.lead hb
  have lg := hg.lead hb
  have he := order_ratio lf.nz lg.nz (face_relation hp hd hf.bound hg.bound hj)
  obtain ⟨i,hpi,hqi⟩ := split_ratio hr hcop he
  obtain ⟨y₁,hw₁,hc₁⟩ := lf.lower hb
  obtain ⟨y₂,hw₂,hc₂⟩ := lg.lower hb
  rw [hpi] at hw₁ hc₁ ht
  rw [hqi] at hw₂ hc₂ ht
  have hi := ht.elim (fun h => Nat.lt_of_mul_lt_mul_left h)
    (fun h => Nat.lt_of_mul_lt_mul_left h)
  have hy : s*y₁ = r*y₂ := by
    unfold wt at hw₁ hw₂
    push_cast at hw₁ hw₂
    suffices (s : ℚ)*y₁ = r*(y₂ : ℚ) by exact_mod_cast this
    apply mul_left_cancel₀ hb
    linear_combination s*hw₁ - r*hw₂
  obtain ⟨j,hy₁,hy₂⟩ := split_ratio hr hcop hy
  rw [hy₁,wt_scale] at hw₁
  have hw := mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℚ) ≠ 0) hw₁
  rw [hy₁] at hc₁
  rw [hy₂] at hc₂
  exact ⟨i,j,hi,hw,hpi,hqi,hf.bottom hb hpi hc₁ hw,hg.bottom hb hqi hc₂ hw⟩

/- The edge descending from a high-order finite root. -/

omit [CharZero K] in
lemma at_least_two [IsAlgClosed K] [DecidableEq K]
    (h₀ : 0 < p.natTrailingDegree) (h : p.natTrailingDegree < p.natDegree) :
    1 < p.roots.toFinset.card := by
  by_contra! hh
  have hm : 0 ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset,← Multiset.count_pos,count_roots,
      rootMultiplicity_eq_natTrailingDegree']
    exact h₀
  have hs : p.roots.toFinset = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hm,fun x hx => Finset.card_le_one.mp hh x hx 0 hm⟩
  have hc := p.roots.toFinset_sum_count_eq
  rw [hs,Finset.sum_singleton,count_roots,rootMultiplicity_eq_natTrailingDegree',
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hc
  exact h.ne hc

omit [CharZero K] in
lemma anchor_negative (hu : 0 < z*u) (h : f.natDegree = z*u)
    (h' : f.leadingCoeff.natTrailingDegree = z*v) (ha : ((z*v : ℕ) : ℚ) < A) :
    Anchor A (-1) z u v f := by
  have hl (i j : ℕ) (hi : i < z*u) : wt A (-1) i j < z*wt A (-1) u v := by
    have hi' : (i : ℚ)+1 ≤ z*u := by exact_mod_cast hi
    have hA : 0 < A := lt_of_le_of_lt (Nat.cast_nonneg _) ha
    unfold wt
    push_cast at ha
    linarith [mul_le_mul_of_nonneg_left hi' hA.le,Nat.cast_nonneg (α := ℚ) j]
  have ht : f.coeff (z*u) = f.leadingCoeff := by rw [← h,coeff_natDegree]
  refine ⟨?_,?_,fun i j hi _ => hl i j hi⟩
  · intro i j hc
    rcases lt_trichotomy i (z*u) with hi|hi|hi
    · exact (hl i j hi).le
    · subst i
      rw [ht] at hc
      have hh := natTrailingDegree_le_of_ne_zero hc
      rw [h'] at hh
      rw [← wt_scale]
      unfold wt
      have : ((z*v : ℕ) : ℚ) ≤ j := by exact_mod_cast hh
      linarith
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),coeff_zero] at hc
    exact (hc rfl).elim
  rw [ht,← h']
  exact coeff_natTrailingDegree_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)))

omit [CharZero K] in
lemma negative_height (hz : 1 < z) (hu : 0 < u) (hv : u ≤ v)
    (h : a ≤ z * wt a (-1) u v) : 1 < a := by
  have hz' : (1 : ℚ) < z := by exact_mod_cast hz
  have hu' : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have hv' : (u : ℚ) ≤ v := by exact_mod_cast hv
  by_contra! ha
  have hzu : (1 : ℚ) < z*(u : ℚ) := by nlinarith
  unfold wt at h
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hzu).le,
    mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (α := ℚ) z)]

lemma negative_step [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hu : 0 < u) (hv : u ≤ v)
    (hf : Anchor A (-1) r u v f) (hg : Anchor A (-1) s u v g) :
    ∃ (a : ℚ) (i j k l : ℕ), 1 < a ∧ i < u ∧ 0 < i ∧ j < v ∧
      wt a (-1) i j = wt a (-1) u v ∧
      2 ≤ k ∧ wt a (-1) u v * k = (a-1)*u ∧ wt a (-1) u v * l = (a-1)*v ∧
      Anchor a (-1) r i j f ∧ Anchor a (-1) s i j g := by
  classical
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  obtain ⟨a,_,h₁,h₂,ht⟩ := next_line hc hj hr hs hu hb hf hg
  have hr' : (1 : ℚ) < r := by exact_mod_cast hr
  have hs' : (1 : ℚ) < s := by exact_mod_cast hs
  have hx : a ≤ r*wt a (-1) u v ∨ a ≤ s*wt a (-1) u v := by
    rcases (origin hc hj).1 with h|h
    · left; simpa [wt] using h₁.bound 1 0 h
    right; simpa [wt] using h₂.bound 1 0 h
  have ha := hx.elim (negative_height hr hu hv) (negative_height hs hu hv)
  have hp : 0 < wt a (-1) u v := by
    rcases hx with hx|hx
    · exact pos_of_mul_pos_right (by linarith : 0 < r*wt a (-1) u v) (by linarith : (0:ℚ) ≤ r)
    exact pos_of_mul_pos_right (by linarith : 0 < s*wt a (-1) u v) (by linarith : (0:ℚ) ≤ s)
  have hd : a + (-1) < r*wt a (-1) u v + s*wt a (-1) u v := by
    rcases hx with hx|hx <;>
      linarith [mul_pos (zero_lt_one.trans hr') hp,mul_pos (zero_lt_one.trans hs') hp]
  obtain ⟨i,j,hi,he,hpi,_,hp',hq'⟩ :=
    next_anchor hj (by omega) hcop hb h₁ h₂ ht hp hd
  have hi' : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at he
    simp only [wt,Nat.cast_zero,mul_zero,zero_add] at he hp
    linarith [Nat.cast_nonneg (α := ℚ) j]
  have hj' : j < v := by
    have hiq : (i : ℚ) < u := by exact_mod_cast hi
    suffices (j : ℚ) < v by exact_mod_cast this
    unfold wt at he
    linarith [mul_pos (zero_lt_one.trans ha) (sub_pos.mpr hiq)]
  obtain ⟨k,hk,hk'⟩ := face_size hc hj (h₁.lead hb)
    (mul_pos (zero_lt_one.trans hr') hp) hb (by linarith) h₁.degree (wt_scale a (-1) r u v)
  have hm := at_least_two
    (show 0 < (face a (-1) (r*wt a (-1) u v) f).natTrailingDegree by
      rw [hpi]; exact Nat.mul_pos (by omega) hi')
    (by rw [hpi,h₁.degree]; exact Nat.mul_lt_mul_of_pos_left hi (by omega))
  obtain ⟨hk₀,hku,l,hlv⟩ := hk'.resolve_left (by omega)
  refine ⟨a,i,j,k,l,ha,hi,hi',hj',he,hk₀,?_,?_,hp',hq'⟩
  · push_cast at hku
    apply mul_left_cancel₀ (zero_lt_one.trans hr').ne'
    linarith
  push_cast at hlv
  apply mul_left_cancel₀ (zero_lt_one.trans hr').ne'
  linarith

lemma crossing_arithmetic {k l : ℕ} (ha : 1 < a) (hi : i < u) (hj : j < v)
    (hij : j < i) (hw : wt a (-1) i j = wt a (-1) u v) (hk : 2 ≤ k)
    (hku : wt a (-1) u v * k = (a-1)*u) (hlv : wt a (-1) u v * l = (a-1)*v) :
    u < v ∧ k*i < u ∧ k*v = l*u ∧ (k-1)*(v-j) = (l-1)*(u-i) := by
  have hk' : (1 : ℚ) < k := by exact_mod_cast (show 1 < k by omega)
  have hij' : (j : ℚ) < i := by exact_mod_cast hij
  have hpos : 0 < wt a (-1) u v := by
    rw [← hw,wt]
    linarith [mul_nonneg (sub_pos.mpr ha).le (Nat.cast_nonneg (α := ℚ) i)]
  have h₁ : (u : ℚ) < v := by
    have h := mul_lt_mul_of_pos_left hk' hpos
    rw [hku] at h
    unfold wt at h
    linarith
  have h₂ : (k : ℚ)*i < u := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha).le
    rw [← hku,← hw,wt]
    linarith [mul_pos (zero_lt_one.trans hk') (sub_pos.mpr hij')]
  have h₃ : (k : ℚ)*v = l*(u : ℚ) := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (v : ℚ) * hku - (u : ℚ) * hlv
  have hl : (1 : ℚ) < l := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℚ) u)
    linarith [mul_pos (sub_pos.mpr hk') (Nat.cast_pos.mpr (show 0 < v by omega) : 0 < (v : ℚ))]
  have h₄ : a*((k:ℚ)-1) = (l : ℚ)-1 := by
    apply mul_left_cancel₀ hpos.ne'
    unfold wt at *
    linear_combination a*hku - hlv
  have h₅ : a*((u:ℚ)-i) = (v:ℚ)-j := by unfold wt at hw; linarith
  refine ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃,?_⟩
  have hl' : 1 ≤ l := by exact_mod_cast hl.le
  suffices h : (((k-1)*(v-j) : ℕ) : ℚ) = (((l-1)*(u-i) : ℕ) : ℚ) by
    exact_mod_cast h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub hj.le,
    Nat.cast_sub hl',Nat.cast_sub hi.le,Nat.cast_one,← h₄,← h₅]
  ring

omit [CharZero K] in
lemma crossing_bound (hi : i < u) (hj : j < v)
    (hw : wt a (-1) i j = wt a (-1) u v) (h : Anchor a (-1) z i j f)
    (x y : ℕ) (hc : (f.coeff x).coeff y ≠ 0) :
    (v-j)*x+(u-i)*(z*v) ≤ (v-j)*(z*u)+(u-i)*y := by
  have h' := h.bound _ _ hc
  rw [hw] at h'
  unfold wt at h' hw
  have ht : a*((u:ℚ)-i) = (v:ℚ)-j := by linarith
  have hi' : (i : ℚ) < u := by exact_mod_cast hi
  suffices (((v-j)*x+(u-i)*(z*v) : ℕ) : ℚ) ≤ (((v-j)*(z*u)+(u-i)*y : ℕ) : ℚ) by
    exact_mod_cast this
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj.le,Nat.cast_sub hi.le,← ht]
  linarith [mul_le_mul_of_nonneg_left h' (sub_pos.mpr hi').le]

def Crossing (f g : Plane K) (r s t M : ℕ) : Prop :=
  ∃ u v i j k l : ℕ, u < v ∧ j < i ∧ 2 ≤ k ∧ k*i < u ∧
    k*v = l*u ∧ (k-1)*(v-j) = (l-1)*(u-i) ∧
    u ≤ t ∧ r*v ≤ M ∧
    ∀ (P : Plane K) (z : ℕ), (P = f ∧ z = r) ∨ (P = g ∧ z = s) →
      (P.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (P.coeff (z*i)).coeff (z*j) ≠ 0 ∧
      ∀ x y : ℕ, (P.coeff x).coeff y ≠ 0 →
        (v-j)*x + (u-i)*(z*v) ≤ (v-j)*(z*u) + (u-i)*y

/-- Follow the lower support until the two exponents exchange order.
The x index decreases strictly and stays positive. -/
theorem find_crossing [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hu : 0 < u) (hv : u ≤ v)
    (hf : Anchor A (-1) r u v f) (hg : Anchor A (-1) s u v g) :
    Crossing f g r s u (r*v) := by
  induction u using Nat.strong_induction_on generalizing A v with
  | h u ih =>
    obtain ⟨a,i,j,k,l,ha,hi,hi',hj',he,hk,hku,hlv,hf',hg'⟩ :=
      negative_step hc hj hr hs hcop hu hv hf hg
    by_cases h : j < i
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := crossing_arithmetic ha hi hj' h he hk hku hlv
      refine ⟨u,v,i,j,k,l,h₁,h,hk,h₂,h₃,h₄,le_rfl,le_rfl,?_⟩
      rintro P z (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨hf.site,hf'.site,crossing_bound hi hj' he hf'⟩
      exact ⟨hg.site,hg'.site,crossing_bound hi hj' he hg'⟩
    obtain ⟨u',v',i',j',k',l',h₁,h₂,h₃,h₄,h₅,h₆,hu',hv',hw⟩ :=
      ih i hi hi' (le_of_not_gt h) hf' hg'
    exact ⟨u',v',i',j',k',l',h₁,h₂,h₃,h₄,h₅,h₆,hu'.trans hi.le,
      hv'.trans (Nat.mul_le_mul_left _ hj'.le),hw⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L470-L492 (via LTS Wiki)
theorem crossing [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    {t : ℕ} (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (ht : 0 < t)
    (hp : f.natDegree = r*t) (hq : g.natDegree = s*t)
    (h : f.natDegree ≤ f.leadingCoeff.natTrailingDegree) :
    Crossing f g r s t f.leadingCoeff.natTrailingDegree := by
  have hp' : 0 < f.natDegree := hp.symm ▸ Nat.mul_pos (by omega) ht
  have hq' : 0 < g.natDegree := hq.symm ▸ Nat.mul_pos (by omega) ht
  have he := order_ratio (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp'))
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hq'))
    (LinearCoordinate.leading_relation f g c hp' hq' hj)
  rw [hp,hq,mul_comm s,mul_comm r,mul_assoc,mul_assoc] at he
  obtain ⟨v,hv,hv'⟩ := split_ratio (by omega : 0 < r) hcop
    (Nat.eq_of_mul_eq_mul_left ht he)
  rw [hp,hv] at h
  let A := ((r*v : ℕ) : ℚ) + ((s*v : ℕ) : ℚ) + 1
  have hr' : ((r*v : ℕ) : ℚ) < A := by
    dsimp [A]
    linarith [Nat.cast_nonneg (α := ℚ) (s*v)]
  have hs' : ((s*v : ℕ) : ℚ) < A := by
    dsimp [A]
    linarith [Nat.cast_nonneg (α := ℚ) (r*v)]
  rw [hv]
  exact find_crossing hc hj hr hs hcop ht (Nat.le_of_mul_le_mul_left h (by omega))
    (anchor_negative (by omega) hp hv hr') (anchor_negative (by omega) hq hv' hs')

end

end PlaneFaces

theorem OMA.solution :
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1.H2 := by
  intro K _ _ _ D p q d r s t hd hj hr hs hcop ht hp hq h
  exact PlaneFaces.crossing hd hj hr hs hcop ht hp hq h
