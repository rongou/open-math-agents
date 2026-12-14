import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1
import Mathlib

/-
# The local obstruction at a root of a plane Jacobian pair

Credit: @mattdax
SPDX-License-Identifier: Apache-2.0

Transform the pair near the chosen root by clearing powers of a
new variable. In the new chart, estimate the critical slope and
propagate the auxiliary polynomial argument for a scaled bracket.
If the effective degree is twice the discrepancy, the next edge
violates the root count.

The signed supporting line calculation elaborates on my proof in
PR 261795. The ideas are motivated by J. A. Guccione, J. J. Guccione
and C. Valqui, On the shape of possible counterexamples to the
Jacobian Conjecture, arXiv 1401.1784, in particular Lemma 2.2,
Theorem 2.6 and the analysis in sections 5–7.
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

/-- Read the highest coefficient of the logarithmic derivative identity. -/
lemma degree_relation {p q : K[X]} {n m : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (m : K[X])*p.derivative*q = (n : K[X])*p*q.derivative) :
    m*p.natDegree = n*q.natDegree := by
  have he (u : K[X]) (i : ℕ) : (X*u.derivative).coeff i = u.coeff i * i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring
  have hl (u : K[X]) : (X*u.derivative).natDegree ≤ u.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [he,coeff_eq_zero_of_natDegree_lt hi,zero_mul]
  have hs : C (m : K) * (X*p.derivative*q) = C (n : K) * (p*(X*q.derivative)) := by
    rw [C_eq_natCast,C_eq_natCast]
    linear_combination X * h
  have ht := congrArg (fun u : K[X] => u.coeff (p.natDegree+q.natDegree)) hs
  rw [coeff_C_mul,coeff_C_mul,coeff_mul_add_eq_of_natDegree_le (hl p) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (hl q),he,he,coeff_natDegree,coeff_natDegree] at ht
  suffices (m : K)*p.natDegree = (n : K)*q.natDegree by exact_mod_cast this
  apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
                                      (leadingCoeff_ne_zero.mpr hq))
  linear_combination ht

omit [CharZero K] in
lemma row_le {n : ℕ} :
    f.natDegree ≤ n ↔ ∀ i j : ℕ, (f.coeff i).coeff j ≠ 0 → i ≤ n := by
  constructor
  · intro h i j hc
    have hi : f.coeff i ≠ 0 := by
      intro he
      simp [he] at hc
    exact (le_natDegree_of_ne_zero hi).trans h
  intro h
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  ext j
  rw [coeff_zero]
  by_contra hn
  exact (not_le.mpr hi) (h i j hn)

end

end PlaneFaces

namespace PlaneFaces
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {a b d e h σ : ℚ} {f g F G : Plane K} {p q v z : K[X]}
variable {r s u i j k l n m N R S A B D γ : ℕ}

omit [CharZero K] in
lemma Below.pow_face (hf : Below a b d f) (n : ℕ) :
    face a b (n*d) (f^n) = (face a b d f)^n := by
  induction n with
  | zero =>
    have h : (1 : Plane K) = cell 0 0 1 := by simp [cell]
    simp [h,face_cell,wt]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ,(hf.pow n).mul_face hf,ih]

/- A second root gives a degree obstruction. Multiplication by a power
of the first face before subtracting a power of the second face avoids
the need to take roots of polynomials. -/

lemma bracket_product (d e h : ℚ) (p q z : K[X]) :
    bracketForm d (e+h) p (q*z) =
      bracketForm d e p q * z + q * bracketForm d h p z := by
  simp only [bracketForm,derivative_mul,Rat.cast_add,map_add]
  ring

lemma commuting_pow (h : bracketForm d e p q = 0) (i : ℕ) :
    bracketForm d (i*e) p (q^i) = 0 := by
  induction i with
  | zero => simp [bracketForm]
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,bracket_product,ih,h]
    ring

omit [CharZero K] in
lemma bracket_sub (d e : ℚ) (p q z : K[X]) (c : K) :
    bracketForm d e p (q-C c*z) =
      bracketForm d e p q - C c * bracketForm d e p z := by
  simp only [bracketForm,map_sub,derivative_C_mul]
  ring

lemma aligned_degree [IsAlgClosed K] [DecidableEq K] {c : K}
    (hc : c ≠ 0) (hd : 0 < d) (hs : 0 < σ)
    (hp : p ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v)
    (hw : bracketForm d (d+e-σ) p v = 0)
    (ht : 1 < p.roots.toFinset.card) :
    d*q.natDegree = e*p.natDegree := by
  have hq : q ≠ 0 := by
    rintro rfl
    have hh := mul_ne_zero (C_ne_zero.mpr hc) hv
    apply hh
    rw [← he]
    simp [bracketForm]
  have hle := count_bound hd hs hp hq hv he hw
  exact lower_degree_align hc hp hq hv he (by omega)

lemma no_commuting_peer [IsAlgClosed K] [DecidableEq K] {c : K}
    (hc : c ≠ 0) (hd : 0 < d) (hs : 0 < σ)
    (hp : p ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v)
    (hw : bracketForm d (d+e-σ) p v = 0)
    (ht : 1 < p.roots.toFinset.card)
    (hz : z ≠ 0) (hz' : bracketForm d e p z = 0) : False := by
  let l := q.leadingCoeff/z.leadingCoeff
  have hq : bracketForm d e p (q-C l*z) = C c*v := by
    rw [bracket_sub,he,hz',mul_zero,sub_zero]
  have hn : q-C l*z ≠ 0 := by
    intro h
    apply mul_ne_zero (C_ne_zero.mpr hc) hv
    rw [← hq,h]
    simp [bracketForm]
  have h₁ := aligned_degree hc hd hs hp hv he hw ht
  have h₂ := aligned_degree hc hd hs hp hv hq hw ht
  have h₃ := align hp hz hz'
  have hd₁ : (q-C l*z).natDegree = q.natDegree := by
    exact_mod_cast mul_left_cancel₀ hd.ne' (h₂.trans h₁.symm)
  have hd₂ : q.natDegree = z.natDegree := by
    exact_mod_cast mul_left_cancel₀ hd.ne' (h₁.trans h₃.symm)
  apply leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff,hd₁,coeff_sub,coeff_C_mul,coeff_natDegree,hd₂,coeff_natDegree]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hz)).symm

lemma common_increment (hr : 1 < r) (hcop : Nat.Coprime r s) (n : ℕ) :
    ∃ i j : ℕ, n+i*r = j*s := by
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm hr
  have h := Nat.mod_add_div (s*b) r
  rw [hb] at h
  refine ⟨n*(s*b/r),n*b,?_⟩
  linear_combination n*h

lemma forbidden_degree [IsAlgClosed K] [DecidableEq K] {c : K}
    (hc : c ≠ 0) (hd : 0 < d) (hσ : 0 < σ)
    (hp : p ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (hr : 1 < r) (hcop : Nat.Coprime r s)
    (he : bracketForm (r*d) (n*d) p q = C c * v)
    (hw : bracketForm (r*d) (r*d+n*d-σ) p v = 0)
    (hz' : bracketForm (r*d) (s*d) p z = 0)
    (ht : 1 < p.roots.toFinset.card) : False := by
  obtain ⟨i,j,hij⟩ := common_increment hr hcop n
  have hi : bracketForm (r*d) (i*(r*d)) p (p^i) = 0 :=
    commuting_pow (by unfold bracketForm; ring) _
  have h : bracketForm (r*d) (n*d+i*(r*d)) p (q*p^i) = C c * (v*p^i) := by
    rw [bracket_product,hi,he]
    ring
  have h' : bracketForm (r*d) (r*d+(n*d+i*(r*d))-σ) p (v*p^i) = 0 := by
    rw [show r*d+(n*d+i*(r*d))-σ = (r*d+n*d-σ)+i*(r*d) by ring,
      bracket_product,hw,hi]
    ring
  have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  refine no_commuting_peer hc (mul_pos hr' hd) hσ hp
    (mul_ne_zero hv (pow_ne_zero i hp)) h h' ht (pow_ne_zero j hz) ?_
  have hij' : (n : ℚ)+i*r = j*s := by exact_mod_cast hij
  rw [show n*d+i*(r*d) = j*(s*d) by linear_combination d*hij']
  exact commuting_pow hz' j

/- Write x=w^(−A)(X+t(w)), y=w^B, and multiply by w^R. For an
(A,−B) bound R all exponents of w are nonnegative. -/

section Chart

omit [CharZero K]

def raw (A B R : ℕ) (f : Plane K) : Plane K :=
  f.sum fun i p => p.sum fun j c => cell i (R+B*j-A*i) c

lemma raw_zero (A B R : ℕ) : raw A B R (0 : Plane K) = 0 := by simp [raw]

lemma raw_add (A B R : ℕ) (f g : Plane K) :
    raw A B R (f+g) = raw A B R f + raw A B R g := by
  unfold raw
  refine sum_add_index _ _ _ (by simp) ?_
  intro i p q
  refine sum_add_index _ _ _ (by simp [cell]) ?_
  intro j u v
  simp [cell]

lemma raw_sub (A B R : ℕ) (f g : Plane K) :
    raw A B R (f-g) = raw A B R f - raw A B R g := by
  rw [eq_sub_iff_add_eq,← raw_add,sub_add_cancel]

lemma raw_cell (A B R i j : ℕ) (c : K) :
    raw A B R (cell i j c) = cell i (R+B*j-A*i) c := by
  simp [raw,cell]

lemma raw_smul (A B R : ℕ) (v : K) (f : Plane K) :
    raw A B R (v • f) = v • raw A B R f := by
  obtain ⟨_,hf⟩ := total_bound f
  refine hf.induction (P := fun p => raw A B R (v • p) = v • raw A B R p) ?_ ?_ ?_
  · simp [raw_zero]
  · intro p q _ _ hp hq
    rw [smul_add,raw_add,raw_add,hp,hq,smul_add]
  intro i j c _
  have he (l : ℕ) : v • cell i l c = cell i l (v*c) := by
    rw [← scalar_mul,show C (C v) = cell 0 0 v by simp [cell],cell_mul,zero_add,zero_add]
  rw [he,raw_cell,raw_cell,he]

def chart (A B R : ℕ) (t : K[X]) : Plane K →ₗ[K] Plane K where
  toFun p := taylor t (raw A B R p)
  map_add' := by intro p q; rw [raw_add,map_add]
  map_smul' := by
    intro v p
    rw [RingHom.id_apply,raw_smul,← scalar_mul,← scalar_mul,taylor_mul,taylor_C]

lemma chart_def (A B R : ℕ) (t : K[X]) (f : Plane K) :
    chart A B R t f = taylor t (raw A B R f) := rfl

lemma index_le (h : wt A (-(B : ℚ)) i j ≤ R) : A*i ≤ R+B*j := by
  unfold wt at h
  have : (A : ℚ)*i ≤ R+(B : ℚ)*j := by linarith
  exact_mod_cast this

lemma raw_coeff (hf : Below A (-(B : ℚ)) R f) (hB : 0 < B)
    (hij : A*i ≤ R+B*j) :
    ((raw A B R f).coeff i).coeff (R+B*j-A*i) = (f.coeff i).coeff j := by
  refine hf.induction (P := fun p =>
    ((raw A B R p).coeff i).coeff (R+B*j-A*i) = (p.coeff i).coeff j) ?_ ?_ ?_
  · simp [raw_zero]
  · intro p q _ _ hp hq
    rw [raw_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  intro k l v h
  rw [raw_cell,cell,cell,coeff_monomial,coeff_monomial]
  by_cases hk : k = i
  · subst k
    have hkl := index_le h
    have he : R+B*l-A*i = R+B*j-A*i ↔ l = j := by
      constructor
      · intro e
        exact Nat.eq_of_mul_eq_mul_left hB (by omega)
      rintro rfl
      rfl
    simp [coeff_monomial,he]
  simp [hk]

lemma chart_ne (hf : Below A (-(B : ℚ)) R f) (hB : 0 < B)
    (h : f ≠ 0) (t : K[X]) : chart A B R t f ≠ 0 := by
  obtain ⟨i,hi⟩ := support_nonempty.mpr h
  obtain ⟨j,hj⟩ := support_nonempty.mpr (mem_support_iff.mp hi)
  have hh := mem_support_iff.mp hj
  rw [chart_def,Ne,taylor_eq_zero]
  intro hz
  apply hh
  rw [← raw_coeff hf hB (index_le (hf i j hh)),hz,coeff_zero,coeff_zero]

end Chart

/-- Clearing a monomial denominator changes the ordinary bracket by
two weighted Euler terms. -/
def scaledBracket (R S : ℕ) (f g : Plane K) : Plane K :=
  C X * jac f g - (R : Plane K)*f*g.derivative + (S : Plane K)*f.derivative*g

section Transform

omit [CharZero K]

lemma jac_add_left (p q g : Plane K) : jac (p+q) g = jac p g + jac q g := by
  simp only [jac,map_add]
  ring

lemma jac_add_right (f p q : Plane K) : jac f (p+q) = jac f p + jac f q := by
  simp only [jac,map_add]
  ring

lemma scaled_add_left (R S : ℕ) (p q g : Plane K) :
    scaledBracket R S (p+q) g = scaledBracket R S p g + scaledBracket R S q g := by
  simp only [scaledBracket,jac_add_left,map_add]
  ring

lemma scaled_add_right (R S : ℕ) (f p q : Plane K) :
    scaledBracket R S f (p+q) = scaledBracket R S f p + scaledBracket R S f q := by
  simp only [scaledBracket,jac_add_right,map_add]
  ring

lemma scaled_taylor (R S : ℕ) (t : K[X]) (f g : Plane K) :
    scaledBracket R S (taylor t f) (taylor t g) =
      taylor t (scaledBracket R S f g) := by
  have hn (i : ℕ) : taylor t (i : Plane K) = i := by rw [← C_eq_natCast,taylor_C]
  rw [scaledBracket,scaledBracket,jac_shift,deriv_taylor,deriv_taylor]
  simp only [map_add,map_sub,taylor_mul,taylor_C,hn]

lemma cell_scale (i j : ℕ) (v : K) (n : ℕ) :
    (n : Plane K)*cell i j v = cell i j (n*v) := by
  rw [← C_eq_natCast,← C_eq_natCast]
  rw [show C (C (n : K)) = cell 0 0 (n : K) by simp [cell],cell_mul,zero_add,zero_add]

lemma cell_diff (i j : ℕ) (v z : K) :
    cell i j v - cell i j z = cell i j (v-z) := by simp [cell]

lemma jac_cell (i j k l : ℕ) (v z : K) :
    jac (cell i j v) (cell k l z) =
      cell (i+k-1) (j+l-1) (v*z*((j : K)*k-i*l)) := by
  have aux (i j k l : ℕ) (v z : K) :
      dy (cell i j v) * (cell k l z).derivative =
        cell (i+k-1) (j+l-1) (v*z*((j : K)*k)) := by
    rw [cell_dy,cell_dx,cell_mul]
    rcases j with _|j
    · simp [cell]
    rcases k with _|k
    · simp [cell]
    rw [show i+k.succ-1 = i+k by omega,show j.succ+l-1 = j+l by omega,
      Nat.succ_sub_one,Nat.succ_sub_one]
    congr 1
    ring
  rw [jac,mul_comm (cell i j v).derivative,aux,aux,add_comm k,add_comm l,cell_diff]
  congr 1
  ring

lemma column_cell (i j : ℕ) (v : K) :
    C X * dy (cell i j v) = cell i j (j*v) := by
  rw [cell_dy,show (C X : Plane K) = cell 0 1 1 by simp [cell,← C_mul_X_pow_eq_monomial],cell_mul]
  rcases j with _|j
  · simp [cell]
  rw [zero_add,Nat.succ_sub_one,Nat.add_comm 1,one_mul,mul_comm]

end Transform

section Monomials

omit [CharZero K]

lemma scaled_cell (R S i j k l : ℕ) (v z : K) :
    scaledBracket R S (cell i j v) (cell k l z) =
      cell (i+k-1) (j+l) (v*z*(((j : K)-R)*k-i*(l-S))) := by
  have aux (R i j k l : ℕ) (v z : K) :
      (C X * dy (cell i j v) - (R : Plane K)*cell i j v) * (cell k l z).derivative =
        cell (i+k-1) (j+l) (v*z*(((j : K)-R)*k)) := by
    rw [column_cell,cell_scale,cell_diff,cell_dx,cell_mul]
    rcases k with _|k
    · simp [cell]
    rw [show i+k.succ-1 = i+k by omega,Nat.succ_sub_one]
    congr 1
    ring
  have he (p q : Plane K) :
      scaledBracket R S p q =
      (C X * dy p - (R : Plane K)*p) * q.derivative -
      (C X * dy q - (S : Plane K)*q) * p.derivative := by
    unfold scaledBracket jac
    ring
  rw [he,aux,aux,add_comm k,add_comm l,cell_diff]
  congr 1
  ring

lemma raw_jac_cell {T : ℕ} (h : A+T = R+S+B)
    (i j k l : ℕ) (v z : K) (h₁ : A*i ≤ R+B*j) (h₂ : A*k ≤ S+B*l) :
    scaledBracket R S (raw A B R (cell i j v)) (raw A B S (cell k l z)) =
      (B : Plane K) * raw A B T (jac (cell i j v) (cell k l z)) := by
  rw [raw_cell,raw_cell,scaled_cell,jac_cell,raw_cell,cell_scale]
  have hx : (↑(R+B*j-A*i : ℕ) : K) = R+(B : K)*j-A*i := by
    rw [Nat.cast_sub h₁]; push_cast; rfl
  have hy : (↑(S+B*l-A*k : ℕ) : K) = S+(B : K)*l-A*k := by
    rw [Nat.cast_sub h₂]; push_cast; rfl
  rw [hx,hy,show v*z*(((R+(B : K)*j-A*i)-R)*k-i*(S+(B : K)*l-A*k-S)) =
    (B : K)*(v*z*((j : K)*k-i*l)) by ring]
  by_cases hx' : i+k = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hx'
    simp [cell]
  by_cases hy' : j+l = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hy'
    simp [cell]
  have h₃ : A*(i+k-1)+A = A*i+A*k := by
    rw [← Nat.mul_succ,show (i+k-1).succ = i+k by omega,Nat.mul_add]
  have h₄ : B*(j+l-1)+B = B*j+B*l := by
    rw [← Nat.mul_succ,show (j+l-1).succ = j+l by omega,Nat.mul_add]
  congr 1
  omega

end Monomials

section Identities

omit [CharZero K]

lemma raw_jac {T : ℕ} (h : A+T = R+S+B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g) :
    scaledBracket R S (raw A B R f) (raw A B S g) =
      (B : Plane K)*raw A B T (jac f g) := by
  refine hf.induction (P := fun p => scaledBracket R S (raw A B R p) (raw A B S g) =
    (B : Plane K)*raw A B T (jac p g)) ?_ ?_ ?_
  · simp [scaledBracket,jac,raw_zero]
  · intro p q _ _ hp hq
    rw [raw_add,scaled_add_left,jac_add_left,raw_add,mul_add,hp,hq]
  intro i j v h₁
  refine hg.induction (P := fun q =>
    scaledBracket R S (raw A B R (cell i j v)) (raw A B S q) =
      (B : Plane K)*raw A B T (jac (cell i j v) q)) ?_ ?_ ?_
  · simp [scaledBracket,jac,raw_zero]
  · intro p q _ _ hp hq
    rw [raw_add,scaled_add_right,jac_add_right,raw_add,mul_add,hp,hq]
  intro k l z h₂
  exact raw_jac_cell h i j k l v z (index_le h₁) (index_le h₂)

theorem chart_jac {T : ℕ} (h : A+T = R+S+B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g) (t : K[X]) :
    scaledBracket R S (chart A B R t f) (chart A B S t g) =
      (B : Plane K)*chart A B T t (jac f g) := by
  have hb : taylor t (B : Plane K) = B := by rw [← C_eq_natCast,taylor_C]
  rw [chart_def,chart_def,chart_def,scaled_taylor,raw_jac h hf hg,taylor_mul,hb]

lemma chart_scalar (A B T : ℕ) (t : K[X]) (c : K) :
    chart A B T t (C (C c)) = cell 0 T c := by
  rw [chart_def,show C (C c) = cell 0 0 c by simp [cell],raw_cell]
  simp [cell,taylor_C]

lemma chart_pair {T : ℕ} (h : A+T = R+S+B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g) (t : K[X])
    {c : K} (hj : jac f g = C (C c)) :
    scaledBracket R S (chart A B R t f) (chart A B S t g) = cell 0 T (B*c) := by
  rw [chart_jac h hf hg,hj,chart_scalar,cell_scale]

lemma Below.nat_mul (n : ℕ) (hf : Below a b d f) :
    Below a b d ((n : Plane K)*f) := by
  have he : (n : Plane K) = C (C (n : K)) := by simp
  rw [he]
  exact ((Below.scalar _ _ _).mul hf).mono (by simp)

lemma Below.nat_mul_face (n : ℕ) (hf : Below a b d f) :
    face a b d ((n : Plane K)*f) = n * face a b d f := by
  have he : (n : Plane K) = C (C (n : K)) := by simp
  have h := (Below.scalar a b (n : K)).mul_face hf
  have hc : face a b 0 (C (C (n : K))) = n := by
    rw [show C (C (n : K)) = cell 0 0 (n : K) by simp [cell],face_cell]
    simp [wt]
  rw [he,← hc,← h,zero_add]

end Identities

omit [CharZero K] in
lemma column (a : ℚ) :
    Below a (-1) (-1) (C X : Plane K) ∧ face a (-1) (-1) (C X : Plane K) = 1 := by
  rw [show (C X : Plane K) = cell 0 1 1 by simp [cell,← C_mul_X_pow_eq_monomial]]
  refine ⟨Below.atom _ _ _ (by simp [wt]),?_⟩
  rw [face_cell]
  simp [wt]

omit [CharZero K] in
lemma Below.scaled (R S : ℕ) (hf : Below a (-1) d f) (hg : Below a (-1) e g) :
    Below a (-1) (d+e-a) (scaledBracket R S f g) := by
  have hc := (column (K := K) a).1
  unfold scaledBracket
  exact (((hc.mul (hf.bracket hg)).mono (by linarith)).sub
    (((hf.nat_mul R).mul hg.dx).mono (by linarith))).add
    (((hf.dx.nat_mul S).mul hg).mono (by linarith))

lemma Below.scaled_face (R S : ℕ) (hf : Below a (-1) d f) (hg : Below a (-1) e g) :
    face a (-1) (d+e-a) (scaledBracket R S f g) =
      -bracketForm (R+d) (S+e) (face a (-1) d f) (face a (-1) e g) := by
  obtain ⟨hc,hc'⟩ := column (K := K) a
  have h₁ := hc.mul_face (hf.bracket hg)
  rw [hc',one_mul,show -1+(d+e-(a+-1)) = d+e-a by ring] at h₁
  have h₂ := (hf.nat_mul R).mul_face hg.dx
  rw [hf.nat_mul_face,hg.face_dx,show d+(e-a) = d+e-a by ring] at h₂
  have h₃ := (hf.dx.nat_mul S).mul_face hg
  rw [hf.dx.nat_mul_face,hf.face_dx,show d-a+e = d+e-a by ring] at h₃
  rw [scaledBracket,face_add,face_sub,h₁,h₂,h₃]
  have hj := face_jac hf hg
  simp only [bracketForm,Rat.cast_neg,Rat.cast_one,map_neg,map_one,Rat.cast_add,
    Rat.cast_natCast,map_add,C_eq_natCast] at hj ⊢
  linear_combination -hj

omit [CharZero K] in
lemma mix_weight {N : ℕ} (A : Box N → K) (hf : Below a b d f) (hg : Below a b e g)
    (hd : 0 ≤ d) (he : 0 ≤ e) : Below a b ((N : ℚ)*(d+e)) (mix f g A) := by
  rw [mix_apply]
  suffices aux : ∀ S : Finset (Box N),
      Below a b ((N : ℚ)*(d+e)) (∑ p ∈ S, A p • (f ^ (p.1 : ℕ) * g ^ (p.2 : ℕ))) from
    aux _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Below.zero _ _ _
  | insert p S hp ih =>
    rw [Finset.sum_insert hp,← scalar_mul]
    refine Below.add (Below.mono ((Below.scalar a b _).mul ((hf.pow _).mul (hg.pow _))) ?_) ih
    rw [zero_add,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ p.1.isLt)) hd)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.isLt)) he)

section Dimension

omit [CharZero K]

lemma x_bound (f : Plane K) : Below 1 0 f.natDegree f := by
  intro i j h
  have he := row_le.mp le_rfl i j h
  simpa [wt] using (show (i : ℚ) ≤ f.natDegree by exact_mod_cast he)

lemma raw_x_bound (A B R : ℕ) (hf : Below 1 0 d f) : Below 1 0 d (raw A B R f) := by
  refine hf.induction (P := fun p => Below 1 0 d (raw A B R p)) ?_ ?_ ?_
  · rw [raw_zero]; exact Below.zero _ _ _
  · intro p q _ _ hp hq
    rw [raw_add]; exact hp.add hq
  intro i j c h
  rw [raw_cell]
  apply Below.atom
  simpa [wt] using h

lemma x_bound_nat (hf : Below 1 0 (N : ℚ) f) : f.natDegree ≤ N := by
  refine row_le.mpr ?_
  intro i j h
  have he := hf _ _ h
  simp [wt] at he
  exact_mod_cast he

def lineMap (K : Type*) [Field K] (D γ S T : ℕ) : Plane K →ₗ[K] (Fin T → K) where
  toFun p i := (p.coeff i.val).coeff (S-D*i.val/γ)
  map_add' := by intro p q; ext i; simp
  map_smul' := by intro r p; ext i; simp [coeff_smul]

lemma lineMap_zero {T : ℕ} (hγ : 0 < γ) (h : lineMap K D γ S T f = 0)
    (hf : f.natDegree < T) {i j : ℕ} (he : D*i+γ*j = S*γ) :
    (f.coeff i).coeff j = 0 := by
  by_cases hi : i < T
  · have hle : j ≤ S := by
      apply Nat.le_of_mul_le_mul_left _ hγ
      rw [Nat.mul_comm γ S]; omega
    have he' : D*i = (S-j)*γ := by
      rw [Nat.sub_mul,Nat.mul_comm j]; omega
    have h0 := congrFun h ⟨i,hi⟩
    change (f.coeff i).coeff (S-D*i/γ) = 0 at h0
    rwa [he',Nat.mul_div_cancel _ hγ,Nat.sub_sub_self hle] at h0
  rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),coeff_zero]

end Dimension

lemma chart_off_ray {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hB : 0 < B) (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (D : ℕ) (hγ : 0 < γ) (z : K[X]) :
    ∃ (H : Plane K) (T t : ℕ), Below A (-(B : ℚ)) T H ∧ chart A B T z H ≠ 0 ∧
      (ham f ^ t) H = 0 ∧
      ∀ i j : ℕ, D*i+γ*j = T*γ → ((chart A B T z H).coeff i).coeff j = 0 := by
  let M := f.natDegree+g.natDegree
  let N := M+1
  let T := N*(R+S)
  let L : (Box N → K) →ₗ[K] (Fin (N*M+1) → K) :=
    (lineMap K D γ T _).comp ((chart A B T z).comp (mix f g))
  have hd : Module.finrank K (Fin (N*M+1) → K) < Module.finrank K (Box N → K) := by
    simp only [Module.finrank_pi,Fintype.card_fin,Box,Fintype.card_prod]
    dsimp [N]
    nlinarith
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := L) hd)
  have hz : lineMap K D γ T (N*M+1) (chart A B T z (mix f g v)) = 0 := hv
  have h0 : Below A (-(B : ℚ)) T (mix f g v) := by
    simpa [T] using mix_weight v hf hg (Nat.cast_nonneg R) (Nat.cast_nonneg S)
  refine ⟨mix f g v,T,N+1,h0,chart_ne h0 hB (mix_ne hc hj hv') _,mix_killed hj v,?_⟩
  have hb : Below 1 0 (↑(N*M : ℕ) : ℚ) (mix f g v) := by
    simpa [M] using mix_weight v (x_bound f) (x_bound g)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hx : (chart A B T z (mix f g v)).natDegree < N*M+1 := by
    rw [chart_def,natDegree_taylor]
    exact Nat.lt_succ_of_le (x_bound_nat (raw_x_bound _ _ _ hb))
  exact fun _ _ h => lineMap_zero hγ hz hx h

omit [CharZero K] in
lemma Below.unscale (hB : (B : K) ≠ 0) (h : Below a b d ((B : Plane K)*f)) :
    Below a b d f := by
  intro i j hij
  apply h
  have he : (B : Plane K) = C (C (B : K)) := by simp
  rw [he,coeff_C_mul,coeff_C_mul]
  exact mul_ne_zero hB hij


/-- An exact identity of the projected brackets in the new chart.
The effective weights are R+d and S+e. -/
lemma chart_bracket {T : ℕ} (h : A+T = R+S+B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Below a (-1) d (chart A B R z f)) (hG : Below a (-1) e (chart A B S z g)) :
    bracketForm (R+d) (S+e) (face a (-1) d (chart A B R z f))
        (face a (-1) e (chart A B S z g)) =
      C (-(B : K)) * face a (-1) (d+e-a) (chart A B T z (jac f g)) := by
  have h₁ := hF.scaled R S hG
  have h₂ := hF.scaled_face R S hG
  rw [chart_jac h hf hg] at h₁ h₂
  have he : face a (-1) (d+e-a) ((B : Plane K)*chart A B T z (jac f g)) =
      (B : K[X])*face a (-1) (d+e-a) (chart A B T z (jac f g)) := by
    by_cases hb : B = 0
    · simp [hb,face_zero]
    exact (Below.unscale (Nat.cast_ne_zero.mpr hb) h₁).nat_mul_face B
  rw [he] at h₂
  rw [map_neg,C_eq_natCast,neg_mul,h₂,neg_neg]

lemma chart_last {t : ℕ} (hR : A ≤ R+B) (hB : 0 < B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Lead a (-1) d (chart A B R z f)) (hG : Lead a (-1) e (chart A B S z g))
    (hp : face a (-1) d (chart A B R z f) = p)
    (hnz : bracketForm (R+d) (S+e) p (face a (-1) e (chart A B S z g)) ≠ 0)
    (hkill : (ham f ^ t) g = 0) :
    ∃ (q v : K[X]) (h : ℚ) (T j : ℕ), v ≠ 0 ∧
      T+a*q.natDegree = h+j ∧ bracketForm (R+d) h p q = C (-(B : K))*v ∧
      bracketForm (R+d) (R+d+h-((A : ℚ)-B+a)) p v = 0 := by
  induction t generalizing g S e with
  | zero =>
    rw [pow_zero] at hkill
    change g = 0 at hkill
    exact (hG.ne (by rw [hkill,map_zero])).elim
  | succ t ih =>
    let T := R+S+B-A
    have he : A+T = R+S+B := by unfold T; omega
    have hb : Below A (-(B : ℚ)) T (jac f g) := by
      have he' : (A : ℚ)+T = R+S+(B : ℚ) := by exact_mod_cast he
      exact (hf.bracket hg).mono (by linarith)
    have hv := chart_bracket he hf hg hF.bound hG.bound
    rw [hp] at hv
    have hl : Lead a (-1) (d+e-a) (chart A B T z (jac f g)) := by
      have hl := hF.bound.scaled R S hG.bound
      rw [chart_jac he hf hg] at hl
      refine ⟨Below.unscale (Nat.cast_ne_zero.mpr hB.ne') hl,?_⟩
      exact fun h => hnz (by rw [hv,h,mul_zero])
    by_cases hz : bracketForm (R+d) (T+(d+e-a)) p
        (face a (-1) (d+e-a) (chart A B T z (jac f g))) = 0
    · obtain ⟨j,hj,_⟩ := hG.upper (by norm_num)
      refine ⟨_,_,S+e,S,j,hl.nz,?_,hv,?_⟩
      · unfold wt at hj
        linarith
      have he' : (A : ℚ)+T = R+S+(B : ℚ) := by exact_mod_cast he
      rwa [show R+d+(S+e)-((A : ℚ)-B+a) = T+(d+e-a) by linarith]
    rw [pow_succ,Module.End.mul_apply,ham_apply] at hkill
    exact ih hb hl hz hkill

omit [CharZero K] in
lemma shift_line {T j : ℕ} (hr : 0 < r)
    (hw : (T : ℚ)+a*i = h+j)
    (hal : (r*((D : ℚ)+a*γ))*i = h*↑(r*γ : ℕ)) :
    D*i+γ*j = T*γ := by
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast at hal
  have he : (D : ℚ)*i+γ*j = T*(γ : ℚ) := by
    apply mul_left_cancel₀ hr'
    linear_combination hal - r*γ*hw
  exact_mod_cast he

omit [CharZero K] in
lemma effective_degree {T j : ℕ} (hr : 0 < r) (hγ : 0 < γ)
    (hc : Nat.Coprime D γ) (hw : (T : ℚ)+a*i = h+j)
    (hal : (r*((D : ℚ)+a*γ))*i = h*↑(r*γ : ℕ)) :
    ∃ n : ℕ, h = n*((D : ℚ)+a*γ) := by
  have he := shift_line hr hw hal
  have hdiv : γ ∣ D*i := by
    apply (Nat.dvd_add_right (dvd_mul_right γ j)).mp
    rw [add_comm,he]
    exact dvd_mul_left _ _
  obtain ⟨n,hn⟩ := hc.symm.dvd_of_dvd_mul_left hdiv
  refine ⟨n,?_⟩
  rw [hn] at hal
  push_cast at hal
  apply mul_right_cancel₀ (show (r : ℚ)*γ ≠ 0 by positivity)
  linear_combination -hal

lemma shifted_witness (hr : 1 < r) (hγ : 0 < γ)
    (hR : A ≤ R+B) (hB : 0 < B)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Lead a (-1) d (chart A B R z f))
    (hp : face a (-1) d (chart A B R z f) = p)
    (hD : R+d = r*((D : ℚ)+a*γ)) (hN : p.natDegree = r*γ) :
    ∃ (q v : K[X]) (h : ℚ) (T j : ℕ), v ≠ 0 ∧
      T+a*q.natDegree = h+j ∧ bracketForm (R+d) h p q = C (-(B : K))*v ∧
      bracketForm (R+d) (R+d+h-((A : ℚ)-B+a)) p v = 0 := by
  obtain ⟨H,T,t,hH,hne,hzero,hray⟩ := chart_off_ray hc hj hB hf hg D hγ z
  obtain ⟨e,he⟩ := lead_exists a (by norm_num : (-1:ℚ) ≠ 0) hne
  refine chart_last hR hB hf hH hF he hp ?_ hzero
  intro hz
  have h := align (hp ▸ hF.nz) he.nz hz
  rw [hD,hN] at h
  obtain ⟨j,hj',hh⟩ := he.upper (by norm_num)
  unfold wt at hj'
  exact hh (hray _ _ (shift_line (by omega : 0 < r) (by linarith) h))

lemma one_root [IsAlgClosed K] [DecidableEq K] (hr : 1 < r) (hcop : Nat.Coprime r s)
    (hγ : 0 < γ) (hprime : Nat.Coprime D γ) (hR : A ≤ R+B) (hB : 0 < B)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Lead a (-1) d (chart A B R z f))
    (hp : face a (-1) d (chart A B R z f) = p)
    (hD : R+d = r*((D : ℚ)+a*γ)) (hN : p.natDegree = r*γ)
    (hd : 0 < (D : ℚ)+a*γ) (hσ : 0 < (A : ℚ)-B+a)
    (hq : q ≠ 0) (he : bracketForm (R+d) (s*((D : ℚ)+a*γ)) p q = 0) :
    p.roots.toFinset.card ≤ 1 := by
  by_contra! ht
  obtain ⟨U,V,h,T,j,hv,hw,h₁,h₂⟩ :=
    shifted_witness hr hγ hR hB hc hj hf hg hF hp hD hN
  have hc' : -(B : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
  have hpos : 0 < R+d := by
    rw [hD]
    exact mul_pos (by exact_mod_cast (by omega : 0 < r)) hd
  have hp' : p ≠ 0 := hp ▸ hF.nz
  have hal := aligned_degree hc' hpos hσ hp' hv h₁ h₂ ht
  rw [hD,hN] at hal
  obtain ⟨n,rfl⟩ := effective_degree (by omega : 0 < r) hγ hprime hw hal
  rw [hD] at h₁ h₂ he
  exact forbidden_degree hc' hd hσ hp' hv hq hr hcop h₁ h₂ he ht

section CriticalArithmetic

variable {m D γ r s : ℕ}

/-- At an actual tie the effective degree and the bracket weight
are both strictly positive. -/
lemma positive_effective (hr : 1 < r) (hγ : 0 < γ) (hD : D < m*γ)
    (h : (m : ℚ)+a ≤ (r+s : ℚ)*(D+a*γ)) :
    0 < (m : ℚ)+a ∧ 0 < (D : ℚ)+a*γ := by
  have hd : (D : ℚ) < m*(γ : ℚ) := by exact_mod_cast hD
  have hr' : (0 : ℚ) < r+s := by exact_mod_cast (by omega : 0 < r+s)
  have hx : (1 : ℚ) ≤ (r+s : ℚ)*γ := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < r+s) hγ
  have hm : 0 < (m : ℚ)+a := by
    by_contra! hn
    linarith [mul_lt_mul_of_pos_left hd hr',mul_le_mul_of_nonpos_right hx hn]
  exact ⟨hm,pos_of_mul_pos_right (hm.trans_le h) hr'.le⟩

lemma critical_gap (hs : 1 < s) (hγ : 0 < γ)
    (hD : m*γ ≤ D+γ) (hd : 0 < (D : ℚ)+a*γ)
    (he : (m : ℚ)+a = (r+s : ℚ)*(D+a*γ)) :
    (r : ℚ)*(D+a*γ) < 1 := by
  have h₁ : (m : ℚ)*(γ : ℚ) ≤ D+(γ : ℚ) := by exact_mod_cast hD
  have h₂ : (1 : ℚ) < (s : ℚ)*γ := by
    exact_mod_cast lt_of_lt_of_le hs (Nat.le_mul_of_pos_right s hγ)
  have h₃ : (0 : ℚ) < γ := by exact_mod_cast hγ
  apply lt_of_mul_lt_mul_right _ h₃.le
  linarith [mul_lt_mul_of_pos_right h₂ hd,congrArg (fun t => t*(γ : ℚ)) he]

omit [CharZero K] in
lemma critical_zero (hr : 1 < r) (hs : 1 < s) (hγ : 0 < γ)
    (hD : m*γ ≤ D+γ) (hd : 0 < (D : ℚ)+a*γ)
    (he : (m : ℚ)+a = (r+s : ℚ)*(D+a*γ))
    (hf : Below a (-1) (r*wt a (-1) γ 0) f) :
    (face a (-1) (r*wt a (-1) γ 0) f).coeff 0 = 0 := by
  by_contra hx
  obtain ⟨j,hj,_⟩ := hf.of_face_coeff (by norm_num) hx
  simp [wt] at hj
  have hl := critical_gap hs hγ hD hd he
  have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlt : (j : ℚ) < r*(D : ℚ) := by linarith [mul_pos hr' hd]
  have hlt' : j < r*D := by exact_mod_cast hlt
  have hle : (j : ℚ)+1 ≤ r*(D : ℚ) := by exact_mod_cast hlt'
  linarith

end CriticalArithmetic

omit [CharZero K] in
lemma scaled_support {T : ℕ} {c : K} (hc : c ≠ 0)
    (hs : scaledBracket R S F G = cell 0 T c) :
    (∃ j : ℕ, (F.coeff 0).coeff j ≠ 0) ∨ (∃ j : ℕ, (G.coeff 0).coeff j ≠ 0) := by
  by_contra! h
  have hf : F.coeff 0 = 0 := by ext i; exact h.1 i
  have hg : G.coeff 0 = 0 := by ext i; exact h.2 i
  have he := congrArg (fun p : Plane K => p.coeff 0) hs
  simp [scaledBracket,jac,dy_coeff,hf,hg,cell] at he
  exact hc (by simpa using congrArg (fun p : K[X] => p.coeff T) he.symm)

omit [CharZero K] in
lemma scaled_line {T : ℕ} {c : K} (hc : c ≠ 0)
    (hs : scaledBracket R S F G = cell 0 T c)
    (hr : 1 < r) (hs' : 1 < s) (hγ : 0 < γ)
    (hf : Anchor b (-1) r γ 0 F) (hg : Anchor b (-1) s γ 0 G) :
    ∃ a : ℚ, a < b ∧ Crest a (-1) r γ 0 F ∧ Crest a (-1) s γ 0 G ∧
      ((face a (-1) (r*wt a (-1) γ 0) F).natTrailingDegree < r*γ ∨
       (face a (-1) (s*wt a (-1) γ 0) G).natTrailingDegree < s*γ) := by
  let U := choices F (-1) (r*γ) (r*0) ∪ choices G (-1) (s*γ) (s*0)
  have hU : U.Nonempty := by
    rcases scaled_support hc hs with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨_,Finset.mem_union_left _ (mem_choices.mpr
        ⟨0,j,Nat.mul_pos (by omega) hγ,h,rfl⟩)⟩
    exact ⟨_,Finset.mem_union_right _ (mem_choices.mpr
      ⟨0,j,Nat.mul_pos (by omega) hγ,h,rfl⟩)⟩
  let a := U.max' hU
  have hsel := Finset.mem_union.mp (U.max'_mem hU)
  have ha : a < b := hsel.elim hf.smaller hg.smaller
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  have hp := hf.move ha hb (fun _ h => Finset.le_max' U _ (Finset.mem_union_left _ h))
  have hq := hg.move ha hb (fun _ h => Finset.le_max' U _ (Finset.mem_union_right _ h))
  exact ⟨a,ha,hp,hq,hsel.imp (hp.tie hb) (hq.tie hb)⟩

lemma effective_eq (r D γ : ℕ) (a : ℚ) :
    (↑(r*D : ℕ) : ℚ) + r*wt a (-1) γ 0 = r*((D : ℚ)+a*γ) := by
  simp [wt]
  ring

lemma scaled_leading {T : ℕ} {c : K} (hc : c ≠ 0)
    (hscl : scaledBracket (r*D) (s*D) F G = cell 0 T c)
    (hT : T+m = r*D+s*D) (hr : 1 < r) (hs : 1 < s) (hγ : 0 < γ)
    (hD : D < m*γ) (hD' : m*γ ≤ D+γ)
    (hf : Crest a (-1) r γ 0 F) (hg : Crest a (-1) s γ 0 G) :
    0 < (m : ℚ)+a ∧ 0 < (D : ℚ)+a*γ ∧
    bracketForm (↑(r*D : ℕ)+r*wt a (-1) γ 0) (s*((D : ℚ)+a*γ))
        (face a (-1) (r*wt a (-1) γ 0) F) (face a (-1) (s*wt a (-1) γ 0) G) = 0 := by
  have hbound := hf.bound.scaled (r*D) (s*D) hg.bound
  have he := hf.bound.scaled_face (r*D) (s*D) hg.bound
  rw [hscl] at hbound
  rw [hscl,face_cell,effective_eq s] at he
  have hh := hbound 0 T (by simpa [cell])
  have hT' : (T : ℚ)+m = r*(D : ℚ)+s*(D : ℚ) := by exact_mod_cast hT
  have h : (m : ℚ)+a ≤ (r+s : ℚ)*(D+a*γ) := by
    simp only [wt,Nat.cast_zero,mul_zero,add_zero] at hh
    linarith
  obtain ⟨hm,hd⟩ := positive_effective hr hγ hD h
  refine ⟨hm,hd,?_⟩
  split_ifs at he with ht
  · have heq : (m : ℚ)+a = (r+s : ℚ)*(D+a*γ) := by
      simp only [wt,Nat.cast_zero,mul_zero,add_zero] at ht
      linarith
    have hp := critical_zero hr hs hγ hD' hd heq hf.bound
    have hq := critical_zero hs hr hγ hD' hd (by rwa [add_comm (s : ℚ)]) hg.bound
    have h₀ := congrArg (fun p : K[X] => p.coeff 0) he
    simp [bracketForm,hp,hq,hc] at h₀
  exact neg_eq_zero.mp he.symm

lemma full_translation [IsAlgClosed K] [DecidableEq K] (hr : 1 < r) (hs : 1 < s)
    (hγ : 0 < γ) (hd : 0 < d)
    (hp : p.natDegree = r*γ) (hq : q.natDegree = s*γ)
    (he : bracketForm (r*d) (s*d) p q = 0)
    (ht : p.natTrailingDegree < r*γ ∨ q.natTrailingDegree < s*γ)
    (hm : p.roots.toFinset.card ≤ 1) :
    p.coeff (r*γ-1) ≠ 0 ∧
    ∃ x : K, r*γ ≤ (taylor x p).natTrailingDegree ∧ s*γ ≤ (taylor x q).natTrailingDegree := by
  have h₁ : 0 < r*γ := Nat.mul_pos (by omega) hγ
  have h₂ : 0 < s*γ := Nat.mul_pos (by omega) hγ
  obtain ⟨x,hx⟩ := large_root (by omega : 0 < p.natDegree) hm
  rw [hp,one_mul] at hx
  have hp' := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
  have hq' := ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
  have he' := congrArg (taylor x) he
  rw [taylor_bracket,map_zero] at he'
  have hal := align_trailing (mt (taylor_eq_zero x p).mp hp')
    (mt (taylor_eq_zero x q).mp hq') he'
  have hy : s*γ ≤ (taylor x q).natTrailingDegree := by
    have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    have hx' : (r : ℚ)*γ ≤ (taylor x p).natTrailingDegree := by exact_mod_cast hx
    have : (s : ℚ)*γ ≤ (taylor x q).natTrailingDegree := by
      apply le_of_mul_le_mul_left _ (mul_pos hr' hd)
      linarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ s*d by positivity)]
    exact_mod_cast this
  have hne : x ≠ 0 := by
    rintro rfl
    rw [taylor_zero] at hx hy
    exact ht.elim (not_lt.mpr hx) (not_lt.mpr hy)
  refine ⟨?_,x,hx,hy⟩
  intro h
  have hz : (taylor x p).coeff (r*γ-1) = 0 :=
    coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  rw [next_taylor h₁ hp,h,zero_add] at hz
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h₁.ne')
    (leadingCoeff_ne_zero.mpr hp')) hne hz

omit [CharZero K] in
lemma integral_slope (hr : 1 < r) (hγ : 0 < γ)
    (hf : Crest a (-1) r γ 0 f)
    (h : (face a (-1) (r*wt a (-1) γ 0) f).coeff (r*γ-1) ≠ 0) :
    ∃ n : ℕ, a = -(n : ℚ) := by
  obtain ⟨n,hn,_⟩ := hf.bound.of_face_coeff (by norm_num) h
  have hr' : 1 ≤ r*γ := Nat.mul_pos (by omega) hγ
  rw [wt,wt,Nat.cast_sub hr',Nat.cast_mul,Nat.cast_one,Nat.cast_zero] at hn
  exact ⟨n,by linarith⟩

section WeightedTranslation

omit [CharZero K]

lemma translate_X (n : ℕ) (x : K) :
    Below (-(n : ℚ)) (-1) (-n : ℚ) (X + C (monomial n x)) ∧
    face (-(n : ℚ)) (-1) (-n : ℚ) (X + C (monomial n x)) = X + C x := by
  have he : X + C (monomial n x) = cell 1 0 1 + cell 0 n x := by
    simp [cell,← C_mul_X_pow_eq_monomial]
  rw [he,face_add,face_cell,face_cell]
  refine ⟨(Below.atom _ _ _ (by simp [wt])).add (Below.atom _ _ _ (by simp [wt])),?_⟩
  simp [wt,← C_mul_X_pow_eq_monomial]

lemma weighted_translation (hf : Below (-(n : ℚ)) (-1) d f) (t : K) :
    Below (-(n : ℚ)) (-1) d (taylor (monomial n t) f) ∧
    face (-(n : ℚ)) (-1) d (taylor (monomial n t) f) =
      taylor t (face (-(n : ℚ)) (-1) d f) := by
  refine hf.induction (P := fun p => Below (-(n : ℚ)) (-1) d (taylor (monomial n t) p) ∧
    face (-(n : ℚ)) (-1) d (taylor (monomial n t) p) =
      taylor t (face (-(n : ℚ)) (-1) d p)) ?_ ?_ ?_
  · rw [map_zero,face_zero,map_zero]
    exact ⟨Below.zero _ _ _,rfl⟩
  · intro p q _ _ hp hq
    rw [map_add,face_add,face_add,map_add,hp.2,hq.2]
    exact ⟨hp.1.add hq.1,rfl⟩
  intro i j c hw
  have h : taylor (monomial n t) (cell i j c) =
      cell 0 j c * (X + C (monomial n t))^i := by
    simp [cell,← C_mul_X_pow_eq_monomial,taylor_mul,taylor_pow]
  have hb : Below (-(n : ℚ)) (-1) (d-i*(-(n : ℚ))) (cell 0 j c) :=
    Below.atom _ _ _ (by norm_num [wt] at hw ⊢; linarith)
  obtain ⟨hX,hX'⟩ := translate_X n t
  have he : d - i*(-(n : ℚ)) + i*(-(n : ℚ)) = d := by ring
  rw [h,face_cell i j c]
  refine ⟨by simpa only [he] using hb.mul (hX.pow i),?_⟩
  have hf' := hb.mul_face (hX.pow i)
  rw [he,hX.pow_face,hX',face_cell] at hf'
  rw [hf']
  split_ifs with h₁ h₂ h₂
  · simp [← C_mul_X_pow_eq_monomial,taylor_mul,taylor_pow]
  · norm_num [wt] at h₁ h₂
    exfalso; apply h₂; linarith
  · norm_num [wt] at h₁ h₂
    exfalso; apply h₁; linarith
  simp

end WeightedTranslation

omit [CharZero K] in
lemma Crest.translate (hf : Crest (-(n : ℚ)) (-1) r γ 0 (chart A B R z f))
    {x : K} (ht : r*γ ≤ (taylor x (face (-(n : ℚ)) (-1)
      (r*wt (-(n : ℚ)) (-1) γ 0) (chart A B R z f))).natTrailingDegree)
    (h : 0 < r*γ) :
    Anchor (-(n : ℚ)) (-1) r γ 0 (chart A B R (monomial n x+z) f) := by
  obtain ⟨hb,he⟩ := weighted_translation hf.bound x
  have htay : chart A B R (monomial n x+z) f = taylor (monomial n x) (chart A B R z f) := by
    rw [chart_def,chart_def,taylor_taylor]
  rw [htay]
  have hb' : (-(1:ℚ)) ≠ 0 := by norm_num
  have hd : (taylor x (face (-(n : ℚ)) (-1) (r*wt (-(n : ℚ)) (-1) γ 0)
      (chart A B R z f))).natDegree = r*γ := by rw [natDegree_taylor,hf.degree]
  refine ⟨hb,?_,?_⟩
  · rw [← hb.face_coeff hb' (wt_scale _ _ r γ 0),he,← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hd.symm ▸ h))
  intro i j hi hij
  refine lt_of_le_of_ne (hb i j hij) ?_
  intro hw
  rw [← hb.face_coeff hb' hw,he] at hij
  exact hij (coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le ht))

/-- In the absence of a gap or a common factor the next tie can always
be removed, and must have a strictly larger integral cost less than m. -/
lemma advance [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hγ : 0 < γ) (hprime : Nat.Coprime D γ) (hB : 0 < B) (hA : m+B = A)
    (hm : m ≤ D) (hD : D < m*γ) (hD' : m*γ ≤ D+γ)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Below A (-(B : ℚ)) ↑(s*D : ℕ) g)
    (hF : Anchor (-(n : ℚ)) (-1) r γ 0 (chart A B (r*D) z f))
    (hG : Anchor (-(n : ℚ)) (-1) s γ 0 (chart A B (s*D) z g)) :
    ∃ (n' : ℕ) (z' : K[X]), n < n' ∧ n' < m ∧
      Anchor (-(n' : ℚ)) (-1) r γ 0 (chart A B (r*D) z' f) ∧
      Anchor (-(n' : ℚ)) (-1) s γ 0 (chart A B (s*D) z' g) := by
  classical
  have hR : m ≤ r*D := hm.trans (Nat.le_mul_of_pos_left _ (by omega))
  let T := r*D+s*D-m
  have hT : T+m = r*D+s*D := by unfold T; omega
  have hscl := chart_pair (by omega : A+T = r*D+s*D+B) hf hg z hj
  have hc' : (B : K)*c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hB.ne') hc
  obtain ⟨a,ha,hp,hq,ht⟩ := scaled_line hc' hscl hr hs hγ hF hG
  obtain ⟨hm',hd,he⟩ := scaled_leading hc' hscl hT hr hs hγ hD hD' hp hq
  have hσ : 0 < (A : ℚ)-B+a := by rw [← hA,Nat.cast_add,add_sub_cancel_right]; exact hm'
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  have hcard := one_root hr hcop hγ hprime (by omega) hB hc hj hf hg (hp.lead hb)
    rfl (effective_eq _ _ _ _) hp.degree hd hσ (hq.lead hb).nz he
  rw [effective_eq] at he
  obtain ⟨hprev,x,hx,hy⟩ := full_translation hr hs hγ hd hp.degree hq.degree he ht hcard
  obtain ⟨n',rfl⟩ := integral_slope hr hγ hp hprev
  refine ⟨n',monomial n' x + z,?_,?_,hp.translate hx (Nat.mul_pos (by omega) hγ),
    hq.translate hy (Nat.mul_pos (by omega) hγ)⟩
  · exact_mod_cast (neg_lt_neg_iff.mp ha)
  have h : (n' : ℚ) < m := by linarith
  exact_mod_cast h

lemma chart_obstruction [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s)
    (hcop : Nat.Coprime r s) (hγ : 0 < γ) (hB : 0 < B) (hA : m+B = A)
    (hm : m ≤ D) (hD : D < m*γ)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Below A (-(B : ℚ)) ↑(s*D : ℕ) g)
    (hF : Anchor (-(n : ℚ)) (-1) r γ 0 (chart A B (r*D) z f))
    (hG : Anchor (-(n : ℚ)) (-1) s γ 0 (chart A B (s*D) z g)) :
    ¬ Nat.Coprime D γ ∨ D+γ < m*γ := by
  by_contra! h
  obtain ⟨hprime,hD'⟩ := h
  generalize hj' : m-n = j
  induction j using Nat.strong_induction_on generalizing n z with
  | h j ih =>
    obtain ⟨n',z',hn',hn'',hf',hg'⟩ :=
      advance hr hs hcop hγ hprime hB hA hm hD hD' hc hj hf hg hF hG
    exact ih (m-n') (by omega) hf' hg' rfl

section Initial

omit [CharZero K]

lemma raw_first (hf : Below A (-(B : ℚ)) R f) :
    face 0 (-1) 0 (raw A B R f) = face A (-(B : ℚ)) R f := by
  refine hf.induction (P := fun p => face 0 (-1) 0 (raw A B R p) =
    face A (-(B : ℚ)) R p) ?_ ?_ ?_
  · simp [raw_zero,face_zero]
  · intro p q _ _ hp hq
    rw [raw_add,face_add,face_add,hp,hq]
  intro i j c h
  rw [raw_cell,face_cell,face_cell]
  have he : wt 0 (-1) i (R+B*j-A*i) = 0 ↔ wt A (-(B : ℚ)) i j = R := by
    have hh := index_le h
    rw [wt,wt,Nat.cast_sub hh]
    push_cast
    constructor <;> intro h₁ <;> linarith
  simp only [he]

lemma first_bound (f : Plane K) : Below 0 (-1) 0 f := by
  intro i j _
  simp [wt]

lemma chart_first (hf : Below A (-(B : ℚ)) R f) (x : K) :
    face 0 (-1) 0 (chart A B R (C x) f) = taylor x (face A (-(B : ℚ)) R f) := by
  have h : Below (-(↑(0 : ℕ) : ℚ)) (-1) 0 (raw A B R f) := by
    simpa using first_bound (raw A B R f)
  simpa [chart_def,raw_first hf] using (weighted_translation h x).2

lemma chart_initial (hf : Lead A (-(B : ℚ)) R f) {x : K}
    (ht : (taylor x (face A (-(B : ℚ)) R f)).natTrailingDegree = r*γ) :
    Anchor (-(↑(0 : ℕ) : ℚ)) (-1) r γ 0 (chart A B R (C x) f) := by
  simp only [Nat.cast_zero,neg_zero]
  have hb := first_bound (chart A B R (C x) f)
  have he := chart_first hf.bound x
  have hzero : r*wt 0 (-1) γ 0 = 0 := by simp [wt]
  refine ⟨by rwa [hzero],?_,?_⟩
  · rw [← hb.face_coeff (by norm_num) (show wt 0 (-1) (r*γ) (r*0) = 0 by simp [wt]),
      he,← ht]
    exact coeff_natTrailingDegree_ne_zero.mpr (mt (taylor_eq_zero x _).mp hf.nz)
  intro i j hi h
  rw [hzero]
  refine lt_of_le_of_ne (hb _ _ h) ?_
  intro hw
  rw [← hb.face_coeff (by norm_num) hw,he] at h
  exact h (coeff_eq_zero_of_lt_natTrailingDegree (by omega))

end Initial

/-- A necessary condition at every nonzero root of large multiplicity.
The same condition also holds at zero when its order is large enough. -/
theorem root_obstruction [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s)
    (hcop : Nat.Coprime r s) (hγ : 0 < γ) (hB : 0 < B) (hA : m+B = A)
    (hm : m ≤ D) (hD : D < m*γ)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g)
    {x : K}
    (hx : (taylor x (face A (-(B : ℚ)) ↑(r*D : ℕ) f)).natTrailingDegree = r*γ)
    (hy : (taylor x (face A (-(B : ℚ)) ↑(s*D : ℕ) g)).natTrailingDegree = s*γ) :
    ¬ Nat.Coprime D γ ∨ D+γ < m*γ :=
  chart_obstruction hr hs hcop hγ hB hA hm hD hc hj hf.bound hg.bound
    (chart_initial hf hx) (chart_initial hg hy)

/- A nonzero root of a polynomial with gaps of size B in its support
has multiplicity at most the support length divided by B. An Euler
derivative removes the bottom term and loses exactly one order. -/

def killLow (p : K[X]) : K[X] :=
  X*p.derivative-C (p.natTrailingDegree : K)*p

omit [CharZero K] in
lemma killLow_coeff (p : K[X]) (i : ℕ) :
    (killLow p).coeff i = p.coeff i * ((i : K)-p.natTrailingDegree) := by
  rw [killLow,coeff_sub,euler_coeff,coeff_C_mul]
  ring

lemma killLow_order {x : K} (hx : x ≠ 0) (hp : p ≠ 0)
    (h : (taylor x p).natTrailingDegree = n+1) :
    killLow p ≠ 0 ∧ (taylor x (killLow p)).natTrailingDegree = n := by
  have he : taylor x (killLow p) =
      X*(taylor x p).derivative + C x*(taylor x p).derivative -
        C (p.natTrailingDegree : K)*taylor x p := by
    rw [killLow,map_sub,taylor_mul,taylor_mul,taylor_C,taylor_X,deriv_taylor,add_mul]
  have aux (j : ℕ) (hj : j ≤ n) :
      (taylor x (killLow p)).coeff j = x*((taylor x p).coeff (j+1)*(j+1 : ℕ)) := by
    rw [he,coeff_sub,coeff_add,euler_coeff,coeff_C_mul,coeff_C_mul,coeff_derivative,
      coeff_eq_zero_of_lt_natTrailingDegree (by omega : j < (taylor x p).natTrailingDegree)]
    simp
  have hn : (taylor x (killLow p)).coeff n ≠ 0 := by
    rw [aux n le_rfl]
    refine mul_ne_zero hx (mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (by omega)))
    rw [← h]
    exact coeff_natTrailingDegree_ne_zero.mpr (mt (taylor_eq_zero x _).mp hp)
  have hq : killLow p ≠ 0 := by intro hz; simp [hz] at hn
  refine ⟨hq,le_antisymm (natTrailingDegree_le_of_ne_zero hn) ?_⟩
  by_contra! ht
  apply coeff_natTrailingDegree_ne_zero.mpr (mt (taylor_eq_zero x _).mp hq)
  rw [aux _ ht.le,coeff_eq_zero_of_lt_natTrailingDegree (by omega :
    (taylor x (killLow p)).natTrailingDegree+1 < (taylor x p).natTrailingDegree)]
  simp

lemma gap_order {x : K} (hx : x ≠ 0) (hp : p ≠ 0)
    (hg : ∀ i j : ℕ, p.coeff i ≠ 0 → p.coeff j ≠ 0 → i < j → i+B ≤ j) :
    p.natTrailingDegree+B*(taylor x p).natTrailingDegree ≤ p.natDegree := by
  generalize h : (taylor x p).natTrailingDegree = n
  induction n generalizing p with
  | zero => simpa using natTrailingDegree_le_natDegree p
  | succ n ih =>
    obtain ⟨hq,ho⟩ := killLow_order hx hp h
    have sub (i : ℕ) (hi : (killLow p).coeff i ≠ 0) :
        p.coeff i ≠ 0 ∧ p.natTrailingDegree < i := by
      rw [killLow_coeff] at hi
      have h₁ := left_ne_zero_of_mul hi
      refine ⟨h₁,lt_of_le_of_ne (natTrailingDegree_le_of_ne_zero h₁) ?_⟩
      rintro rfl
      simp at hi
    have h₁ := sub _ (coeff_natTrailingDegree_ne_zero.mpr hq)
    have h₂ := sub _ (show (killLow p).coeff (killLow p).natDegree ≠ 0 by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hq)
    have hmin := hg _ _ (coeff_natTrailingDegree_ne_zero.mpr hp) h₁.1 h₁.2
    have hmax := le_natDegree_of_ne_zero h₂.1
    have hh := ih hq (fun i j h₁ h₂ => hg i j (sub i h₁).1 (sub j h₂).1) ho
    rw [Nat.mul_succ]
    omega

omit [CharZero K] in
lemma root_over_average [IsAlgClosed K] [DecidableEq K]
    (h₀ : 0 < p.natTrailingDegree) (h₁ : m*p.natTrailingDegree < R)
    (h₂ : R*k = m*p.natDegree) (h₃ : p.roots.toFinset.card ≤ k) :
    ∃ x : K, x ≠ 0 ∧ R < m*(taylor x p).natTrailingDegree := by
  have hdr (x : K) : p.roots.count x = (taylor x p).natTrailingDegree := by
    rw [count_roots,rootMultiplicity_eq_natTrailingDegree,taylor_apply]
  by_contra! hx
  have hz : 0 ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset,← Multiset.count_pos,hdr,taylor_zero]
    exact h₀
  have hlt : ∑ x ∈ p.roots.toFinset, m*p.roots.count x <
      ∑ _x ∈ p.roots.toFinset, R := by
    refine Finset.sum_lt_sum ?_ ⟨0,hz,?_⟩
    · intro x _
      rw [hdr]
      by_cases h : x = 0
      · rw [h,taylor_zero]; exact h₁.le
      exact hx x h
    rwa [hdr,taylor_zero]
  rw [← Finset.mul_sum,p.roots.toFinset_sum_count_eq,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,Finset.sum_const,smul_eq_mul,
    ← h₂,Nat.mul_comm R] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_right R h₃)

omit [CharZero K] in
lemma old_site (hf : Below A (-(B : ℚ)) R f)
    (hB : 0 < B) (h : (face A (-(B : ℚ)) R f).coeff i ≠ 0) :
    ∃ j : ℕ, A*i = R+B*j ∧ (f.coeff i).coeff j ≠ 0 := by
  obtain ⟨j,hj,hc⟩ := hf.of_face_coeff
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')) h
  unfold wt at hj
  have h' : (A : ℚ)*i = R+(B : ℚ)*j := by linarith
  exact ⟨j,by exact_mod_cast h',hc⟩

lemma old_span (hf : Lead A (-(B : ℚ)) R f) (hB : 0 < B)
    (hab : Nat.Coprime A B) {x : K} (hx : x ≠ 0) :
    R + A*(B*(taylor x (face A (-(B : ℚ)) R f)).natTrailingDegree) ≤
      A*(face A (-(B : ℚ)) R f).natDegree := by
  let p := face A (-(B : ℚ)) R f
  have hh (i j : ℕ) (hi : p.coeff i ≠ 0) (hj : p.coeff j ≠ 0) (hij : i < j) :
      i+B ≤ j := by
    obtain ⟨y,hy,_⟩ := old_site hf.bound hB hi
    obtain ⟨z,hz,_⟩ := old_site hf.bound hB hj
    have hd : B ∣ A*(j-i) := by
      refine ⟨z-y,?_⟩
      rw [Nat.mul_sub,Nat.mul_sub,hy,hz]
      omega
    have hdiv := hab.symm.dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (show 0 < j-i by omega) hdiv
    omega
  have h₁ := gap_order hx hf.nz hh
  obtain ⟨_,he,_⟩ := old_site hf.bound hB (coeff_natTrailingDegree_ne_zero.mpr hf.nz)
  have h₂ := Nat.mul_le_mul_left A h₁
  rw [Nat.mul_add,he] at h₂
  omega

lemma root_orders (hr : 1 < r) (hs : 1 < s)
    (hA : m+B = A) (hm : 0 < m) (hD : m ≤ D)
    {c : K} (hj : jac f g = C (C c))
    (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g) :
    s*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree =
      r*(face A (-(B : ℚ)) ↑(s*D : ℕ) g).natDegree ∧
    ∀ x : K, s*(taylor x (face A (-(B : ℚ)) ↑(r*D : ℕ) f)).natTrailingDegree =
      r*(taylor x (face A (-(B : ℚ)) ↑(s*D : ℕ) g)).natTrailingDegree := by
  have hpos : (0 : ℚ) < D := by exact_mod_cast (by omega : 0 < D)
  have hd : (A : ℚ) + -(B : ℚ) < r*(D : ℚ)+s*(D : ℚ) := by
    have hx : m < r*D + s*D :=
      lt_of_le_of_lt (hD.trans (Nat.le_mul_of_pos_left _ (by omega)))
        (Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega)))
    rw [← hA,Nat.cast_add,add_neg_cancel_right]
    exact_mod_cast hx
  simp only [Nat.cast_mul] at hf hg ⊢
  have he := face_relation hpos hd hf.bound hg.bound hj
  refine ⟨degree_relation hf.nz hg.nz he,?_⟩
  intro x
  have hconst (n : ℕ) : taylor x (n : K[X]) = n := by rw [← C_eq_natCast,taylor_C]
  have h := congrArg (taylor x) he
  simp only [taylor_mul,hconst,← deriv_taylor] at h
  exact order_ratio (mt (taylor_eq_zero x _).mp hf.nz)
    (mt (taylor_eq_zero x _).mp hg.nz) h

theorem necessary_root [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hA : m+B = A) (hm : 0 < m) (hB : 0 < B) (hab : Nat.Coprime A B) (hD : A ≤ D)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g)
    (hlo : m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natTrailingDegree < r*D)
    (hhi : r*D < m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree) :
    ∃ u k γ : ℕ, (face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree = r*u ∧ 2 ≤ k ∧
      D*k = m*u ∧ D < m*γ ∧ D + A*(B*γ) ≤ A*u ∧
      ∃ x : K, x ≠ 0 ∧
        (taylor x (face A (-(B : ℚ)) ↑(r*D : ℕ) f)).natTrailingDegree = r*γ ∧
        (taylor x (face A (-(B : ℚ)) ↑(s*D : ℕ) g)).natTrailingDegree = s*γ := by
  classical
  have hr' : 0 < r := by omega
  have hrD : 0 < r*D := Nat.mul_pos hr' (by omega)
  have hb : -(B : ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
  let p := face A (-(B : ℚ)) ↑(r*D : ℕ) f
  obtain ⟨_,h0,_⟩ := old_site hf.bound hB (coeff_natTrailingDegree_ne_zero.mpr hf.nz)
  have h₀ : 0 < p.natTrailingDegree := by
    have h : 0 < A*p.natTrailingDegree := by rw [h0]; omega
    exact Nat.pos_of_mul_pos_left h
  have hmany := at_least_two h₀ (Nat.lt_of_mul_lt_mul_left (hlo.trans hhi))
  obtain ⟨v,hv,_⟩ := hf.upper hb
  have hm' : (A : ℚ)+ -(B : ℚ) = m := by rw [← hA,Nat.cast_add,add_neg_cancel_right]
  obtain ⟨k,hk,hd⟩ := face_size hc hj hf (by exact_mod_cast hrD) hb
    (by rw [hm']; exact_mod_cast hm) rfl hv
  obtain ⟨hk',he,_⟩ := hd.resolve_left (by intro h; rw [h] at hk; exact hmany.not_ge hk)
  rw [hm'] at he
  have he' : r*D*k = m*p.natDegree := by exact_mod_cast he
  obtain ⟨hdeg,hord⟩ := root_orders hr hs hA hm (by omega) hj hf hg
  obtain ⟨u,hu,_⟩ := split_ratio hr' hcop hdeg
  obtain ⟨x,hx,hx'⟩ := root_over_average h₀ hlo he' hk
  obtain ⟨γ,hγ,hγ'⟩ := split_ratio hr' hcop (hord x)
  have hspan := old_span hf hB hab hx
  change p.natDegree = r*u at hu
  change (taylor x p).natTrailingDegree = r*γ at hγ
  rw [hγ] at hx'
  rw [hu] at he'
  refine ⟨u,k,γ,hu,hk',?_,?_,?_,x,hx,hγ,hγ'⟩
  · rw [Nat.mul_assoc,Nat.mul_left_comm m] at he'
    exact Nat.eq_of_mul_eq_mul_left hr' he'
  · rw [Nat.mul_left_comm m] at hx'
    exact Nat.lt_of_mul_lt_mul_left hx'
  change r*D + A*(B*(taylor x p).natTrailingDegree) ≤ A*p.natDegree at hspan
  rw [hγ,hu,Nat.mul_left_comm B,Nat.mul_left_comm A,Nat.mul_left_comm A r u,
    ← Nat.mul_add] at hspan
  exact Nat.le_of_mul_le_mul_left hspan hr'

lemma index_wt (h : A*i ≤ R+B*j) : wt A (-(B : ℚ)) i j ≤ R := by
  have h' : (A : ℚ)*i ≤ R+(B : ℚ)*j := by exact_mod_cast h
  unfold wt
  linarith

/- A supporting line at a positive chart depth J. The effective
degree before charging X is D, so the original cap is N = D+J. -/

variable {J W : ℕ}

lemma aligned_orders (hd : 0 < d) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : bracketForm (r*d) (s*d) p q = 0) :
    s*p.natTrailingDegree = r*q.natTrailingDegree := by
  have h := align_trailing hp hq he
  suffices (s : ℚ)*p.natTrailingDegree = r*(q.natTrailingDegree : ℚ) by exact_mod_cast this
  apply mul_left_cancel₀ hd.ne'
  linear_combination -h

lemma chart_bottom {v : ℕ} (hr : 0 < r) (hcop : Nat.Coprime r s) (hb : b ≠ 0)
    (hf : Crest a b r u v f) (hg : Crest a b s u v g)
    (ht : (face a b (r*wt a b u v) f).natTrailingDegree < r*u ∨
          (face a b (s*wt a b u v) g).natTrailingDegree < s*u)
    (hd : 0 < d)
    (hzero : bracketForm (r*d) (s*d) (face a b (r*wt a b u v) f)
      (face a b (s*wt a b u v) g) = 0) :
    ∃ i j : ℕ, i < u ∧ wt a b i j = wt a b u v ∧
      (face a b (r*wt a b u v) f).natTrailingDegree = r*i ∧
      (face a b (s*wt a b u v) g).natTrailingDegree = s*i ∧
      Anchor a b r i j f ∧ Anchor a b s i j g := by
  have lf := hf.lead hb
  have lg := hg.lead hb
  have he := aligned_orders hd lf.nz lg.nz hzero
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

omit [CharZero K] in
lemma chart_line {T : ℕ} {c : K} (hc : c ≠ 0)
    (hs : scaledBracket R S F G = cell 0 T c)
    (hr : 1 < r) (hs' : 1 < s) (hγ : 0 < γ)
    (hf : Anchor b (-1) r γ J F) (hg : Anchor b (-1) s γ J G) :
    ∃ a : ℚ, a < b ∧ Crest a (-1) r γ J F ∧ Crest a (-1) s γ J G ∧
      ((face a (-1) (r*wt a (-1) γ J) F).natTrailingDegree < r*γ ∨
       (face a (-1) (s*wt a (-1) γ J) G).natTrailingDegree < s*γ) := by
  let U := choices F (-1) (r*γ) (r*J) ∪ choices G (-1) (s*γ) (s*J)
  have hU : U.Nonempty := by
    rcases scaled_support hc hs with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨_,Finset.mem_union_left _ (mem_choices.mpr
        ⟨0,j,Nat.mul_pos (by omega) hγ,h,rfl⟩)⟩
    exact ⟨_,Finset.mem_union_right _ (mem_choices.mpr
      ⟨0,j,Nat.mul_pos (by omega) hγ,h,rfl⟩)⟩
  let a := U.max' hU
  have hsel := Finset.mem_union.mp (U.max'_mem hU)
  have ha : a < b := hsel.elim hf.smaller hg.smaller
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  have hp := hf.move ha hb (fun _ h => Finset.le_max' U _ (Finset.mem_union_left _ h))
  have hq := hg.move ha hb (fun _ h => Finset.le_max' U _ (Finset.mem_union_right _ h))
  exact ⟨a,ha,hp,hq,hsel.imp (hp.tie hb) (hq.tie hb)⟩

omit [CharZero K] in
lemma chart_critical_zero (hr : 1 < r) (hs : 1 < s) (hγ : 0 < γ)
    (hD : m*γ ≤ D+γ) (hd : 0 < (D : ℚ)+a*γ)
    (he : (m : ℚ)+a = (r+s : ℚ)*(D+a*γ))
    (heD : D+J = N) (hf : Below a (-1) (r*wt a (-1) γ J) f) :
    (face a (-1) (r*wt a (-1) γ J) f).coeff 0 = 0 := by
  by_contra hx
  obtain ⟨j,hj,_⟩ := hf.of_face_coeff (by norm_num) hx
  simp [wt] at hj
  have hl := critical_gap hs hγ hD hd he
  have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have hD₀ : (D : ℚ)+J = N := by exact_mod_cast heD
  have hlt : (j : ℚ) < r*(N : ℚ) := by
    linarith [mul_pos hr' hd,congrArg (fun x => (r : ℚ)*x) hD₀]
  have hlt' : j < r*N := by exact_mod_cast hlt
  have hle : (j : ℚ)+1 ≤ r*(N : ℚ) := by exact_mod_cast hlt'
  linarith [congrArg (fun x => (r : ℚ)*x) hD₀]

lemma chart_weight (r γ : ℕ) (a : ℚ) (heD : D+J = N) :
    (↑(r*N : ℕ) : ℚ) + r*wt a (-1) γ J = r*((D : ℚ)+a*γ) := by
  rw [← heD,wt]
  push_cast
  ring

lemma effective_or_zero (hr : 1 < r) (hγ : 0 < γ) (hD : D ≤ m*γ)
    (h : (m : ℚ)+a ≤ (r+s : ℚ)*(D+a*γ)) :
    (0 < (m : ℚ)+a ∧ 0 < (D : ℚ)+a*γ) ∨
    ((m : ℚ)+a = 0 ∧ (D : ℚ)+a*γ = 0) := by
  rcases hD.eq_or_lt with he|hlt
  · have hd : (D : ℚ)+a*γ = ((m : ℚ)+a)*γ := by rw [he,Nat.cast_mul,add_mul]
    have h₁ : (1 : ℚ) < (r+s : ℚ)*γ := by
      exact_mod_cast lt_of_lt_of_le (by omega : 1 < r+s) (Nat.le_mul_of_pos_right _ hγ)
    rw [hd] at h ⊢
    rcases lt_trichotomy 0 ((m : ℚ)+a) with hm|hm|hm
    · exact .inl ⟨hm,mul_pos hm (by exact_mod_cast hγ)⟩
    · exact .inr ⟨hm.symm,by rw [← hm,zero_mul]⟩
    linarith [mul_lt_mul_of_neg_left h₁ hm]
  exact .inl (positive_effective hr hγ hlt h)

lemma chart_leading {T : ℕ} {c : K} (hc : c ≠ 0)
    (hscl : scaledBracket (r*N) (s*N) F G = cell 0 T c)
    (hT : T+m = r*N+s*N) (hr : 1 < r) (hs : 1 < s) (hγ : 0 < γ)
    (hD : D ≤ m*γ) (hD' : m*γ ≤ D+γ) (heD : D+J = N)
    (hf : Crest a (-1) r γ J F) (hg : Crest a (-1) s γ J G) :
    0 < (m : ℚ)+a ∧ 0 < (D : ℚ)+a*γ ∧
    bracketForm (r*((D : ℚ)+a*γ)) (s*((D : ℚ)+a*γ))
        (face a (-1) (r*wt a (-1) γ J) F) (face a (-1) (s*wt a (-1) γ J) G) = 0 := by
  have hbound := hf.bound.scaled (r*N) (s*N) hg.bound
  have he := hf.bound.scaled_face (r*N) (s*N) hg.bound
  rw [hscl] at hbound
  rw [hscl,face_cell,chart_weight r γ a heD,chart_weight s γ a heD] at he
  have hh := hbound 0 T (by simpa [cell])
  have hT' : (T : ℚ)+m = r*((D : ℚ)+J)+s*(D+J : ℚ) := by
    rw [← heD] at hT
    exact_mod_cast hT
  have h : (m : ℚ)+a ≤ (r+s : ℚ)*(D+a*γ) := by
    unfold wt at hh
    push_cast at hh
    linarith
  have iff : wt a (-1) 0 T = r * wt a (-1) γ J + s * wt a (-1) γ J - a ↔
      (m : ℚ)+a = (r+s : ℚ)*(D+a*γ) := by
    unfold wt
    push_cast
    constructor <;> intro hx <;> linarith
  rw [if_congr iff rfl rfl] at he
  rcases effective_or_zero hr hγ hD h with ⟨hm,hd⟩|⟨hm,hd⟩
  · refine ⟨hm,hd,?_⟩
    split_ifs at he with ht
    · have hp := chart_critical_zero hr hs hγ hD' hd ht heD hf.bound
      have hq := chart_critical_zero hs hr hγ hD' hd (by rwa [add_comm (s : ℚ)]) heD hg.bound
      have h₀ := congrArg (fun p : K[X] => p.coeff 0) he
      simp [bracketForm,hp,hq,hc] at h₀
    exact neg_eq_zero.mp he.symm
  simp [hm,hd,bracketForm,hc] at he

/- Increase the cost while the initial site is on or above the new
diagonal. The w exponent J strictly increases at every tie. -/
lemma next_chart {T : ℕ} {c : K} (hc : c ≠ 0)
    (hscl : scaledBracket (r*N) (s*N) F G = cell 0 T c)
    (hT : T+1 = r*N+s*N) (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hD : 0 < D) (hD' : D ≤ γ) (heD : D+J = N) (hb : b ≤ 0)
    (hF : Anchor b (-1) r γ J F) (hG : Anchor b (-1) s γ J G) :
    ∃ (a : ℚ) (i j : ℕ), a < b ∧ 0 < 1+a ∧ 0 < (D : ℚ)+a*γ ∧
      i < γ ∧ J < j ∧ j < N ∧ wt a (-1) i j = wt a (-1) γ J ∧
      Crest a (-1) r γ J F ∧ Crest a (-1) s γ J G ∧
      bracketForm (r*((D : ℚ)+a*γ)) (s*((D : ℚ)+a*γ))
        (face a (-1) (r*wt a (-1) γ J) F) (face a (-1) (s*wt a (-1) γ J) G) = 0 ∧
      (face a (-1) (r*wt a (-1) γ J) F).natTrailingDegree = r*i ∧
      (face a (-1) (s*wt a (-1) γ J) G).natTrailingDegree = s*i ∧
      Anchor a (-1) r i j F ∧ Anchor a (-1) s i j G := by
  have hγ : 0 < γ := by omega
  obtain ⟨a,ha,hf,hg,ht⟩ := chart_line hc hscl hr hs hγ hF hG
  obtain ⟨hm,hd,he⟩ := chart_leading hc hscl hT hr hs hγ
    (by simpa using hD') (by simp) heD hf hg
  obtain ⟨i,j,hi,hw,hp,hq,hF',hG'⟩ :=
    chart_bottom (by omega) hcop (by norm_num) hf hg ht hd he
  have ha' := ha.trans_le hb
  have hi' : (i : ℚ) < γ := by exact_mod_cast hi
  have hj : J < j := by
    suffices (J : ℚ) < j by exact_mod_cast this
    unfold wt at hw
    linarith [mul_neg_of_neg_of_pos ha' (sub_pos.mpr hi')]
  have hj' : j < N := by
    suffices (j : ℚ) < N by exact_mod_cast this
    have hN : (D : ℚ)+J = N := by exact_mod_cast heD
    unfold wt at hw
    linarith [mul_nonpos_of_nonpos_of_nonneg ha'.le (Nat.cast_nonneg (α := ℚ) i)]
  exact ⟨a,i,j,ha,by simpa using hm,hd,hi,hj,hj',hw,hf,hg,he,hp,hq,hF',hG'⟩

lemma chart_depth {T : ℕ} {c : K} (hc : c ≠ 0)
    (hscl : scaledBracket (r*N) (s*N) F G = cell 0 T c)
    (hT : T+1 = r*N+s*N) (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (heD : J+1 = N) (hγ : 0 < γ) (hb : b ≤ 0)
    (hF : Anchor b (-1) r γ J F) (hG : Anchor b (-1) s γ J G) : False := by
  obtain ⟨_,_,_,_,_,_,_,h₁,h₂,_⟩ :=
    next_chart hc hscl hT hr hs hcop one_pos hγ (by omega) hb hF hG
  omega

lemma normalized_count [IsAlgClosed K] [DecidableEq K] {c : K}
    (hc : c ≠ 0) (hr : 0 < r) (hd : 0 < d) (hσ : 0 < σ)
    (hp : p ≠ 0) (hv : v ≠ 0)
    (he : bracketForm (r*d) h p q = C c * v)
    (hw : bracketForm (r*d) (r*d+h-σ) p v = 0)
    (hn : p.natDegree = r*γ) (ht : 1 < p.roots.toFinset.card) :
    d*p.roots.toFinset.card ≤ σ*γ := by
  have hq : q ≠ 0 := by
    rintro rfl
    apply mul_ne_zero (C_ne_zero.mpr hc) hv
    rw [← he]
    simp [bracketForm]
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hrd := mul_pos hr' hd
  have hal := aligned_degree hc hrd hσ hp hv he hw ht
  have ha := align hp hv hw
  have hle := count_bound hrd hσ hp hq hv he hw
  rw [hn] at hal ha hle
  push_cast at hal ha
  have hl : (v.natDegree : ℚ)+p.roots.toFinset.card ≤ r*(γ : ℚ)+q.natDegree := by
    exact_mod_cast hle
  apply le_of_mul_le_mul_left _ hr'
  linarith [mul_le_mul_of_nonneg_left hl hrd.le]

lemma chart_count [IsAlgClosed K] [DecidableEq K]
    (hr : 1 < r) (hγ : 0 < γ) (hR : A ≤ R+B) (hB : 0 < B)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Lead a (-1) d (chart A B R z f))
    (hp : face a (-1) d (chart A B R z f) = p)
    (hD : R+d = r*((D : ℚ)+a*γ)) (hN : p.natDegree = r*γ)
    (hd : 0 < (D : ℚ)+a*γ) (hσ : 0 < (A : ℚ)-B+a)
    (ht : 1 < p.roots.toFinset.card) :
    ((D : ℚ)+a*γ)*p.roots.toFinset.card ≤ (A-B+a : ℚ)*γ := by
  obtain ⟨q,v,h,T,j,hv,_,he,hw⟩ := shifted_witness hr hγ hR hB hc hj hf hg hF hp hD hN
  have hc' : -(B : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
  rw [hD] at he hw
  exact normalized_count hc' (by omega) hd hσ (hp ▸ hF.nz) hv he hw hN ht

omit [CharZero K] in
lemma reciprocal_spacing (hF : Below a (-1) d F) (he : a*γ = -(1 : ℚ))
    (hp : face a (-1) d F = p) :
    ∀ i j : ℕ, p.coeff i ≠ 0 → p.coeff j ≠ 0 → i < j → i+γ ≤ j := by
  intro i j hi hj hij
  subst p
  obtain ⟨k,hk,_⟩ := hF.of_face_coeff (by norm_num) hi
  obtain ⟨l,hl,_⟩ := hF.of_face_coeff (by norm_num) hj
  have h : (j : ℚ)+γ*l = i+γ*k := by
    unfold wt at hk hl
    linear_combination γ*hk - γ*hl + (j-i)*he
  have h' : j+γ*l = i+γ*k := by exact_mod_cast h
  have hlk : l < k := Nat.lt_of_mul_lt_mul_left (by omega : γ*l < γ*k)
  have := Nat.mul_le_mul_left γ hlk
  rw [Nat.mul_succ] at this
  omega

lemma many_roots [IsAlgClosed K] [DecidableEq K]
    (hr : 0 < r) (hγ : 0 < γ)
    (hn : p.natDegree = r*γ) (ht : p.natTrailingDegree = 0)
    (hs : ∀ i j : ℕ, p.coeff i ≠ 0 → p.coeff j ≠ 0 → i < j → i+γ ≤ j) :
    γ ≤ p.roots.toFinset.card := by
  have h₀ : 0 < p.natDegree := by rw [hn]; exact Nat.mul_pos hr hγ
  obtain ⟨x,hx⟩ := large_root h₀ (le_refl _)
  have hx' : x ≠ 0 := by rintro rfl; rw [taylor_zero,ht,mul_zero] at hx; omega
  have h₁ := gap_order hx' (ne_zero_of_natDegree_gt h₀) hs
  have hp : 0 < (taylor x p).natTrailingDegree := Nat.pos_of_mul_pos_left (h₀.trans_le hx)
  exact Nat.le_of_mul_le_mul_right (by omega) hp

/-- With cap twice the degree factor and a unit discrepancy, a root
of normalized order at least two cannot serve as a starting anchor. -/
lemma no_depth_two [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hγ : 2 ≤ γ) (hA : 1+B = A) (hB : 0 < B)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) ↑(r*2 : ℕ) f) (hg : Below A (-(B : ℚ)) ↑(s*2 : ℕ) g)
    (hF : Anchor 0 (-1) r γ 0 (chart A B (r*2) z f))
    (hG : Anchor 0 (-1) s γ 0 (chart A B (s*2) z g)) : False := by
  classical
  let T := r*2+s*2-1
  have hT : T+1 = r*2+s*2 := by unfold T; omega
  have hscl := chart_pair (by omega : A+T = r*2+s*2+B) hf hg z hj
  have hc' : (B : K)*c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hB.ne') hc
  obtain ⟨a,i,j,ha,hσ,hd,_,hj₁,hj₂,hw,hp,hq,_,ht,_,hF',hG'⟩ :=
    next_chart hc' hscl hT hr hs hcop (by decide) hγ rfl le_rfl hF hG
  have hj' : j = 1 := by omega
  subst j
  have hi : i = 0 := by
    by_contra! h
    exact chart_depth hc' hscl hT hr hs hcop rfl (by omega) ha.le hF' hG'
  subst i
  have he : a*γ = -(1 : ℚ) := by simpa [wt,eq_comm] using hw
  have hlead := hp.lead (by norm_num)
  rw [mul_zero] at ht
  have hm := many_roots (by omega) (by omega) hp.degree ht
    (reciprocal_spacing hp.bound he rfl)
  have h₁ : (A : ℚ)-B = 1 := by rw [← hA,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have h₂ : 0 < (A : ℚ)-B+a := by rwa [h₁]
  have h₃ := chart_count hr (by omega) (by omega) hB hc hj hf hg hlead rfl
    (effective_eq r 2 γ a) hp.degree hd h₂ (by omega)
  rw [h₁] at h₃
  have h₄ := le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr hm) hd.le) h₃
  norm_num [he] at h₄
  linarith

/-- At a crossing the ratio (A−B)/D cannot be one half. -/
theorem no_half [IsAlgClosed K]
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hA : m+B = A) (hm : 0 < m) (hB : 0 < B) (hab : Nat.Coprime A B) (hD : A ≤ D)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g)
    (hlo : m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natTrailingDegree < r*D)
    (hhi : r*D < m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree) :
    D ≠ 2*m := by
  intro he
  obtain ⟨_,_,γ,_,_,_,hγ,_,x,_,hx,hy⟩ :=
    necessary_root hr hs hcop hA hm hB hab hD hc hj hf hg hlo hhi
  have h := (root_orders hr hs hA hm (by omega) hj hf hg).2 0
  rw [taylor_zero,taylor_zero] at h
  obtain ⟨i,hi,_⟩ := split_ratio (by omega) hcop h
  rw [hi,mul_left_comm] at hlo
  have h₁ := Nat.lt_of_mul_lt_mul_left hlo
  have h₂ : i < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm m 2,← he])
  obtain ⟨j,hj',_⟩ := old_site hf.bound hB
    (coeff_natTrailingDegree_ne_zero.mpr hf.nz)
  have h₃ : A*(r*i) ≤ A*r := by
    apply Nat.mul_le_mul_left
    simpa using Nat.mul_le_mul_left r (show i ≤ 1 by omega)
  rw [hi] at hj'
  have h₄ : D ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r)
    rw [Nat.mul_comm r A]
    omega
  have he' : m = B := by omega
  have hd : B ∣ A := ⟨2,by omega⟩
  have hb := hab.gcd_eq_one
  rw [Nat.gcd_eq_right hd] at hb
  have h' : m = 1 := by omega
  have hD' : D = 2 := by omega
  subst h' hD'
  exact no_depth_two (γ := γ) (z := C x) hr hs hcop (by omega) hA hB hc hj hf.bound hg.bound
    (by simpa using chart_initial hf hx) (by simpa using chart_initial hg hy)

end

end PlaneFaces

open PlaneFaces in
open Polynomial in
theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro K _ _ _ δ W f g c r s A B m D γ x hr hs hcop ha hm hb hab hD hc hj hlo hhi hγ h
  obtain ⟨hf,hf',hx⟩ := h f r (.inl ⟨rfl,rfl⟩)
  obtain ⟨hg,hg',hy⟩ := h g s (.inr ⟨rfl,rfl⟩)
  have h₁ : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f :=
    ⟨fun i j h => index_wt (hf i j h),hf'⟩
  have h₂ : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g :=
    ⟨fun i j h => index_wt (hg i j h),hg'⟩
  have hγ' := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hγ)
  exact ⟨no_half hr hs hcop ha hm hb hab hD hc hj h₁ h₂ hlo hhi,
    root_obstruction hr hs hcop hγ' hb ha (by omega) hγ hc hj h₁ h₂ hx hy⟩
