import OMAStatements.S_mo_81172

/-!
Sylvester's law of inertia identifies the negative signature of A-tI with
the number of eigenvalues strictly below t, counted with multiplicity.
Eliminating a nonzero leading pivot changes only the next diagonal entry.
If a pivot vanishes and the next coupling is nonzero, the leading two entries
give one positive and one negative square and leave the remaining tridiagonal
form intact. If the coupling also vanishes, the zero row contributes nothing.
These steps give an exact linear-pass count, including at singular thresholds.
The proof constructs the invertible coordinate changes and checks the count
against the actual matrix spectrum. Bisection uses this count at the midpoint.
The final vector recurrence is the eigenvalue equation along the three bands.

For numerical software and the treatment of roundoff, see LAPACK's routines
DSTEBZ (eigenvalues by interval or index) and DSTEIN (vectors by inverse iteration).
https://www.netlib.org/lapack/explore-html/d6/d71/group__stein_ga387a6a45bb4b2072faf764c7afc33a72.html
-/

noncomputable section
open OMA.S_mo_81172
namespace OMA.S_mo_81172

section


theorem single_pivot (a b x y rest : ℝ) (ha : a ≠ 0) :
    a*x^2 + 2*b*x*y + rest =
      a*(x + b/a*y)^2 + (rest - b^2/a*y^2) := by
  field_simp
  ring

theorem zero_pivot_pair (b c d x y z rest : ℝ) :
    2*b*x*y + c*y^2 + 2*d*y*z + rest =
      ((b*x + c/2*y + d*z + y)^2 - (b*x + c/2*y + d*z - y)^2)/2 + rest := by
  ring

def pairCoords (b c d x y z : ℝ) : ℝ × ℝ :=
  (b*x + c/2*y + d*z + y, b*x + c/2*y + d*z - y)

def unpairCoords (b c d u v z : ℝ) : ℝ × ℝ :=
  (((u+v)/2 - c/2*((u-v)/2) - d*z)/b,(u-v)/2)

theorem pair_bijective (b c d z : ℝ) (hb : b ≠ 0) :
    Function.LeftInverse
      (fun q : ℝ × ℝ => unpairCoords b c d q.1 q.2 z)
      (fun q : ℝ × ℝ => pairCoords b c d q.1 q.2 z) ∧
    Function.RightInverse
      (fun q : ℝ × ℝ => unpairCoords b c d q.1 q.2 z)
      (fun q : ℝ × ℝ => pairCoords b c d q.1 q.2 z) := by
  constructor <;> rintro ⟨x,y⟩ <;> apply Prod.ext <;>
    dsimp [pairCoords,unpairCoords] <;> field_simp <;> ring

end

section


theorem bisect_spec (count : ℝ → ℕ) (k : ℕ) (a l u : ℝ)
    (oracle : ∀ t, k < count t ↔ a < t) (hl : l ≤ a) (hu : a ≤ u) (m : ℕ) :
    let r := bisect count k l u m
    r.1 ≤ a ∧ a ≤ r.2 ∧ r.2 - r.1 = (u-l)/(2:ℝ)^m := by
  induction m with
  | zero => exact ⟨hl,hu,by simp [bisect]⟩
  | succ m ih =>
    rcases ih with ⟨h₁,h₂,hw⟩
    dsimp only
    let r := bisect count k l u m
    have width : r.2 - r.1 = (u-l)/(2:ℝ)^m := hw
    change _ ∧ _ ∧ _
    simp only [bisect]
    by_cases h : k < count ((r.1+r.2)/2)
    · rw [if_pos h]
      exact ⟨h₁,((oracle _).mp h).le,by dsimp; rw [pow_succ,← div_div,← width]; ring⟩
    · rw [if_neg h]
      exact ⟨le_of_not_gt (fun h' => h ((oracle _).mpr h')),h₂,by dsimp; rw [pow_succ,← div_div,← width]; ring⟩

end

section


def head0 : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _+1, x => x 0

theorem head0_add (n : ℕ) (x y : Fin n → ℝ) :
    head0 n (x+y) = head0 n x + head0 n y := by cases n <;> simp [head0]

theorem head0_smul (n : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    head0 n (t • x) = t * head0 n x := by cases n <;> simp [head0]

def shift (a : ℕ → ℝ) (i : ℕ) := a (i+1)

def update (a b : ℕ → ℝ) (i : ℕ) := a (i+1) - if i=0 then b 0 ^ 2 / a 0 else 0

def form : (n : ℕ) → (ℕ → ℝ) → (ℕ → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _, _ => 0
  | n+1, a, b, x =>
    a 0 * (x 0)^2 + 2 * b 0 * x 0 * head0 n (Fin.tail x) +
      form n (shift a) (shift b) (Fin.tail x)

def weights : (n : ℕ) → (ℕ → ℝ) → (ℕ → ℝ) → (Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | 1, a, _ => fun _ => a 0
  | n+2, a, b =>
    if a 0=0 ∧ b 0≠0 then Fin.cons (1/2)
      (Fin.cons (-1/2) (weights n (shift (shift a)) (shift (shift b))))
    else Fin.cons (a 0) (weights (n+1) (update a b) (shift b))

def liftTail {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun x := Fin.cons (x 0) (e (Fin.tail x))
  invFun x := Fin.cons (x 0) (e.symm (Fin.tail x))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact congrFun (e.map_add (Fin.tail x) (Fin.tail y)) j
  map_smul' t x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact congrFun (e.map_smul t (Fin.tail x)) j

def shear {n : ℕ} (t : ℝ) : (Fin (n+2) → ℝ) ≃ₗ[ℝ] (Fin (n+2) → ℝ) where
  toFun x := Fin.cons (x 0 + t * x 1) (Fin.tail x)
  invFun x := Fin.cons (x 0 - t * x 1) (Fin.tail x)
  left_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  right_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  map_add' x y := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail] <;> ring
  map_smul' t x := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail] <;> ring

def pairMove {n : ℕ} (b c d : ℝ) (hb : b ≠ 0) :
    (Fin (n+2) → ℝ) ≃ₗ[ℝ] (Fin (n+2) → ℝ) where
  toFun x := let r := pairCoords b c d (x 0) (x 1) (head0 n (Fin.tail (Fin.tail x)))
             Fin.cons r.1 (Fin.cons r.2 (Fin.tail (Fin.tail x)))
  invFun x := let r := unpairCoords b c d (x 0) (x 1) (head0 n (Fin.tail (Fin.tail x)))
              Fin.cons r.1 (Fin.cons r.2 (Fin.tail (Fin.tail x)))
  left_inv x := by
    have h := (pair_bijective b c d (head0 n (Fin.tail (Fin.tail x))) hb).1 (x 0,x 1)
    funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simpa using congrArg Prod.fst h
    · simpa using congrArg Prod.snd h
    · simp [Fin.tail]
  right_inv x := by
    have h := (pair_bijective b c d (head0 n (Fin.tail (Fin.tail x))) hb).2 (x 0,x 1)
    funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simpa using congrArg Prod.fst h
    · simpa using congrArg Prod.snd h
    · simp [Fin.tail]
  map_add' x y := by
    have ht : Fin.tail (Fin.tail (x+y)) = Fin.tail (Fin.tail x) + Fin.tail (Fin.tail y) := rfl
    funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [pairCoords,ht,head0_add] <;> ring
  map_smul' t x := by
    have ht : Fin.tail (Fin.tail (t • x)) = t • Fin.tail (Fin.tail x) := rfl
    funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [pairCoords,ht,head0_smul] <;> ring

end

section


def squares {n : ℕ} (w x : Fin n → ℝ) := ∑ i, w i * (x i)^2

theorem squares_cons {n : ℕ} (a t : ℝ) (w x : Fin n → ℝ) :
    squares (Fin.cons a w) (Fin.cons t x) = a*t^2 + squares w x := by
  simp [squares,Fin.sum_univ_succ]

theorem form_update (n : ℕ) (a b : ℕ → ℝ) (x : Fin (n+1) → ℝ) :
    form (n+1) (update a b) (shift b) x =
    form (n+1) (shift a) (shift b) x - b 0^2/a 0*(x 0)^2 := by
  have h : shift (update a b) = shift (shift a) := by funext i; simp [shift,update]
  simp only [form,h]
  simp [update,shift]; ring

theorem single_step (n : ℕ) (a b : ℕ → ℝ) (h : ¬(a 0 = 0 ∧ b 0 ≠ 0))
    (x : Fin (n+2) → ℝ) : form (n+2) a b x =
      a 0 * (x 0 + b 0/a 0 * x 1)^2 + form (n+1) (update a b) (shift b) (Fin.tail x) := by
  rw [form_update]
  change a 0 * (x 0)^2 + 2*b 0*x 0*x 1 + _ = _
  by_cases ha : a 0 = 0
  · have hb : b 0 = 0 := by by_contra hn; exact h ⟨ha,hn⟩
    simp [ha,hb]
  · exact single_pivot (a 0) (b 0) (x 0) (x 1) _ ha

theorem pair_step (n : ℕ) (a b : ℕ → ℝ) (ha : a 0=0) (x : Fin (n+2) → ℝ) :
    let z := head0 n (Fin.tail (Fin.tail x))
    let q := pairCoords (b 0) (a 1) (b 1) (x 0) (x 1) z
    form (n+2) a b x = 1/2*q.1^2 + (-1/2*q.2^2 +
      form n (shift (shift a)) (shift (shift b)) (Fin.tail (Fin.tail x))) := by
  dsimp only
  simp only [form,ha,zero_mul,zero_add,head0,pairCoords]
  change 2*b 0*x 0*x 1 + (a 1*(x 1)^2 + 2*b 1*x 1*_ + _) = _
  ring

theorem diagonalizes : ∀ (n : ℕ) (a b : ℕ → ℝ),
    ∃ e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), ∀ x, form n a b x = squares (weights n a b) (e x)
  | 0, _, _ => ⟨LinearEquiv.refl _ _,fun _ => by simp [form,squares]⟩
  | 1, a, b => ⟨LinearEquiv.refl _ _,fun x => by simp [form,head0,squares,weights]⟩
  | n+2, a, b => by
    by_cases h : a 0=0 ∧ b 0≠0
    · obtain ⟨e,he⟩ := diagonalizes n (shift (shift a)) (shift (shift b))
      refine ⟨(pairMove (b 0) (a 1) (b 1) h.2).trans (liftTail (liftTail e)),fun x => ?_⟩
      rw [weights,if_pos h]
      simp only [LinearEquiv.trans_apply,liftTail,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
        pairMove,Fin.tail_cons,Fin.cons_zero,squares_cons]
      rw [← he]
      exact pair_step n a b h.1 x
    · obtain ⟨e,he⟩ := diagonalizes (n+1) (update a b) (shift b)
      refine ⟨(shear (b 0 / a 0)).trans (liftTail e),fun x => ?_⟩
      rw [weights,if_neg h]
      simp only [LinearEquiv.trans_apply,liftTail,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
        shear,Fin.tail_cons,Fin.cons_zero,squares_cons]
      rw [← he]
      exact single_step n a b h x

end

section
open Matrix
open scoped Matrix

theorem jacobi_hermitian (n : ℕ) (a b : ℕ → ℝ) : (jacobi n a b).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,jacobi,Matrix.of_apply]
  split_ifs <;> first | rfl | (congr 1; omega) | omega

theorem lowerBlock (n : ℕ) (a b : ℕ → ℝ) (i j : Fin n) :
    jacobi (n+1) a b i.succ j.succ = jacobi n (shift a) (shift b) i j := by
  simp [jacobi,shift,Fin.val_succ, Nat.add_right_comm]

theorem topEdge (n : ℕ) (a b : ℕ → ℝ) (j : Fin n) :
    jacobi (n+1) a b 0 j.succ = if j.val=0 then b 0 else 0 := by
  simp [jacobi,Fin.val_succ,Ne.symm (Fin.succ_ne_zero j)]

theorem leftEdge (n : ℕ) (a b : ℕ → ℝ) (i : Fin n) :
    jacobi (n+1) a b i.succ 0 = if i.val=0 then b 0 else 0 := by
  rw [← topEdge n a b i]
  exact (jacobi_hermitian n.succ a b).apply 0 i.succ

theorem cross (n : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    (∑ i, (if i.val=0 then t else 0) * x i) = t * head0 n x := by
  cases n with
  | zero => simp [head0]
  | succ n => simp [Fin.sum_univ_succ,head0]

theorem quadratic_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    A.toQuadraticForm' x = ∑ i, ∑ j, x i * A i j * x j := by
  change (Matrix.toLinearMap₂' ℝ A) x x = _
  rw [Matrix.toLinearMap₂'_apply']
  simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem sum_blocks {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    (∑ i, ∑ j, f i j) = f 0 0 + (∑ j : Fin n, f 0 j.succ) +
      (∑ i : Fin n, f i.succ 0) + ∑ i : Fin n, ∑ j : Fin n, f i.succ j.succ := by
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (f 0),Fin.sum_univ_succ (f (Fin.succ _))]
  rw [Finset.sum_add_distrib]; ring

theorem quadratic_form : ∀ (n : ℕ) (a b : ℕ → ℝ) (x : Fin n → ℝ),
    (jacobi n a b).toQuadraticForm' x = form n a b x
  | 0, _, _, _ => by rw [quadratic_sum]; simp [form]
  | n+1, a, b, x => by
    rw [quadratic_sum,sum_blocks]
    simp only [topEdge,leftEdge,lowerBlock]
    have hdiag : jacobi (n+1) a b 0 0 = a 0 := by simp [jacobi]
    have h₁ : (∑ j : Fin n, x 0 * (if j.val=0 then b 0 else 0) * x j.succ) =
        x 0 * (b 0 * head0 n (Fin.tail x)) := by
      simp_rw [mul_assoc,← Finset.mul_sum]
      rw [← cross]
      rfl
    have h₂ : (∑ i : Fin n, x i.succ * (if i.val=0 then b 0 else 0) * x 0) =
        b 0 * head0 n (Fin.tail x) * x 0 := by
      rw [← Finset.sum_mul,← cross]; congr 1
      apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
    rw [hdiag,h₁,h₂]
    have ih := quadratic_form n (shift a) (shift b) (Fin.tail x)
    rw [quadratic_sum] at ih
    rw [show (∑ i : Fin n, ∑ j : Fin n, x i.succ * jacobi n (shift a) (shift b) i j * x j.succ) =
       form n (shift a) (shift b) (Fin.tail x) from ih]
    rw [form]; ring

end

section
open Matrix QuadraticMap QuadraticForm
open scoped Matrix

theorem qdot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    A.toQuadraticForm' x = x ⬝ᵥ (A *ᵥ x) := by
  exact Matrix.toLinearMap₂'_apply' A x x

theorem pull_form {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    A.toQuadraticForm' (S *ᵥ x) = (Sᵀ*A*S).toQuadraticForm' x := by
  rw [qdot,qdot]
  simp only [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,Matrix.vecMul_vecMul]

theorem diag_form {n : ℕ} (w x : Fin n → ℝ) :
    (Matrix.diagonal w).toQuadraticForm' x = weightedSumSquares ℝ w x := by
  rw [qdot,weightedSumSquares_apply]
  simp only [dotProduct,Matrix.mulVec_diagonal,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem spectral_inertia {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian) (t : ℝ) :
    sigNeg (A - t • 1).toQuadraticForm' = {i | h.eigenvalues i < t}.ncard := by
  let U := h.eigenvectorUnitary
  let S : Matrix (Fin n) (Fin n) ℝ := U.val
  have hA : Sᵀ * A * S = Matrix.diagonal h.eigenvalues := by
    simpa [S,U,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose]
      using h.conjStarAlgAut_star_eigenvectorUnitary
  have hU : Sᵀ*S = 1 := by
    simpa [S,Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self U)
  have ht : Sᵀ * (A-t • 1) * S = diagonal (fun i => h.eigenvalues i - t) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hA,hU]
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have eqv : (weightedSumSquares ℝ (fun i => h.eigenvalues i-t)).Equivalent
      (A - t • 1).toQuadraticForm' := by
    refine ⟨{ toLinearEquiv := Matrix.UnitaryGroup.toLinearEquiv U, map_app' := fun x => ?_ }⟩
    change (A-t • 1).toQuadraticForm' (S *ᵥ x) = _
    rw [pull_form,ht,diag_form]
  simpa using sigNeg_of_equiv_weightedSumSquares eqv.symm

theorem jacobi_shift (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    jacobi n a b - t • 1 = jacobi n (fun i => a i-t) b := by
  ext i j; by_cases h : i=j <;> simp [jacobi,Matrix.one_apply,h]

theorem weight_count (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    {i | weights n (fun j => a j-t) b i < 0}.ncard =
      {i | (jacobi_hermitian n a b).eigenvalues i < t}.ncard := by
  let c := fun i => a i-t
  obtain ⟨e,he⟩ := diagonalizes n c b
  have eqv : (jacobi n c b).toQuadraticForm'.Equivalent
      (weightedSumSquares ℝ (weights n c b)) := by
    refine ⟨{ toLinearEquiv := e, map_app' := fun x => ?_ }⟩
    rw [quadratic_form,he,weightedSumSquares_apply]
    simp [squares,pow_two]
  rw [← spectral_inertia _ (jacobi_hermitian n a b) t,jacobi_shift]
  exact (sigNeg_of_equiv_weightedSumSquares eqv).symm

end

section


theorem sum_neg {n : ℕ} (w : Fin n → ℝ) :
    (∑ i, neg (w i)) = {i | w i < 0}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp [neg,Finset.sum_boole,Set.toFinset_setOf]

theorem scan_spec : ∀ (n : ℕ) (a b c d : ℕ → ℝ) (k : ℕ) (p : ℝ),
    c 0 = p → (∀ i, c (i+1) = a (k+i+1)) → (∀ i, d i = b (k+i)) →
    scan a b k p n = ∑ i, neg (weights n c d i)
  | 0, _, _, _, _, _, _, _, _, _ => by simp [scan]
  | 1, _, _, _, _, _, _, h, _, _ => by simp [scan,weights,h]
  | n+2, a, b, c, d, k, p, h, hc, hd => by
    have hd0 : d 0=b k := by simpa using hd 0
    by_cases hpair : p=0 ∧ b k≠0
    · have hp : c 0=0 ∧ d 0≠0 := by rwa [h,hd0]
      rw [scan,if_pos hpair,weights,if_pos hp,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      have hi := scan_spec n a b (shift (shift c)) (shift (shift d)) (k+2) (a (k+2))
        (by simpa [shift] using hc 1)
        (fun i => by simpa [shift,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc (i+2))
        (fun i => by simpa [shift,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hd (i+2))
      rw [hi]; norm_num [neg]
    · have hp : ¬(c 0=0 ∧ d 0≠0) := by rwa [h,hd0]
      rw [scan,if_neg hpair,weights,if_neg hp,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,h]
      congr 1
      apply scan_spec (n+1) a b (update c d) (shift d)
      · simp [update,h,hd0,hc]
      · intro i; simp [update,hc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · intro i; simp [shift,hd,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem count_correct (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    countBelow n a b t = {i | (jacobi_hermitian n a b).eigenvalues i < t}.ncard := by
  let c := fun i => a i-t
  change scan c b 0 (c 0) n = _
  rw [scan_spec n c b c b 0 (c 0) rfl (by simp) (by simp),sum_neg]
  exact weight_count n a b t

end

section
open Matrix
open scoped Matrix

theorem ordered_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) : Monotone (ordered h) := by
  intro i j hij
  simp only [ordered,Matrix.IsHermitian.eigenvalues,orderIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
  apply h.eigenvalues₀_antitone
  exact Fin.rev_le_rev.mpr hij

theorem ordered_count {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (t : ℝ) :
    {i | ordered h i < t}.ncard = {i | h.eigenvalues i < t}.ncard := by
  exact Set.ncard_preimage_of_injective_subset_range (s := {i | h.eigenvalues i < t}) (orderIndex n).injective
    (by simp [(orderIndex n).surjective.range_eq])

theorem rank_test {n : ℕ} (f : Fin n → ℝ) (hf : Monotone f) (k : Fin n) (t : ℝ) :
    k.val < {i | f i < t}.ncard ↔ f k < t := by
  classical
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred]
  constructor
  · intro hc
    by_contra! h
    have incl : (Finset.univ.filter fun i => f i < t) ⊆ Finset.Iio k := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra! hh
      exact (not_lt_of_ge (h.trans (hf hh))) (Finset.mem_filter.mp hi).2
    have hle := Finset.card_le_card incl
    rw [Fin.card_Iio] at hle
    omega
  · intro hx
    have incl : Finset.Iic k ⊆ Finset.univ.filter fun i => f i < t := by
      intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf (Finset.mem_Iic.mp hi)).trans_lt hx⟩
    have hle := Finset.card_le_card incl
    rw [Fin.card_Iic] at hle
    omega

theorem lower_of_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {v : ℝ}
    (he : Module.End.HasEigenvalue (Matrix.toLin' A) v) : lowerBound A ≤ v := by
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall,Real.dist_eq] at hi
  calc
    lowerBound A ≤ A i i - ∑ j ∈ Finset.univ.erase i, |A i j| := by
      apply Finset.min'_le
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    _ ≤ v := by
      simp only [Real.norm_eq_abs] at hi
      linarith [(abs_le.mp hi).1]

theorem lower_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (k : Fin n) :
    lowerBound A ≤ h.eigenvalues k := by
  have he : Module.End.HasEigenvalue (Matrix.toLin' A) (h.eigenvalues k) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ⇑(h.eigenvectorBasis k))
    constructor
    · exact Module.End.mem_eigenspace_iff.mpr (h.mulVec_eigenvectorBasis k)
    · intro hz
      apply h.eigenvectorBasis.orthonormal.ne_zero k
      ext j
      exact congrFun hz j
  exact lower_of_eigen he

end

section
open Matrix
open scoped Matrix

theorem inv_modes {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hd : IsUnit D.det)
    (s : ℝ) (hs : s ≠ 0) (x : Fin n → ℝ) :
    D *ᵥ x = s • x ↔ D⁻¹ *ᵥ x = s⁻¹ • x := by
  constructor
  · intro h
    calc
      _ = s⁻¹ • (D⁻¹ *ᵥ (s • x)) := by rw [Matrix.mulVec_smul,smul_smul,inv_mul_cancel₀ hs,one_smul]
      _ = _ := by rw [← h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hd,Matrix.one_mulVec]
  · intro h
    calc
      _ = s • (D *ᵥ (s⁻¹ • x)) := by rw [Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hs,one_smul]
      _ = _ := by rw [← h,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hd,Matrix.one_mulVec]

theorem shifted_mode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s v : ℝ) (x : Fin n → ℝ) :
    (A-s • 1) *ᵥ x = (v-s) • x ↔ A *ᵥ x = v • x := by
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_smul,sub_left_inj]

theorem capture {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian) :
    let s := lowerBound A - 1
    IsUnit (A-s • 1).det ∧
    ∀ x : Fin n → ℝ, x ≠ 0 →
      ((∃ v : ℝ, v < 0 ∧ A *ᵥ x = v • x) ↔
       (∃ t : ℝ, (-s)⁻¹ < t ∧ (A-s • 1)⁻¹ *ᵥ x = t • x)) := by
  let s := lowerBound A - 1
  have hl : lowerBound A ≤ 0 := Finset.min'_le _ _ (Finset.mem_insert_self ..)
  have hs : s < 0 := by dsimp [s]; linarith
  have hres : s ∉ spectrum ℝ A := by
    rw [h.spectrum_real_eq_range_eigenvalues]
    rintro ⟨j,hj⟩
    have := lower_eigen h j
    dsimp [s] at hj
    linarith
  have hunit : IsUnit (A - s • 1) := by
    have hu := (spectrum.notMem_iff.mp hres).neg
    simpa [Algebra.algebraMap_eq_smul_one] using hu
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨hd, fun x hx => ⟨?_,?_⟩⟩
  · rintro ⟨v,hv,he⟩
    have hlow : lowerBound A ≤ v := lower_of_eigen (Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩))
    have hp : 0 < v-s := by dsimp [s]; linarith
    refine ⟨(v-s)⁻¹,(inv_lt_inv₀ (neg_pos.mpr hs) hp).mpr (by linarith),?_⟩
    exact (inv_modes _ hd _ hp.ne' _).mp ((shifted_mode A s v x).mpr he)
  · rintro ⟨t,ht,he⟩
    have hp : 0 < t := (inv_pos.mpr (neg_pos.mpr hs)).trans ht
    have hcut : t⁻¹ < -s := by
      have := (inv_lt_inv₀ hp (inv_pos.mpr (neg_pos.mpr hs))).mpr ht
      simpa using this
    refine ⟨s+t⁻¹,by linarith,(shifted_mode A s (s+t⁻¹) x).mp ?_⟩
    rw [add_sub_cancel_left]
    apply (inv_modes _ hd _ (inv_ne_zero hp.ne') _).mpr
    simpa using he

end

section
open Matrix
open scoped Matrix

theorem kernel_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    LinearMap.ker (Matrix.toLin' (A-t • 1)) = Module.End.eigenspace (Matrix.toLin' A) t := by
  ext x
  rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff]
  change (A-t • 1) *ᵥ x = 0 ↔ A *ᵥ x = t • x
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero]

theorem ordered_hits {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian)
    (v : ℝ) (hv : Module.End.HasEigenvalue (Matrix.toLin' A) v) :
    ∃ k, ordered h k = v := by
  have hm : v ∈ spectrum ℝ A := by
    rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (n:=Fin n) (R:=ℝ)) A]
    exact hv.mem_spectrum
  obtain ⟨j,hj⟩ := h.spectrum_real_eq_range_eigenvalues ▸ hm
  exact ⟨(orderIndex n).symm j,by simpa [ordered] using hj⟩

theorem recover {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian) (m : ℕ)
    (hm : ∀ k : Fin n, k.val < m ↔ ordered h k < 0) :
    negativeSpace A = ⨆ k : {i : Fin n // i.val < m}, LinearMap.ker (Matrix.toLin' (A-ordered h k.val • 1)) := by
  unfold negativeSpace
  simp only [kernel_shift]
  apply le_antisymm
  · apply iSup_le
    intro v
    by_cases he : Module.End.eigenspace (Matrix.toLin' A) v.val = ⊥
    · rw [he]; exact bot_le
    obtain ⟨j,hj⟩ := ordered_hits A h v.val he
    let k : {i : Fin n // i.val < m} := ⟨j,(hm j).mpr (hj ▸ v.prop)⟩
    exact hj ▸ le_iSup (fun (k : {i : Fin n // i.val < m}) =>
      Module.End.eigenspace (Matrix.toLin' A) (ordered h k.val)) k
  · apply iSup_le
    intro k
    exact le_iSup (fun (v : {s : ℝ // s < 0}) => Module.End.eigenspace (Matrix.toLin' A) v.val)
      ⟨ordered h k.val,(hm k.val).mp k.prop⟩

theorem indexed (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) (k : Fin n) :
    k.val < countBelow n a b t ↔ ordered (jacobi_hermitian n a b) k < t := by
  rw [count_correct,← ordered_count]
  apply rank_test _ (ordered_mono _)

theorem brackets (n : ℕ) (a b : ℕ → ℝ) (k : Fin n) (hk : k.val < countBelow n a b 0) (m : ℕ) :
    let l := lowerBound (jacobi n a b)
    let r := bisect (countBelow n a b) k.val l 0 m
    r.1 ≤ ordered (jacobi_hermitian n a b) k ∧ ordered (jacobi_hermitian n a b) k ≤ r.2 ∧
      r.2-r.1 = (0-l)/(2:ℝ)^m := by
  exact bisect_spec _ _ _ _ _ (fun t => indexed n a b t k)
    (lower_eigen (jacobi_hermitian n a b) _) ((indexed n a b 0 k).mp hk).le m

end

section
open Matrix
open scoped Matrix

def extend {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then x ⟨i,h⟩ else 0

theorem pick {n : ℕ} (f : ℕ → ℝ) (k : ℕ) :
    (∑ j : Fin n, if j.val=k then f j else 0) = if k < n then f k else 0 := by
  by_cases h : k < n
  · let i : Fin n := ⟨k,h⟩
    have ht (j : Fin n) : j.val=k ↔ j=i := by exact @Fin.ext_iff n j i |>.symm
    simp [ht,h,i]
  · have hn (j : Fin n) : j.val ≠ k := by have := j.isLt; omega
    simp [hn,h]

theorem row_apply {n : ℕ} (a b : ℕ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (jacobi n a b *ᵥ x) i = a i * x i + b i * extend x (i.val+1) +
      (if 0 < i.val then b (i.val-1) * extend x (i.val-1) else 0) := by
  have formula (j : Fin n) :
      jacobi n a b i j * x j =
        (if j.val=i.val then a i * extend x j else 0) +
        (if j.val=i.val+1 then b i * extend x j else 0) +
        (if 0 < i.val then (if j.val=i.val-1 then b j * extend x j else 0) else 0) := by
    simp only [jacobi,Matrix.of_apply,extend,dif_pos j.isLt,Fin.eta,Fin.ext_iff]
    split_ifs <;> (try simp only [zero_mul,add_zero,zero_add]) <;> first | rfl | omega
  change ∑ j, jacobi n a b i j * x j = _
  simp_rw [formula,Finset.sum_add_distrib]
  rw [pick (fun j => a i * extend x j),pick (fun j => b i * extend x j)]
  by_cases h : 0 < i.val
  · simp only [if_pos h]
    rw [pick (fun j => b j * extend x j)]
    have hl : i.val-1 < n := by have := i.isLt; omega
    by_cases hn : i.val+1 < n <;> simp [extend,hl,hn]
  · by_cases hn : i.val+1 < n <;> simp [extend,h,hn]

theorem vector_formula {n : ℕ} (a b : ℕ → ℝ) (hb : ∀ i, i+1 < n → b i ≠ 0)
    (v : ℝ) (x : Fin n → ℝ) (he : jacobi n a b *ᵥ x = v • x) :
    ∀ j : Fin n, x j = extend x 0 * seed a b v j := by
  have row (i : ℕ) (hi : i < n) : a i*extend x i + b i*extend x (i+1) +
      (if 0 < i then b (i-1)*extend x (i-1) else 0) = v*extend x i := by
    have eq := congrFun he (⟨i,hi⟩ : Fin n)
    rw [row_apply] at eq
    simpa [extend,hi] using eq
  let rec all : ∀ (k : ℕ), k < n → extend x k = extend x 0 * seed a b v k
    | 0, _ => by simp [seed]
    | 1, h => by
      have eq := row 0 (by omega)
      simp only [zero_add,lt_irrefl,if_false,add_zero] at eq
      rw [seed,← mul_div_assoc]
      apply (eq_div_iff (hb 0 h)).mpr
      linarith
    | k+2, h => by
      have eq := row (k+1) (by omega)
      simp only [Nat.zero_lt_succ,if_true,Nat.add_sub_cancel] at eq
      have h₀ := all k (by omega)
      have h₁ := all (k+1) (by omega)
      rw [seed,← mul_div_assoc]
      apply (eq_div_iff (hb (k+1) h)).mpr
      rw [h₀,h₁] at eq
      linarith
  intro j; simpa [extend,j.isLt] using all j.val j.isLt

end

section
open Matrix
open scoped Matrix

theorem mode_line (n : ℕ) (a b : ℕ → ℝ) (hb : ∀ i, i+1 < n → b i ≠ 0) (v : ℝ)
    (hv : Module.End.HasEigenvalue (Matrix.toLin' (jacobi n a b)) v) :
    Module.End.eigenspace (Matrix.toLin' (jacobi n a b)) v =
      ℝ ∙ (fun j : Fin n => seed a b v j) := by
  let A := jacobi n a b
  let y : Fin n → ℝ := fun j => seed a b v j
  have proportional (x : Fin n → ℝ) (hx : x ∈ Module.End.eigenspace (Matrix.toLin' A) v) :
      x = extend x 0 • y := by
    funext j
    exact vector_formula a b hb v x (Module.End.mem_eigenspace_iff.mp hx) j
  apply le_antisymm
  · intro x hx
    exact Submodule.mem_span_singleton.mpr ⟨extend x 0,(proportional x hx).symm⟩
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    obtain ⟨x,hx,hne⟩ := hv.exists_hasEigenvector
    have eq := proportional x hx
    have h0 : extend x 0 ≠ 0 := by
      intro hz; rw [hz,zero_smul] at eq; exact hne eq
    have hy : y = (extend x 0)⁻¹ • x := by
      calc
        _ = (extend x 0)⁻¹ • (extend x 0 • y) := by rw [smul_smul,inv_mul_cancel₀ h0,one_smul]
        _ = _ := congrArg ((extend x 0)⁻¹ • ·) eq.symm
    change y ∈ _
    rw [hy]; exact Submodule.smul_mem _ _ hx

end

end OMA.S_mo_81172

open OMA.S_mo_81172 Matrix QuadraticMap QuadraticForm
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_81172.main := by
  constructor
  · intro n A h
    obtain ⟨hd,hm⟩ := capture A h
    exact ⟨hd,hm,spectral_inertia A h⟩
  · intro n a b
    exact ⟨jacobi_hermitian n a b,count_correct n a b,indexed n a b 0,brackets n a b,
      recover _ _ _ (indexed n a b 0),mode_line n a b⟩
