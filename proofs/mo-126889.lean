import OMAStatements.S_mo_126889
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Kronecker

/- Crux. For every F : GaloisField, every m n : Nat with 0 < m and 0 < n,
every g : F.G, and every A B : GLMat F (Fin m × Fin n), suppose that for
every v : NZVec F (Fin m) and w : NZVec F (Fin n) there is a nonzero scalar
s : F.El such that, for every p : Fin m × Fin n,
  finSumProd F (fun q => F.mul (B.mat p q) (F.act g (kronVec F v.val w.val q)))
    = F.mul s (finSumProd F (fun q =>
        F.mul (A.mat p q) (F.act g (kronVec F v.val w.val q)))).
Then there is a nonzero t : F.El such that for all p q : Fin m × Fin n,
  B.mat p q = F.mul t (A.mat p q).
The coordinate vectors and sums of two coordinate vectors sharing one index
are fixed by the entrywise action. After applying A.inv, they force the same
scalar in every column.
-/

namespace OMA.Mo126889

open OMA.S_mo_126889
open scoped BigOperators Matrix Kronecker

noncomputable section

private local instance fieldOfGaloisField (F : GaloisField) : Field F.El := by
  classical
  letI : Add F.El := ⟨F.add⟩
  letI : Mul F.El := ⟨F.mul⟩
  letI : Neg F.El := ⟨F.neg⟩
  letI : Zero F.El := ⟨F.zero⟩
  letI : One F.El := ⟨F.one⟩
  -- The Mathlib field instance requires the inverse of zero to be zero.
  letI : Inv F.El := ⟨fun a => if a = F.zero then F.zero else F.inv a⟩
  exact Field.ofMinimalAxioms F.El F.add_assoc F.zero_add F.add_left_neg
    F.mul_assoc F.mul_comm F.one_mul (fun a ha => by
      change F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
      split
      · rename_i h
        exact (ha h).elim
      · exact F.mul_inv_cancel ha) (by
      change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
      split
      · rfl
      · contradiction) F.left_distrib ⟨F.zero, F.one, F.zero_ne_one⟩

variable (F : GaloisField)

private theorem finSum_eq {n : ℕ} (f : Fin n → F.El) : finSum F f = ∑ i, f i := by
  induction n with
  | zero =>
    change (0 : F.El) = ∑ i, f i
    simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change finSum F (fun i => f i.castSucc) + f (Fin.last n) = _
    rw [ih]

private theorem finSumProd_eq {m n : ℕ} (f : Fin m × Fin n → F.El) :
    finSumProd F f = ∑ p, f p := by
  rw [Fintype.sum_prod_type, finSumProd, finSum_eq]
  exact Finset.sum_congr rfl (fun i _ => finSum_eq F (fun j => f (i, j)))

private class StandardIndex (I : Type) [Fintype I] [DecidableEq I] [i : FinIdx I] : Prop where
  decEq_eq : i.decEq = (inferInstance : DecidableEq I)
  sum_eq : ∀ (F : GaloisField) (f : I → F.El), FinIdx.sum F f = ∑ i, f i

private instance {n : ℕ} : StandardIndex (Fin n) :=
  ⟨rfl, fun F f => finSum_eq F f⟩

private instance {m n : ℕ} : StandardIndex (Fin m × Fin n) :=
  ⟨rfl, fun F f => finSumProd_eq F f⟩

private abbrev matrix {I : Type} (A : Mat F I) : Matrix I I F.El := A

private theorem matMul_eq {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] (A B : Mat F I) :
    matMul F A B = matrix F A * matrix F B := by
  ext i j
  exact StandardIndex.sum_eq F (fun k => A i k * B k j)

private theorem matId_eq {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] : matId F I = (1 : Matrix I I F.El) := by
  ext i j
  rw [Matrix.one_apply]
  unfold matId
  rw [StandardIndex.decEq_eq (I := I)]
  rfl

private theorem gl_inv_mul {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] (A : GLMat F I) :
    matrix F A.inv * matrix F A.mat = 1 := by
  rw [← matMul_eq F A.inv A.mat, A.inv_mul]
  exact matId_eq F

private def galHom (g : F.G) : F.El →+* F.El where
  toFun := F.act g
  map_one' := F.act_one_el g
  map_mul' := F.act_mul_el g
  map_zero' := F.act_zero g
  map_add' := F.act_add g

private abbrev galVec {I : Type} (g : F.G) (v : I → F.El) : I → F.El :=
  fun i => galHom F g (v i)

private abbrev linearAction {I : Type} [Fintype I] (A : Matrix I I F.El)
    (g : F.G) (v : I → F.El) : I → F.El :=
  A *ᵥ galVec F g v

private abbrev basis {I : Type} [DecidableEq I] (i : I) : I → F.El :=
  Pi.single i 1

private def basisNZ {I : Type} [DecidableEq I] (i : I) : NZVec F I :=
  ⟨basis F i, ⟨i, by
    change basis F i i ≠ (0 : F.El)
    simp [basis]⟩⟩

private def basisPairNZ {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) : NZVec F I :=
  ⟨basis F i + basis F j, ⟨i, by
    change (basis F i + basis F j) i ≠ (0 : F.El)
    simp [basis, hij]⟩⟩

private theorem gal_basis {I : Type} [DecidableEq I] (g : F.G) (i : I) :
    galVec F g (basis F i) = basis F i := by
  funext k
  change galHom F g (basis F i k) = basis F i k
  by_cases h : k = i <;> simp [basis, h]

private theorem gal_add {I : Type} (g : F.G) (v w : I → F.El) :
    galVec F g (v + w) = galVec F g v + galVec F g w := by
  funext i
  exact map_add (galHom F g) _ _

private theorem kron_basis {m n : ℕ} (i : Fin m) (j : Fin n) :
    kronVec F (basis F i) (basis F j) = basis F (i, j) := by
  funext ⟨a, b⟩
  change basis F i a * basis F j b = basis F (i, j) (a, b)
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [basis, ha, hb]

private theorem kron_add_left {m n : ℕ} (v v' : Fin m → F.El) (w : Fin n → F.El) :
    kronVec F (v + v') w = kronVec F v w + kronVec F v' w := by
  funext p
  exact add_mul (v p.1) (v' p.1) (w p.2)

private theorem kron_add_right {m n : ℕ} (v : Fin m → F.El) (w w' : Fin n → F.El) :
    kronVec F v (w + w') = kronVec F v w + kronVec F v w' := by
  funext p
  exact mul_add (v p.1) (w p.2) (w' p.2)

private theorem scalar_on_segre {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A B : GLMat F (Fin m × Fin n)) (g : F.G)
    (h : ∀ (v : NZVec F (Fin m)) (w : NZVec F (Fin n)),
      ∃ s : F.El, s ≠ 0 ∧
        linearAction F B.mat g (kronVec F v.val w.val) =
          s • linearAction F A.mat g (kronVec F v.val w.val)) :
    PGLRel F A B := by
  let I := Fin m × Fin n
  let a : Matrix I I F.El := A.mat
  let b : Matrix I I F.El := B.mat
  let ainv : Matrix I I F.El := A.inv
  let d : Matrix I I F.El := ainv * b
  have cancel (z : I → F.El) {s : F.El} (hz : b *ᵥ z = s • (a *ᵥ z)) :
      d *ᵥ z = s • z := by
    have ha : ainv * a = 1 := gl_inv_mul F A
    change (ainv * b) *ᵥ z = _
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ha, Matrix.one_mulVec]
  have single (p : I) :
      ∃ s : F.El, s ≠ 0 ∧ b *ᵥ basis F p = s • (a *ᵥ basis F p) := by
    rcases p with ⟨i, j⟩
    obtain ⟨s, hs, he⟩ := h (basisNZ F i) (basisNZ F j)
    change b *ᵥ galVec F g (kronVec F (basis F i) (basis F j)) =
      s • (a *ᵥ galVec F g (kronVec F (basis F i) (basis F j))) at he
    rw [kron_basis, gal_basis] at he
    exact ⟨s, hs, he⟩
  choose s hs0 hs using single
  have diagonal (p : I) : d *ᵥ basis F p = s p • basis F p := cancel _ (hs p)
  have equal_of_pair {p q : I} (hpq : p ≠ q) {t : F.El}
      (ht : b *ᵥ (basis F p + basis F q) = t • (a *ᵥ (basis F p + basis F q))) :
      s p = s q := by
    have he := cancel _ ht
    rw [Matrix.mulVec_add, diagonal p, diagonal q] at he
    have hp := congrFun he p
    have hq := congrFun he q
    simp [basis, hpq, Ne.symm hpq, smul_eq_mul] at hp hq
    exact hp.trans hq.symm
  have column (i k : Fin m) (j : Fin n) : s (i, j) = s (k, j) := by
    by_cases hik : i = k
    · subst k
      rfl
    obtain ⟨t, _, ht⟩ := h (basisPairNZ F hik) (basisNZ F j)
    change b *ᵥ galVec F g (kronVec F (basis F i + basis F k) (basis F j)) =
      t • (a *ᵥ galVec F g (kronVec F (basis F i + basis F k) (basis F j))) at ht
    rw [kron_add_left, kron_basis, kron_basis, gal_add, gal_basis, gal_basis] at ht
    exact equal_of_pair (fun h => hik (congrArg Prod.fst h)) ht
  have row (i : Fin m) (j l : Fin n) : s (i, j) = s (i, l) := by
    by_cases hjl : j = l
    · subst l
      rfl
    obtain ⟨t, _, ht⟩ := h (basisNZ F i) (basisPairNZ F hjl)
    change b *ᵥ galVec F g (kronVec F (basis F i) (basis F j + basis F l)) =
      t • (a *ᵥ galVec F g (kronVec F (basis F i) (basis F j + basis F l))) at ht
    rw [kron_add_right, kron_basis, kron_basis, gal_add, gal_basis, gal_basis] at ht
    exact equal_of_pair (fun h => hjl (congrArg Prod.snd h)) ht
  let i0 : Fin m := ⟨0, hm⟩
  let j0 : Fin n := ⟨0, hn⟩
  refine ⟨s (i0, j0), hs0 (i0, j0), ?_⟩
  funext p q
  have hq : s q = s (i0, j0) := (column q.1 i0 q.2).trans (row i0 q.2 j0)
  have he := hs q
  rw [hq] at he
  have hp := congrFun he p
  change b p q = s (i0, j0) * a p q
  simpa only [basis, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply,
    Pi.smul_apply, smul_eq_mul] using hp

private abbrev projMk {I : Type} (v : NZVec F I) : ProjSpace F I :=
  Quot.mk (ProjRel F I) v

private def projSetoid (I : Type) : Setoid (NZVec F I) where
  r := ProjRel F I
  iseqv := by
    constructor
    · intro v
      exact ⟨1, one_ne_zero, fun i => (one_mul (v.val i)).symm⟩
    · intro v w h
      obtain ⟨s, hs, he⟩ := h
      refine ⟨s⁻¹, inv_ne_zero hs, fun i => ?_⟩
      change v.val i = s⁻¹ * w.val i
      have hi : w.val i = s * v.val i := he i
      rw [hi, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    · intro u v w huv hvw
      obtain ⟨s, hs, he⟩ := huv
      obtain ⟨t, ht, hf⟩ := hvw
      refine ⟨t * s, mul_ne_zero ht hs, fun i => ?_⟩
      change w.val i = (t * s) * u.val i
      have hi : v.val i = s * u.val i := he i
      have hj : w.val i = t * v.val i := hf i
      rw [hj, hi, mul_assoc]

private theorem proj_exact {I : Type} {v w : NZVec F I}
    (h : projMk F v = projMk F w) : ProjRel F I v w :=
  (Quotient.eq (r := projSetoid F I)).mp h

private theorem gal_smul {I : Type} (g : F.G) (s : F.El) (v : I → F.El) :
    galVec F g (s • v) = galHom F g s • galVec F g v := by
  funext i
  exact map_mul (galHom F g) s (v i)

private theorem gal_vec_one {I : Type} (v : I → F.El) : galVec F F.gOne v = v :=
  funext (fun i => F.act_one (v i))

private theorem gal_mat_one {I : Type} (A : Matrix I I F.El) :
    A.map (galHom F F.gOne) = A :=
  Matrix.ext (fun i j => F.act_one (A i j))

private theorem gal_mulVec {I : Type} [Fintype I] (g : F.G) (A : Matrix I I F.El)
    (v : I → F.El) :
    galVec F g (A *ᵥ v) = A.map (galHom F g) *ᵥ galVec F g v := by
  funext i
  change galHom F g (∑ j, A i j * v j) = ∑ j, galHom F g (A i j) * galHom F g (v j)
  simp only [map_sum, map_mul]

private theorem linear_mul {I : Type} [Fintype I] (A B : Matrix I I F.El)
    (g h : F.G) (v : I → F.El) :
    linearAction F (A * B.map (galHom F g)) (F.gMul g h) v =
      linearAction F A g (linearAction F B h v) := by
  have hv : galVec F (F.gMul g h) v = galVec F g (galVec F h v) :=
    funext (fun i => F.act_mul g h (v i))
  change (A * B.map (galHom F g)) *ᵥ galVec F (F.gMul g h) v =
    A *ᵥ galVec F g (B *ᵥ galVec F h v)
  rw [hv, gal_mulVec, Matrix.mulVec_mulVec]

private theorem smulMat_eq {I : Type} (s : F.El) (A : Mat F I) :
    matrix F (smulMat F s A) = s • matrix F A := rfl

private theorem galActMat_eq {I : Type} (g : F.G) (A : Mat F I) :
    matrix F (galActMat F g A) = (matrix F A).map (galHom F g) := rfl

private def linearNZ {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] (A : GLMat F I) (g : F.G) (v : NZVec F I) : NZVec F I where
  val := linearAction F A.mat g v.val
  nonzero := by
    classical
    by_contra h
    have hz : linearAction F A.mat g v.val = 0 := by
      funext i
      exact not_ne_iff.mp (fun hi => h ⟨i, hi⟩)
    have hine : matrix F A.inv *ᵥ (matrix F A.mat *ᵥ galVec F g v.val) = 0 := by
      change matrix F A.inv *ᵥ linearAction F A.mat g v.val = 0
      rw [hz, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, gl_inv_mul F A, Matrix.one_mulVec] at hine
    obtain ⟨i, hi⟩ := v.nonzero
    apply hi
    apply (galHom F g).injective
    have hzero : galHom F g (v.val i) = 0 := congrFun hine i
    change galHom F g (v.val i) = galHom F g (0 : F.El)
    rw [map_zero]
    exact hzero

private theorem linear_rel {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] (A : GLMat F I) (g : F.G) {v w : NZVec F I}
    (h : ProjRel F I v w) : ProjRel F I (linearNZ F A g v) (linearNZ F A g w) := by
  obtain ⟨s, hs, he⟩ := h
  have hscalar : galHom F g s ≠ (0 : F.El) := by
    intro hzero
    apply hs
    apply (galHom F g).injective
    change galHom F g s = galHom F g (0 : F.El)
    rw [map_zero]
    exact hzero
  refine ⟨galHom F g s, hscalar, ?_⟩
  have hw : w.val = s • v.val := funext he
  have hlin : linearAction F A.mat g w.val = galHom F g s • linearAction F A.mat g v.val := by
    change matrix F A.mat *ᵥ galVec F g w.val = _
    rw [hw, gal_smul, Matrix.mulVec_smul]
  exact congrFun hlin

private def projAction {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] (c : PGLCocycle F I) (g : F.G) : ProjSpace F I → ProjSpace F I :=
  Quot.lift (fun v => projMk F (linearNZ F (c.val g) g v))
    (fun _ _ h => Quot.sound (linear_rel F (c.val g) g h))

private theorem cocycle_matrix {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] (c : PGLCocycle F I) (g h : F.G) :
    ∃ s : F.El, s ≠ 0 ∧ matrix F (c.val (F.gMul g h)).mat =
      s • (matrix F (c.val g).mat * (matrix F (c.val h).mat).map (galHom F g)) := by
  obtain ⟨s, hs, he⟩ := c.cocycle g h
  refine ⟨s, hs, ?_⟩
  rw [← galActMat_eq, ← matMul_eq F (c.val g).mat (galActMat F g (c.val h).mat),
    ← smulMat_eq]
  exact congrArg (matrix F) he

private theorem projAction_one {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] (c : PGLCocycle F I) (x : ProjSpace F I) :
    projAction F c F.gOne x = x := by
  refine Quot.inductionOn x (fun v => ?_)
  obtain ⟨s, hs, he⟩ := cocycle_matrix F c F.gOne F.gOne
  rw [F.gOne_mul, gal_mat_one] at he
  let A := matrix F (c.val F.gOne).mat
  let B := matrix F (c.val F.gOne).inv
  have hInv : B * A = 1 := gl_inv_mul F (c.val F.gOne)
  have hnorm : (1 : Matrix I I F.El) = s • A := calc
    1 = B * A := hInv.symm
    _ = B * (s • (A * A)) := congrArg (fun M : Matrix I I F.El => B * M) he
    _ = s • A := by rw [Matrix.mul_smul, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  change projMk F (linearNZ F (c.val F.gOne) F.gOne v) = projMk F v
  refine Quot.sound ⟨s, hs, ?_⟩
  have hv := congrArg (fun M : Matrix I I F.El => M *ᵥ v.val) hnorm
  rw [Matrix.one_mulVec, Matrix.smul_mulVec] at hv
  intro i
  change v.val i = s * (A *ᵥ galVec F F.gOne v.val) i
  rw [gal_vec_one]
  exact congrFun hv i

private theorem projAction_mul {I : Type} [Fintype I] [DecidableEq I] [FinIdx I]
    [StandardIndex I] (c : PGLCocycle F I) (g h : F.G) (x : ProjSpace F I) :
    projAction F c (F.gMul g h) x = projAction F c g (projAction F c h x) := by
  refine Quot.inductionOn x (fun v => ?_)
  obtain ⟨s, hs, he⟩ := cocycle_matrix F c g h
  change projMk F (linearNZ F (c.val (F.gMul g h)) (F.gMul g h) v) =
    projMk F (linearNZ F (c.val g) g (linearNZ F (c.val h) h v))
  symm
  refine Quot.sound ⟨s, hs, ?_⟩
  intro i
  have hv :
      linearAction F (c.val (F.gMul g h)).mat (F.gMul g h) v.val =
        s • linearAction F (c.val g).mat g (linearAction F (c.val h).mat h v.val) := by
    change (matrix F (c.val (F.gMul g h)).mat *ᵥ galVec F (F.gMul g h) v.val) = _
    rw [he, Matrix.smul_mulVec]
    exact congrArg (fun w : I → F.El => s • w)
      (linear_mul F (matrix F (c.val g).mat) (matrix F (c.val h).mat) g h v.val)
  exact congrFun hv i

private theorem kronMat_eq {m n : ℕ} (A : Mat F (Fin m)) (B : Mat F (Fin n)) :
    matrix F (kronMat F A B) = matrix F A ⊗ₖ matrix F B := rfl

private theorem kron_matMul {m n : ℕ} (A C : Mat F (Fin m)) (B D : Mat F (Fin n)) :
    kronMat F (matMul F A C) (matMul F B D) =
      matMul F (kronMat F A B) (kronMat F C D) := by
  change matrix F (kronMat F (matMul F A C) (matMul F B D)) =
    matrix F (matMul F (kronMat F A B) (kronMat F C D))
  rw [kronMat_eq, matMul_eq F A C, matMul_eq F B D,
    matMul_eq F (kronMat F A B) (kronMat F C D),
    kronMat_eq, kronMat_eq, Matrix.mul_kronecker_mul]

private theorem kron_matId {m n : ℕ} :
    kronMat F (matId F (Fin m)) (matId F (Fin n)) = matId F (Fin m × Fin n) := by
  change matrix F (kronMat F (matId F (Fin m)) (matId F (Fin n))) =
    matrix F (matId F (Fin m × Fin n))
  rw [kronMat_eq, matId_eq F (I := Fin m), matId_eq F (I := Fin n),
    matId_eq F (I := Fin m × Fin n), Matrix.one_kronecker_one]

private theorem kron_gal {m n : ℕ} (g : F.G) (A : Mat F (Fin m)) (B : Mat F (Fin n)) :
    kronMat F (galActMat F g A) (galActMat F g B) = galActMat F g (kronMat F A B) := by
  funext p q
  exact (F.act_mul_el g (A p.1 q.1) (B p.2 q.2)).symm

private theorem kron_smul {m n : ℕ} (s t : F.El) (A : Mat F (Fin m)) (B : Mat F (Fin n)) :
    kronMat F (smulMat F s A) (smulMat F t B) = smulMat F (s * t) (kronMat F A B) := by
  funext p q
  change (s * A p.1 q.1) * (t * B p.2 q.2) = (s * t) * (A p.1 q.1 * B p.2 q.2)
  ac_rfl

private def kronGL {m n : ℕ} (A : GLMat F (Fin m)) (B : GLMat F (Fin n)) :
    GLMat F (Fin m × Fin n) where
  mat := kronMat F A.mat B.mat
  inv := kronMat F A.inv B.inv
  mul_inv := by rw [← kron_matMul, A.mul_inv, B.mul_inv, kron_matId]
  inv_mul := by rw [← kron_matMul, A.inv_mul, B.inv_mul, kron_matId]

private def kronCocycle {m n : ℕ} (c : PGLCocycle F (Fin m)) (d : PGLCocycle F (Fin n)) :
    PGLCocycle F (Fin m × Fin n) where
  val g := kronGL F (c.val g) (d.val g)
  cocycle g h := by
    obtain ⟨s, hs, hc⟩ := c.cocycle g h
    obtain ⟨t, ht, hd⟩ := d.cocycle g h
    refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
    change kronMat F (c.val (F.gMul g h)).mat (d.val (F.gMul g h)).mat =
      smulMat F (s * t) (matMul F (kronMat F (c.val g).mat (d.val g).mat)
        (galActMat F g (kronMat F (c.val h).mat (d.val h).mat)))
    rw [hc, hd, kron_smul, kron_matMul, kron_gal]

private theorem kron_cohomologous {m n : ℕ} {c c' : PGLCocycle F (Fin m)}
    {d d' : PGLCocycle F (Fin n)} (hc : Cohomologous F c c') (hd : Cohomologous F d d') :
    Cohomologous F (kronCocycle F c d) (kronCocycle F c' d') := by
  obtain ⟨A, hA⟩ := hc
  obtain ⟨B, hB⟩ := hd
  refine ⟨kronGL F A B, fun g => ?_⟩
  obtain ⟨s, hs, he⟩ := hA g
  obtain ⟨t, ht, hf⟩ := hB g
  refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
  change kronMat F (c'.val g).mat (d'.val g).mat =
    smulMat F (s * t)
      (matMul F (matMul F (kronMat F A.mat B.mat) (kronMat F (c.val g).mat (d.val g).mat))
        (galActMat F g (kronMat F A.inv B.inv)))
  rw [he, hf, kron_smul, kron_matMul, kron_matMul, kron_gal]

private theorem kron_mulVec {m n : ℕ} (A : Mat F (Fin m)) (B : Mat F (Fin n))
    (v : Fin m → F.El) (w : Fin n → F.El) :
    matrix F (kronMat F A B) *ᵥ kronVec F v w =
      kronVec F (matrix F A *ᵥ v) (matrix F B *ᵥ w) := by
  funext p
  change (∑ q : Fin m × Fin n, (A p.1 q.1 * B p.2 q.2) * (v q.1 * w q.2)) =
    (∑ i, A p.1 i * v i) * (∑ j, B p.2 j * w j)
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ac_rfl

private theorem kron_linearAction {m n : ℕ} (A : Mat F (Fin m)) (B : Mat F (Fin n))
    (g : F.G) (v : Fin m → F.El) (w : Fin n → F.El) :
    linearAction F (kronMat F A B) g (kronVec F v w) =
      kronVec F (linearAction F A g v) (linearAction F B g w) := by
  have h : galVec F g (kronVec F v w) = kronVec F (galVec F g v) (galVec F g w) :=
    funext (fun p => map_mul (galHom F g) (v p.1) (w p.2))
  change matrix F (kronMat F A B) *ᵥ galVec F g (kronVec F v w) = _
  rw [h, kron_mulVec]

private def kronNZ {m n : ℕ} (v : NZVec F (Fin m)) (w : NZVec F (Fin n)) :
    NZVec F (Fin m × Fin n) where
  val := kronVec F v.val w.val
  nonzero := by
    obtain ⟨i, hi⟩ := v.nonzero
    obtain ⟨j, hj⟩ := w.nonzero
    exact ⟨(i, j), mul_ne_zero hi hj⟩

private theorem kron_rel {m n : ℕ} {v v' : NZVec F (Fin m)} {w w' : NZVec F (Fin n)}
    (hv : ProjRel F (Fin m) v v') (hw : ProjRel F (Fin n) w w') :
    ProjRel F (Fin m × Fin n) (kronNZ F v w) (kronNZ F v' w') := by
  obtain ⟨s, hs, he⟩ := hv
  obtain ⟨t, ht, hf⟩ := hw
  refine ⟨s * t, mul_ne_zero hs ht, fun p => ?_⟩
  change v'.val p.1 * w'.val p.2 = (s * t) * (v.val p.1 * w.val p.2)
  have hi : v'.val p.1 = s * v.val p.1 := he p.1
  have hj : w'.val p.2 = t * w.val p.2 := hf p.2
  rw [hi, hj]
  ac_rfl

private def segre {m n : ℕ} (x : ProjSpace F (Fin m)) (y : ProjSpace F (Fin n)) :
    ProjSpace F (Fin m × Fin n) :=
  Quot.liftOn₂ x y (fun v w => projMk F (kronNZ F v w))
    (fun v _ _ h => Quot.sound (kron_rel F ((projSetoid F _).refl v) h))
    (fun _ _ w h => Quot.sound (kron_rel F h ((projSetoid F _).refl w)))

private theorem kron_rel_factors {m n : ℕ}
    {v v' : NZVec F (Fin m)} {w w' : NZVec F (Fin n)}
    (h : ProjRel F (Fin m × Fin n) (kronNZ F v w) (kronNZ F v' w')) :
    ProjRel F (Fin m) v v' ∧ ProjRel F (Fin n) w w' := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨i, hi⟩ := v.nonzero
  obtain ⟨j, hj⟩ := w.nonzero
  have hentry (a : Fin m) (b : Fin n) :
      v'.val a * w'.val b = s * (v.val a * w.val b) := he (a, b)
  have hp : v'.val i * w'.val j ≠ (0 : F.El) :=
    (hentry i j).symm ▸ mul_ne_zero hs (mul_ne_zero hi hj)
  have hi' : v'.val i ≠ (0 : F.El) := fun hzero => hp (by rw [hzero, zero_mul])
  have hj' : w'.val j ≠ (0 : F.El) := fun hzero => hp (by rw [hzero, mul_zero])
  constructor
  · refine ⟨s * w.val j * (w'.val j)⁻¹, mul_ne_zero (mul_ne_zero hs hj) (inv_ne_zero hj'), ?_⟩
    intro a
    change v'.val a = (s * w.val j * (w'.val j)⁻¹) * v.val a
    calc
      v'.val a = (v'.val a * w'.val j) * (w'.val j)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hj', mul_one]
      _ = _ := by rw [hentry]; ac_rfl
  · refine ⟨s * v.val i * (v'.val i)⁻¹, mul_ne_zero (mul_ne_zero hs hi) (inv_ne_zero hi'), ?_⟩
    intro b
    change w'.val b = (s * v.val i * (v'.val i)⁻¹) * w.val b
    calc
      w'.val b = (v'.val i * w'.val b) * (v'.val i)⁻¹ := by
        rw [mul_comm (v'.val i), mul_assoc, mul_inv_cancel₀ hi', mul_one]
      _ = _ := by rw [hentry]; ac_rfl

private theorem segre_injective {m n : ℕ} (x : ProjSpace F (Fin m)) (y : ProjSpace F (Fin n))
    (x' : ProjSpace F (Fin m)) (y' : ProjSpace F (Fin n)) :
    segre F x y = segre F x' y' → x = x' ∧ y = y' := by
  refine Quot.inductionOn x (fun v => Quot.inductionOn y (fun w =>
    Quot.inductionOn x' (fun v' => Quot.inductionOn y' (fun w' => ?_))))
  intro h
  change projMk F (kronNZ F v w) = projMk F (kronNZ F v' w') at h
  obtain ⟨hv, hw⟩ := kron_rel_factors F (proj_exact F h)
  exact ⟨Quot.sound hv, Quot.sound hw⟩

private theorem segre_image {m n : ℕ} (p : ProjSpace F (Fin m × Fin n)) :
    (∃ x y, segre F x y = p) ↔ IsSegreLocus F p := by
  constructor
  · rintro ⟨x, y, rfl⟩
    refine Quot.inductionOn x (fun v => Quot.inductionOn y (fun w => ?_))
    refine ⟨kronNZ F v w, rfl, fun i k j l => ?_⟩
    change (v.val i * w.val j) * (v.val k * w.val l) =
      (v.val i * w.val l) * (v.val k * w.val j)
    ac_rfl
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨⟨i0, j0⟩, hp⟩ := z.nonzero
    let pivot := z.val (i0, j0)
    let v : NZVec F (Fin m) := ⟨fun i => z.val (i, j0), ⟨i0, hp⟩⟩
    let w : NZVec F (Fin n) := ⟨fun j => z.val (i0, j) * pivot⁻¹,
      ⟨j0, mul_ne_zero hp (inv_ne_zero hp)⟩⟩
    refine ⟨projMk F v, projMk F w, ?_⟩
    change projMk F (kronNZ F v w) = projMk F z
    refine Quot.sound ⟨1, one_ne_zero, ?_⟩
    rintro ⟨i, j⟩
    have hminor : z.val (i, j) * pivot = z.val (i, j0) * z.val (i0, j) := hz i i0 j j0
    change z.val (i, j) = 1 * (z.val (i, j0) * (z.val (i0, j) * pivot⁻¹))
    rw [one_mul, ← mul_assoc, ← hminor, mul_assoc, mul_inv_cancel₀ hp, mul_one]

private theorem segre_spans {m n : ℕ} (L : Fin m × Fin n → F.El)
    (h : ∀ (v : Fin m → F.El) (w : Fin n → F.El),
      finSumProd F (fun p => F.mul (L p) (kronVec F v w p)) = F.zero)
    (p : Fin m × Fin n) : L p = F.zero := by
  obtain ⟨i, j⟩ := p
  have hp := h (basis F i) (basis F j)
  rw [finSumProd_eq, kron_basis] at hp
  change (∑ q, L q * basis F (i, j) q) = (0 : F.El) at hp
  change L (i, j) = (0 : F.El)
  simpa [basis, Pi.single_apply, mul_ite] using hp

private theorem kron_leftIdeal {m n : ℕ} (v : NZVec F (Fin m)) (w : NZVec F (Fin n))
    (X : Mat F (Fin m)) (Y : Mat F (Fin n))
    (hX : LeftIdealOfVec F v X) (hY : LeftIdealOfVec F w Y) :
    ∃ u : Fin m × Fin n → F.El,
      ∀ p q, kronMat F X Y p q = F.mul (u p) (kronVec F v.val w.val q) := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  refine ⟨kronVec F a b, fun p q => ?_⟩
  have hX' : X p.1 q.1 = a p.1 * v.val q.1 := ha p.1 q.1
  have hY' : Y p.2 q.2 = b p.2 * w.val q.2 := hb p.2 q.2
  change X p.1 q.1 * Y p.2 q.2 = (a p.1 * b p.2) * (v.val q.1 * w.val q.2)
  rw [hX', hY']
  ac_rfl

private theorem segre_equivariant {m n : ℕ} (c : PGLCocycle F (Fin m))
    (d : PGLCocycle F (Fin n)) (g : F.G) (x : ProjSpace F (Fin m))
    (y : ProjSpace F (Fin n)) :
    segre F (projAction F c g x) (projAction F d g y) =
      projAction F (kronCocycle F c d) g (segre F x y) := by
  refine Quot.inductionOn x (fun v => Quot.inductionOn y (fun w => ?_))
  change projMk F (kronNZ F (linearNZ F (c.val g) g v) (linearNZ F (d.val g) g w)) =
    projMk F (linearNZ F ((kronCocycle F c d).val g) g (kronNZ F v w))
  refine Quot.sound ⟨1, one_ne_zero, fun p => ?_⟩
  change linearAction F (kronMat F (c.val g).mat (d.val g).mat) g (kronVec F v.val w.val) p =
    1 * kronVec F (linearAction F (c.val g).mat g v.val)
      (linearAction F (d.val g).mat g w.val) p
  rw [one_mul, kron_linearAction]

private theorem segre_action_unique {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (c : PGLCocycle F (Fin m)) (d : PGLCocycle F (Fin n))
    (e : PGLCocycle F (Fin m × Fin n))
    (h : ∀ g x y, segre F (projAction F c g x) (projAction F d g y) =
      projAction F e g (segre F x y)) (g : F.G) :
    PGLRel F (e.val g) ((kronCocycle F c d).val g) := by
  apply scalar_on_segre F hm hn _ _ g
  intro v w
  have he := (h g (projMk F v) (projMk F w)).symm.trans
    (segre_equivariant F c d g (projMk F v) (projMk F w))
  change projMk F (linearNZ F (e.val g) g (kronNZ F v w)) =
    projMk F (linearNZ F ((kronCocycle F c d).val g) g (kronNZ F v w)) at he
  obtain ⟨s, hs, hs'⟩ := proj_exact F he
  exact ⟨s, hs, funext hs'⟩

end

end OMA.Mo126889

open OMA.Mo126889

theorem OMA.solution : type_of% @OMA.S_mo_126889.main := by
  intro F m n hm hn
  refine ⟨kronCocycle F, projAction F, projAction F, projAction F, segre F, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, segre_equivariant F, segre_injective F, segre_image F,
    segre_spans F, segre_action_unique F hm hn, kron_leftIdeal F⟩
  · intro c c' d d' hc hd
    exact kron_cohomologous F hc hd
  · intro c g h x
    exact ⟨projAction_one F c x, projAction_mul F c g h x⟩
  · intro c g h x
    exact ⟨projAction_one F c x, projAction_mul F c g h x⟩
  · intro c g h x
    exact ⟨projAction_one F c x, projAction_mul F c g h x⟩
