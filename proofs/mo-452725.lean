import OMAStatements.S_mo_452725

/- Crux. Let X be the eventually zero sequences in Fin 2, let H be ℓ²(X, ℂ),
and let π be the representation that conjugates each disjoint pair of sites
by W, the unitary taking |00⟩ to (|00⟩ + |11⟩) / √2. For every v : H with
‖v‖ = 1 and every ξ : ℕ → EuclideanSpace ℂ (Fin 2) with ∀ j : ℕ, ‖ξ j‖ = 1,
there exists m : ℕ such that the Bell projection on sites 2m and 2m+1 has
real expectation at most 1/2 on productVector ξ (2m+2) and strictly greater
than 1/2 on v under π. The conjugated pair projection fixes every basis
vector whose configuration vanishes from site 2m onward. -/

open scoped BigOperators InnerProductSpace lp
open Filter
open OMA.S_mo_452725

namespace Mo452725Bell
noncomputable section
open Classical

-- A finite matrix acts on the first coordinate of a product index set.
abbrev L2 (X : Type*) := lp (fun _ : X => ℂ) 2

def ket {X : Type*} (i : X) : L2 X := lp.single 2 i 1

@[simp] lemma ket_apply {X : Type*} (i j : X) :
    ket i j = if j = i then 1 else 0 := by
  simp [ket, lp.single_apply, Pi.single_apply]

@[simp] lemma inner_ket {X : Type*} (i : X) (f : L2 X) :
    ⟪ket i, f⟫_ℂ = f i := by
  simp [ket, lp.inner_single_left]

lemma ortho_ket {T X : Type*} (g : T ↪ X) :
    Orthonormal ℂ (fun i => ket (g i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [g.injective.eq_iff, eq_comm]

def push {T X : Type*} (g : T ↪ X) : L2 T →L[ℂ] L2 X :=
  (ortho_ket g).orthogonalFamily.linearIsometry.toContinuousLinearMap

@[simp] lemma push_ket {T X : Type*} (g : T ↪ X) (i : T) :
    push g (ket i) = ket (g i) := by
  simp [push, ket]

@[simp] lemma pull_apply {T X : Type*} (g : T ↪ X) (v : L2 X) (i : T) :
    (ContinuousLinearMap.adjoint (push g) v) i = v (g i) := by
  rw [← inner_ket i, ContinuousLinearMap.adjoint_inner_right, push_ket, inner_ket]

def sectionAt {I T X : Type*} (e : I × T ≃ X) (i : I) : T ↪ X where
  toFun t := e (i,t)
  inj' := fun _ _ h => congrArg Prod.snd (e.injective h)

lemma push_apply {I T X : Type*} (e : I × T ≃ X) (i j : I) (v : L2 T) (t : T) :
    push (sectionAt e i) v (e (j,t)) = if i = j then v t else 0 := by
  rw [← inner_ket (e (j,t)), ← ContinuousLinearMap.adjoint_inner_left]
  have h : ContinuousLinearMap.adjoint (push (sectionAt e i)) (ket (e (j,t))) =
      if i = j then ket t else 0 := by
    ext u
    change (ContinuousLinearMap.adjoint (push (sectionAt e i)) (ket (e (j,t)))) u =
      (if i = j then ket t else (0 : L2 T)) u
    rw [pull_apply]
    change ket (e (j,t)) (e (i,u)) = _
    by_cases hij : i = j
    · subst j
      simp [ket_apply, e.injective.eq_iff]
    · simp [ket_apply, e.injective.eq_iff, hij]
  rw [h]
  split_ifs <;> simp

def ampOp {I T X : Type*} [Fintype I] (e : I × T ≃ X) (a : Matrix I I ℂ) :
    L2 X →L[ℂ] L2 X :=
  ∑ i : I, ∑ j : I, a i j •
    (push (sectionAt e i)).comp (ContinuousLinearMap.adjoint (push (sectionAt e j)))

lemma ampOp_apply {I T X : Type*} [Fintype I] (e : I × T ≃ X) (a : Matrix I I ℂ)
    (v : L2 X) (i : I) (t : T) :
    ampOp e a v (e (i,t)) = ∑ j : I, a i j * v (e (j,t)) := by
  simp only [ampOp, ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply,
    ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, push_apply, pull_apply]
  change (∑ i' : I, ∑ j : I, a i' j * (if i' = i then v (e (j,t)) else 0)) = _
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_ |>.trans ?_
  · intro b _ hb
    simp [hb]
  · simp

def amp {I T X : Type*} [Fintype I] [DecidableEq I] (e : I × T ≃ X) :
    Matrix I I ℂ →⋆ₐ[ℂ] (L2 X →L[ℂ] L2 X) where
  toFun := ampOp e
  map_one' := by
    ext v x
    obtain ⟨⟨i,t⟩,rfl⟩ := e.surjective x
    simp [ampOp_apply, Matrix.one_apply]
  map_mul' a b := by
    ext v x
    obtain ⟨⟨i,t⟩,rfl⟩ := e.surjective x
    simp only [ampOp_apply, ContinuousLinearMap.mul_apply, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  map_zero' := by
    simp [ampOp]
  map_add' a b := by
    simp [ampOp, add_smul, Finset.sum_add_distrib]
  commutes' r := by
    ext v x
    obtain ⟨⟨i,t⟩,rfl⟩ := e.surjective x
    simp [ampOp_apply, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.one_apply, Matrix.smul_apply]
  map_star' a := by
    simp only [ampOp, Matrix.star_apply, star_sum, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    exact Finset.sum_comm

lemma amp_apply {I T X : Type*} [Fintype I] [DecidableEq I] (e : I × T ≃ X)
    (a : Matrix I I ℂ) (v : L2 X) (i : I) (t : T) :
    amp e a v (e (i,t)) = ∑ j : I, a i j * v (e (j,t)) :=
  ampOp_apply e a v i t

abbrev Bit := Fin 2
abbrev Pair := Bit × Bit
abbrev Head (k : ℕ) := StageIndex 2 k

-- A real, self-adjoint Hadamard matrix with the Bell vector in its first column after normalization.
def J : Matrix Pair Pair ℂ := Matrix.of fun a b =>
  if (a.1 = a.2) ↔ (b.1 = b.2) then
    if a.1 = 1 ∧ b.1 = 1 then -1 else 1
  else 0

theorem J_star : star J = J := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [J, Matrix.star_apply]

theorem J_sq : J * J = (2 : ℂ) • (1 : Matrix Pair Pair ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [J, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

def P : Matrix Pair Pair ℂ := Matrix.of fun a b =>
  if a.1 = a.2 ∧ b.1 = b.2 then (1 / 2 : ℂ) else 0

def pairVec (x y : EuclideanSpace ℂ Bit) : EuclideanSpace ℂ Pair :=
  WithLp.toLp 2 fun i => x i.1 * y i.2

lemma pairVec_apply (x y : EuclideanSpace ℂ Bit) (i : Pair) :
    pairVec x y i = x i.1 * y i.2 := rfl

lemma P_apply (z : EuclideanSpace ℂ Pair) (i : Pair) :
    (P.toEuclideanLin z) i =
      if i.1 = i.2 then (z (0,0) + z (1,1)) / 2 else 0 := by
  obtain ⟨i,j⟩ := i
  rw [Matrix.toEuclideanLin_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, P] <;> ring

lemma P_exp (z : EuclideanSpace ℂ Pair) :
    ⟪z, P.toEuclideanLin z⟫_ℂ =
      (star (z (0,0) + z (1,1))) * (z (0,0) + z (1,1)) / 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, P_apply]
  ring

lemma P_bound (x y : EuclideanSpace ℂ Bit) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (⟪pairVec x y, P.toEuclideanLin (pairVec x y)⟫_ℂ).re ≤ 1 / 2 := by
  let z : EuclideanSpace ℂ Bit := WithLp.toLp 2 fun i => star (x i)
  have hz : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [z]
  have he : ⟪z, y⟫_ℂ = x 0 * y 0 + x 1 * y 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, z]
    ring
  have hb : ‖x 0 * y 0 + x 1 * y 1‖ ≤ 1 := by
    rw [← he]
    simpa [hz,hx,hy] using norm_inner_le_norm z y
  rw [P_exp]
  simp only [pairVec_apply]
  simp only [Complex.star_def]
  rw [← Complex.normSq_eq_conj_mul_self]
  have hs := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).2 hb
  norm_num [Complex.div_re, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  linarith
open scoped Kronecker

def snocE (k : ℕ) : Head k × Bit ≃ Head (k+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Bit)

@[simp] lemma snocE_apply (k : ℕ) (i : Head k) (b : Bit) :
    snocE k (i,b) = Fin.snoc i b := rfl

@[simp] lemma snocE_symm_apply (k : ℕ) (i : Head (k+1)) :
    (snocE k).symm i = ((fun j => i j.castSucc), i (Fin.last k)) := rfl

def pairE (k : ℕ) : Head k × Pair ≃ Head (k+2) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((snocE k).prodCongr (Equiv.refl _)).trans (snocE (k+1)))

@[simp] lemma pairE_apply (k : ℕ) (i : Head k) (b : Pair) :
    pairE k (i,b) = Fin.snoc (Fin.snoc i b.1) b.2 := rfl

def tensor {I J K : Type*} (e : I × J ≃ K) (a : Matrix I I ℂ) (b : Matrix J J ℂ) :
    Matrix K K ℂ := Matrix.reindex e e (a ⊗ₖ b)

@[simp] lemma tensor_apply {I J K : Type*} (e : I × J ≃ K)
    (a : Matrix I I ℂ) (b : Matrix J J ℂ) (i j : I × J) :
    tensor e a b (e i) (e j) = a i.1 j.1 * b i.2 j.2 := by
  simp [tensor, Matrix.kronecker_apply]

lemma tensor_mul {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (e : I × J ≃ K) (a c : Matrix I I ℂ) (b d : Matrix J J ℂ) :
    tensor e a b * tensor e c d = tensor e (a*c) (b*d) := by
  unfold tensor
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

lemma tensor_star {I J K : Type*} (e : I × J ≃ K) (a : Matrix I I ℂ) (b : Matrix J J ℂ) :
    star (tensor e a b) = tensor e (star a) (star b) := by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp [Matrix.star_apply]

@[simp] lemma tensor_one {I J K : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (e : I × J ≃ K) :
    tensor e (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) = 1 := by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [tensor_apply, Matrix.one_apply, e.injective.eq_iff, Prod.ext_iff]
  split_ifs <;> simp_all

lemma nextStage_tensor (k : ℕ) (a : Stage 2 k) :
    nextStage a = tensor (snocE k) a 1 := by
  apply Matrix.ext
  intro i j
  obtain ⟨⟨i,b⟩,rfl⟩ := (snocE k).surjective i
  obtain ⟨⟨j,c⟩,rfl⟩ := (snocE k).surjective j
  rw [tensor_apply]
  simp only [snocE_apply, nextStage, Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.one_apply]
  split_ifs <;> simp_all

def nextA (k : ℕ) : Stage 2 k →⋆ₐ[ℂ] Stage 2 (k+1) where
  toFun := nextStage
  map_one' := by rw [nextStage_tensor, tensor_one]
  map_mul' _ _ := by simp only [nextStage_tensor, tensor_mul, mul_one]
  map_star' _ := by simp [nextStage_tensor, tensor_star]
  map_zero' := by ext; simp [nextStage]
  map_add' _ _ := by ext; simp [nextStage]; split_ifs <;> simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, nextStage_tensor]
    apply Matrix.ext
    intro i j
    obtain ⟨i,rfl⟩ := (snocE k).surjective i
    obtain ⟨j,rfl⟩ := (snocE k).surjective j
    rw [tensor_apply, Matrix.smul_apply, Matrix.smul_apply, ← tensor_one (snocE k), tensor_apply]
    exact mul_assoc _ _ _

lemma nextStage_twice (k : ℕ) (a : Stage 2 k) :
    nextStage (nextStage a) = tensor (pairE k) a 1 := by
  apply Matrix.ext
  intro i j
  obtain ⟨⟨i,⟨b,c⟩⟩,rfl⟩ := (pairE k).surjective i
  obtain ⟨⟨j,⟨d,e⟩⟩,rfl⟩ := (pairE k).surjective j
  rw [tensor_apply]
  simp only [pairE_apply, nextStage, Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

def c : ℂ := (Real.sqrt 2 : ℝ)

lemma c_mul_c : c * c = 2 := by
  rw [c, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma c_ne : c ≠ 0 := by
  intro h
  simpa [h] using c_mul_c

lemma c_inv_pair : c⁻¹ * c⁻¹ * 2 = 1 := by
  rw [← c_mul_c]
  field_simp [c_ne]

def W : Matrix Pair Pair ℂ := c⁻¹ • J

lemma W_star : star W = W := by
  simp [W, star_smul, J_star, c]

lemma W_sq : W * W = 1 := by
  rw [W, Matrix.smul_mul, Matrix.mul_smul, J_sq, smul_smul, smul_smul, c_inv_pair, one_smul]

def Q : Matrix Pair Pair ℂ := Matrix.single (0,0) (0,0) 1

lemma JQJ : J * Q * J = (2:ℂ) • P := by
  ext ⟨a,b⟩ ⟨d,e⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    norm_num [J, Q, P, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.single_apply]

lemma WPW : W * P * W = Q := by
  have h : W * Q * W = P := by
    rw [W, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, JQJ, smul_smul, smul_smul, c_inv_pair, one_smul]
  calc
    W * P * W = (W * W) * Q * (W * W) := by rw [← h]; noncomm_ring
    _ = Q := by simp [W_sq]

-- Inductively add one Bell basis change on each new pair.
def U : (m : ℕ) → Stage 2 (2*m)
  | 0 => 1
  | m+1 => tensor (pairE (2*m)) (U m) W

lemma U_star (m : ℕ) : star (U m) = U m := by
  induction m with
  | zero => simp [U]
  | succ m ih => simp [U, tensor_star, ih, W_star]

lemma U_sq (m : ℕ) : U m * U m = 1 := by
  induction m with
  | zero => simp [U]
  | succ m ih => simp [U, tensor_mul, ih, W_sq]

def uUnitary (m : ℕ) : unitary (Stage 2 (2*m)) :=
  ⟨U m, by simp [Unitary.mem_iff, U_star, U_sq]⟩

def twist (m : ℕ) : Stage 2 (2*m) ≃⋆ₐ[ℂ] Stage 2 (2*m) :=
  Unitary.conjStarAlgAut ℂ _ (uUnitary m)

lemma twist_apply (m : ℕ) (a : Stage 2 (2*m)) :
    twist m a = U m * a * U m := by
  simpa [twist, uUnitary, U_star] using Unitary.conjStarAlgAut_apply (S := ℂ) (uUnitary m) a

lemma twist_next (m : ℕ) (a : Stage 2 (2*m)) :
    twist (m+1) (nextStage (nextStage a)) = nextStage (nextStage (twist m a)) := by
  simp [twist_apply, nextStage_twice, U, tensor_mul, W_sq]

def bellAt (k : ℕ) : Stage 2 (k+2) := tensor (pairE k) 1 P

lemma twist_bell (m : ℕ) :
    twist (m+1) (bellAt (2*m)) = tensor (pairE (2*m)) 1 Q := by
  simp [twist_apply, bellAt, U, tensor_mul, U_sq, WPW]

universe u

-- The PUnit field places the configuration space in the universe of the target Hilbert space.
structure Cfg : Type u where
  val : ℕ → Bit
  finiteSupport : ∃ k : ℕ, ∀ j, k ≤ j → val j = 0
  marker : PUnit.{u+1}

lemma cfg_ext {x y : Cfg.{u}} (h : x.val = y.val) : x = y := by
  obtain ⟨f,hf,⟨⟩⟩ := x
  obtain ⟨g,hg,⟨⟩⟩ := y
  cases h
  rfl

instance : Inhabited Cfg.{u} := ⟨⟨fun _ => 0, ⟨0, by simp⟩, PUnit.unit⟩⟩

abbrev H := L2 Cfg.{u}
instance : Nontrivial H.{u} :=
  ⟨⟨ket (default : Cfg.{u}), 0, by
    intro h
    have hh := congrArg (fun f : H.{u} => f default) h
    simpa using hh⟩⟩

def Tail (k : ℕ) := { f : Cfg.{u} // ∀ j, j < k → f.1 j = 0 }

def hd (k : ℕ) (x : Cfg.{u}) : Head k := fun j => x.1 j

def tl (k : ℕ) (x : Cfg.{u}) : Tail.{u} k :=
  ⟨⟨fun j => if j < k then 0 else x.1 j, by
    obtain ⟨m,hm⟩ := x.2
    exact ⟨m, fun j hj => by simp [hm j hj]⟩, PUnit.unit⟩, by
    intro j hj
    simp [hj]⟩

lemma tl_eq_iff {k : ℕ} {x y : Cfg.{u}} :
    tl k x = tl k y ↔ ∀ j, k ≤ j → x.1 j = y.1 j := by
  constructor
  · intro h j hj
    have hh := congrArg (fun t : Tail.{u} k => t.1.1 j) h
    simpa [tl, Nat.not_lt.mpr hj] using hh
  · intro h
    apply Subtype.ext
    apply cfg_ext
    funext j
    by_cases hj : j < k
    · simp [tl,hj]
    · simp [tl,hj,h j (Nat.le_of_not_gt hj)]

def pack (k : ℕ) : Head k × Tail.{u} k ≃ Cfg.{u} where
  toFun p := ⟨fun j => if h : j < k then p.1 ⟨j,h⟩ else p.2.1.1 j, by
    obtain ⟨m,hm⟩ := p.2.1.2
    refine ⟨max k m, fun j hj => ?_⟩
    have h₁ : k ≤ j := le_trans (le_max_left _ _) hj
    have h₂ : m ≤ j := le_trans (le_max_right _ _) hj
    simp [Nat.not_lt.mpr h₁, hm j h₂], PUnit.unit⟩
  invFun x := (hd k x, tl k x)
  left_inv := by
    rintro ⟨i,t⟩
    apply Prod.ext
    · funext j
      simp [hd, j.isLt]
    · apply Subtype.ext
      apply cfg_ext
      funext j
      by_cases hj : j < k
      · simpa [tl,hj] using (t.2 j hj).symm
      · simp [tl,hj]
  right_inv x := by
    apply cfg_ext
    funext j
    by_cases hj : j < k <;> simp [hd,tl,hj]

@[simp] lemma pack_symm (k : ℕ) (x : Cfg.{u}) : (pack k).symm x = (hd k x,tl k x) := rfl

@[simp] lemma hd_pack (k : ℕ) (i : Head k) (t : Tail.{u} k) :
    hd k (pack k (i,t)) = i :=
  congrArg Prod.fst ((pack k).symm_apply_apply (i,t))

@[simp] lemma tl_pack (k : ℕ) (i : Head k) (t : Tail.{u} k) :
    tl k (pack k (i,t)) = t :=
  congrArg Prod.snd ((pack k).symm_apply_apply (i,t))

-- The untwisted action replaces the finite prefix and keeps the tail fixed.
def raw (k : ℕ) : Stage 2 k →⋆ₐ[ℂ] (H.{u} →L[ℂ] H.{u}) := amp (pack k)

lemma raw_apply (k : ℕ) (a : Stage 2 k) (v : H.{u}) (x : Cfg.{u}) :
    raw k a v x = ∑ j : Head k, a (hd k x) j * v (pack k (j,tl k x)) := by
  obtain ⟨⟨i,t⟩,rfl⟩ := (pack k).surjective x
  simpa only [raw,hd_pack,tl_pack] using amp_apply (pack k) a v i t

lemma raw_ket (k : ℕ) (a : Stage 2 k) (x y : Cfg.{u}) :
    raw k a (ket y) x =
      if tl k x = tl k y then a (hd k x) (hd k y) else 0 := by
  obtain ⟨⟨i,t⟩,rfl⟩ := (pack k).surjective x
  obtain ⟨⟨j,u⟩,rfl⟩ := (pack k).surjective y
  simp only [raw_apply, hd_pack, tl_pack, ket_apply, (pack k).injective.eq_iff, Prod.mk.injEq]
  by_cases h : t = u
  · simp [h, mul_ite]
  · simp [h]

lemma ext_ket {A B : H.{u} →L[ℂ] H.{u}} (h : ∀ x, A (ket x) = B (ket x)) : A = B := by
  refine lp.ext_continuousLinearMap (by norm_num) fun i => ?_
  apply ContinuousLinearMap.ext
  intro c
  have hc : lp.single 2 i c = c • ket i := by
    simpa only [ket, smul_eq_mul, mul_one] using
      (lp.single_smul (E := fun _ : Cfg.{u} => ℂ) 2 i c (1 : ℂ))
  change A (lp.single 2 i c) = B (lp.single 2 i c)
  rw [hc, map_smul, map_smul, h]

lemma tl_succ_iff (k : ℕ) (x y : Cfg.{u}) :
    tl k x = tl k y ↔ x.1 k = y.1 k ∧ tl (k+1) x = tl (k+1) y := by
  rw [tl_eq_iff, tl_eq_iff]
  constructor
  · intro h
    exact ⟨h k le_rfl, fun j hj => h j (by omega)⟩
  · intro ⟨h₁,h₂⟩ j hj
    obtain he | hn : j = k ∨ k + 1 ≤ j := by omega
    · simpa [he] using h₁
    · exact h₂ j hn

lemma raw_next (k : ℕ) (a : Stage 2 k) :
    raw (k+1) (nextStage a) = raw k a := by
  apply ext_ket
  intro y
  ext x
  simp only [raw_ket, tl_succ_iff k, nextStage, Matrix.of_apply]
  change (if tl (k+1) x = tl (k+1) y then
      if x.1 k = y.1 k then a (hd k x) (hd k y) else 0 else 0) = _
  by_cases h₁ : x.1 k = y.1 k <;> by_cases h₂ : tl (k+1) x = tl (k+1) y <;>
    simp [h₁,h₂]

def evenRep (m : ℕ) : Stage 2 (2*m) →⋆ₐ[ℂ] (H.{u} →L[ℂ] H.{u}) :=
  (raw (2*m)).comp (twist m).toStarAlgHom

lemma evenRep_next (m : ℕ) (a : Stage 2 (2*m)) :
    evenRep (m+1) (nextStage (nextStage a)) = evenRep m a := by
  change raw _ (twist (m+1) (nextStage (nextStage a))) = raw _ (twist m a)
  rw [twist_next]
  exact (raw_next (2*m+1) (nextStage (twist m a))).trans (raw_next (2*m) (twist m a))

-- Define the odd stages by their inclusion into the next even stage.
def repAt (k : ℕ) : Stage 2 k →⋆ₐ[ℂ] (H.{u} →L[ℂ] H.{u}) :=
  if hk : k % 2 = 0 then
    cast (congrArg (fun l => Stage 2 l →⋆ₐ[ℂ] (H.{u} →L[ℂ] H.{u}))
      (show 2*(k/2) = k by omega)) (evenRep (k/2))
  else
    cast (congrArg (fun l => Stage 2 l →⋆ₐ[ℂ] (H.{u} →L[ℂ] H.{u}))
      (show 2*(k/2)+1 = k by omega)) ((evenRep (k/2+1)).comp (nextA (2*(k/2)+1)))

@[simp] lemma repAt_even (m : ℕ) : repAt (2*m) = evenRep m := by
  have hm : (2*m)/2 = m := by omega
  unfold repAt
  rw [dif_pos (show (2*m)%2 = 0 by omega)]
  apply eq_of_heq
  refine HEq.trans (cast_heq _ _) ?_
  rw [hm]

@[simp] lemma repAt_odd (m : ℕ) :
    repAt (2*m+1) = (evenRep (m+1)).comp (nextA (2*m+1)) := by
  have hm : (2*m+1)/2 = m := by omega
  unfold repAt
  rw [dif_neg (show (2*m+1)%2 ≠ 0 by omega)]
  apply eq_of_heq
  refine HEq.trans (cast_heq _ _) ?_
  rw [hm]

def rep : UHFRepresentation 2 H.{u} where
  stage := repAt
  compatible := by
    intro k
    obtain ⟨m,rfl | rfl⟩ : ∃ m : ℕ, k = 2*m ∨ k = 2*m+1 :=
      ⟨k/2, by omega⟩
    · intro a
      rw [repAt_odd, repAt_even]
      exact evenRep_next m a
    · intro a
      change repAt (2*(m+1)) (nextStage a) = repAt (2*m+1) a
      rw [repAt_even, repAt_odd]
      rfl

lemma raw_in_even (m : ℕ) (a : Stage 2 (2*m)) :
    rep.stage (2*m) ((twist m).symm a) = raw (2*m) a := by
  change repAt _ _ = _
  rw [repAt_even]
  change raw (2*m) (twist m ((twist m).symm a)) = _
  rw [StarAlgEquiv.apply_symm_apply]

def bound (x : Cfg.{u}) : ℕ := x.2.choose

lemma bound_spec (x : Cfg.{u}) (j : ℕ) (h : bound x ≤ j) : x.1 j = 0 :=
  x.2.choose_spec j h

def approx (v : H.{u}) (s : Finset Cfg.{u}) : H.{u} := ∑ x ∈ s, v x • ket x

lemma approx_near (v : H.{u}) {ε : ℝ} (hε : 0 < ε) (s : Finset Cfg.{u}) :
    ∃ t : Finset Cfg.{u}, s ⊆ t ∧ ‖v - approx v t‖ < ε := by
  have hs : HasSum (fun i : Cfg.{u} => v i • ket i) v := by
    have h := lp.hasSum_single ENNReal.ofNat_ne_top v
    convert h using 1
    funext i
    simpa only [ket, smul_eq_mul, mul_one] using
      (lp.single_smul (E := fun _ : Cfg.{u} => ℂ) 2 i (v i) (1 : ℂ)).symm
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hs ε hε)
  refine ⟨s ∪ t₀, Finset.subset_union_left, ?_⟩
  have h := ht₀ (s ∪ t₀) Finset.subset_union_right
  simpa [approx, dist_eq_norm, norm_sub_rev] using h

lemma cut_finset (s : Finset Cfg.{u}) :
    ∃ m : ℕ, ∀ x ∈ s, bound x ≤ 2*m := by
  refine ⟨s.sup bound, ?_⟩
  intro x hx
  have := Finset.le_sup (f := bound) hx
  omega

lemma tail_zero {x : Cfg.{u}} {k : ℕ} (hx : bound x ≤ k) :
    tl k x = tl k default := by
  rw [tl_eq_iff]
  intro j hj
  exact bound_spec x j (le_trans hx hj)

lemma cfg_eq_iff (k : ℕ) (x y : Cfg.{u}) :
    x = y ↔ hd k x = hd k y ∧ tl k x = tl k y := by
  rw [← (pack k).symm.injective.eq_iff, pack_symm, pack_symm, Prod.mk.injEq]

lemma single_star {I : Type*} [DecidableEq I] (i j : I) :
    star (Matrix.single i j (1 : ℂ)) = Matrix.single j i 1 := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
  simp

lemma single_proj {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    IsStarProjection (Matrix.single i i (1 : ℂ)) := by
  rw [isStarProjection_iff']
  simp [single_star]

lemma raw_single_norm (k : ℕ) (i j : Head k) :
    ‖raw k (Matrix.single i j 1)‖ ≤ 1 := by
  have h : IsStarProjection (star (Matrix.single i j (1 : ℂ)) * Matrix.single i j 1) := by
    simpa [single_star] using single_proj j
  have hh := (h.map (raw k)).norm_le _
  rw [map_mul, map_star] at hh
  have he := CStarRing.norm_star_mul_self (x := raw k (Matrix.single i j (1 : ℂ)))
  have hb : ‖raw k (Matrix.single i j (1 : ℂ))‖ * ‖raw k (Matrix.single i j (1 : ℂ))‖ ≤ 1 :=
    he ▸ hh
  nlinarith [norm_nonneg (raw k (Matrix.single i j 1))]

lemma raw_single_ket (k : ℕ) (x y z : Cfg.{u}) (hx : bound x ≤ k) (hy : bound y ≤ k)
    (hz : bound z ≤ k) :
    raw k (Matrix.single (hd k x) (hd k y) 1) (ket z) = if z = y then ket x else 0 := by
  have hxy : tl k x = tl k y := (tail_zero hx).trans (tail_zero hy).symm
  have hyz : tl k y = tl k z := (tail_zero hy).trans (tail_zero hz).symm
  have hhead : hd k y = hd k z ↔ z = y := by
    rw [eq_comm (a := z), cfg_eq_iff k y z]
    simp [hyz]
  ext w
  change raw k (Matrix.single (hd k x) (hd k y) 1) (ket z) w =
    (if z = y then ket x else (0 : H.{u})) w
  rw [raw_ket, Matrix.single_apply]
  by_cases h : z = y
  · subst z
    simp only [if_true, ket_apply, ← hxy, and_true]
    rw [cfg_eq_iff k w x]
    by_cases ht : tl k w = tl k x <;> by_cases hh : hd k w = hd k x <;>
      simp [ht,hh] <;> exact Ne.symm hh
  · have hh : hd k y ≠ hd k z := fun e => h (hhead.mp e)
    simp [h, hh]

lemma raw_single_approx (k : ℕ) (v : H.{u}) (s : Finset Cfg.{u}) (x y : Cfg.{u})
    (hx : bound x ≤ k) (hy : y ∈ s) (hs : ∀ z ∈ s, bound z ≤ k) :
    raw k (Matrix.single (hd k x) (hd k y) 1) (approx v s) = v y • ket x := by
  simp only [approx, map_sum, map_smul]
  rw [Finset.sum_eq_single_of_mem y hy]
  · simp [raw_single_ket k x y y hx (hs y hy) (hs y hy)]
  · intro z hz hzy
    simp [raw_single_ket k x y z hx (hs y hy) (hs z hz), hzy]

lemma rep_le (π : UHFRepresentation 2 H.{u}) {i j : ℕ} (h : i ≤ j) (a : Stage 2 i) :
    ∃ b : Stage 2 j, π.stage j b = π.stage i a := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨a,rfl⟩
  | succ j hj ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨nextStage b, (π.compatible j b).trans hb⟩

def orbit (π : UHFRepresentation 2 H.{u}) (v : H.{u}) : Submodule ℂ H.{u} where
  carrier := {w | ∃ (k : ℕ) (a : Stage 2 k), π.stage k a v = w}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨i,a,rfl⟩ ⟨j,b,rfl⟩
    obtain ⟨a', ha'⟩ := rep_le π (le_max_left i j) a
    obtain ⟨b', hb'⟩ := rep_le π (le_max_right i j) b
    exact ⟨max i j, a' + b', by simp [ha',hb']⟩
  smul_mem' := by
    rintro c _ ⟨k,a,rfl⟩
    exact ⟨k, c • a, by simp⟩

-- Matrix units can send one coefficient of a finite approximation to any chosen basis vector.
lemma ket_mem_orbit_closure (v : H.{u}) (hv : v ≠ 0) (x : Cfg.{u}) :
    ket x ∈ (orbit rep v).topologicalClosure := by
  obtain ⟨y,hy⟩ : ∃ y : Cfg.{u}, v y ≠ 0 := by
    by_contra! h
    apply hv
    ext y
    exact h y
  have hc : v y • ket x ∈ (orbit rep v).topologicalClosure := by
    change v y • ket x ∈ closure (orbit rep v : Set H.{u})
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hys, hs⟩ := approx_near v hε {y}
    have hys' : y ∈ s := hys (Finset.mem_singleton_self y)
    obtain ⟨m,hm⟩ := cut_finset (insert x s)
    let a : Stage 2 (2*m) := Matrix.single (hd (2*m) x) (hd (2*m) y) 1
    have ha : raw (2*m) a (approx v s) = v y • ket x :=
      raw_single_approx _ v s x y (hm x (Finset.mem_insert_self _ _)) hys'
        (fun z hz => hm z (Finset.mem_insert_of_mem hz))
    refine ⟨raw (2*m) a v, ⟨2*m, (twist m).symm a, ?_⟩, ?_⟩
    · rw [raw_in_even]
    · rw [← ha, dist_comm, dist_eq_norm, ← map_sub]
      have h₁ := (raw (2*m) a).le_opNorm (v - approx v s)
      have h₂ := raw_single_norm (2*m) (hd (2*m) x) (hd (2*m) y)
      exact h₁.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) h₂).trans_lt hs)
  simpa [smul_smul, inv_mul_cancel₀ hy] using
    (orbit rep v).topologicalClosure.smul_mem (v y)⁻¹ hc

lemma rep_irreducible (v : H.{u}) (hv : v ≠ 0) :
    Dense {w : H.{u} | ∃ (k : ℕ) (a : Stage 2 k), rep.stage k a v = w} := by
  let b : HilbertBasis Cfg.{u} ℂ H.{u} := default
  have hb : (b : Cfg.{u} → H.{u}) = ket := by
    funext x
    rfl
  have hspan : Submodule.span ℂ (Set.range b) ≤ (orbit rep v).topologicalClosure := by
    rw [hb, Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact ket_mem_orbit_closure v hv x
  have htop := Submodule.topologicalClosure_mono hspan
  rw [b.dense_span, (orbit rep v).isClosed_topologicalClosure.submodule_topologicalClosure_eq] at htop
  change Dense (orbit rep v : Set H.{u})
  intro x
  exact htop (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ H.{u}))

-- Factor the product expectation into its finite prefix and its final pair.
lemma product_snoc (ξ : ℕ → EuclideanSpace ℂ Bit) (k : ℕ) (i : Head k) (b : Bit) :
    productVector ξ (k+1) (snocE k (i,b)) = productVector ξ k i * ξ k b := by
  simp only [productVector, WithLp.ofLp_toLp, snocE_apply, Fin.prod_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

lemma norm_product (ξ : ℕ → EuclideanSpace ℂ Bit) (hξ : ∀ j, ‖ξ j‖ = 1) (k : ℕ) :
    ‖productVector ξ k‖ = 1 := by
  induction k with
  | zero =>
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    have h (i : Head 0) : productVector ξ 0 i = 1 := by simp [productVector]
    simp [h]
  | succ k ih =>
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      ← (snocE k).sum_comp (fun i => ‖productVector ξ (k+1) i‖ ^ 2)]
    simp only [Fintype.sum_prod_type, product_snoc, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [← EuclideanSpace.norm_sq_eq, hξ, one_pow]
    simp only [mul_one, ← EuclideanSpace.norm_sq_eq, ih, one_pow]

lemma product_pair (ξ : ℕ → EuclideanSpace ℂ Bit) (k : ℕ) (i : Head k) (b : Pair) :
    productVector ξ (k+2) (pairE k (i,b)) =
      productVector ξ k i * pairVec (ξ k) (ξ (k+1)) b := by
  change productVector ξ (k+2) (snocE (k+1) (snocE k (i,b.1),b.2)) = _
  rw [product_snoc, product_snoc, pairVec_apply, mul_assoc]

lemma bell_action (ξ : ℕ → EuclideanSpace ℂ Bit) (k : ℕ) (i : Head k) (b : Pair) :
    ((bellAt k).toEuclideanLin (productVector ξ (k+2))) (pairE k (i,b)) =
      productVector ξ k i * (P.toEuclideanLin (pairVec (ξ k) (ξ (k+1)))) b := by
  simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]
  rw [← (pairE k).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [bellAt, tensor_apply, product_pair, Matrix.one_apply]
  simp_rw [ite_mul, one_mul, zero_mul]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma bell_exp (ξ : ℕ → EuclideanSpace ℂ Bit) (hξ : ∀ j, ‖ξ j‖ = 1) (k : ℕ) :
    ⟪productVector ξ (k+2), (bellAt k).toEuclideanLin (productVector ξ (k+2))⟫_ℂ =
      ⟪pairVec (ξ k) (ξ (k+1)), P.toEuclideanLin (pairVec (ξ k) (ξ (k+1)))⟫_ℂ := by
  let u := productVector ξ k
  let z := pairVec (ξ k) (ξ (k+1))
  have hn : ⟪u,u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_product ξ hξ]
    norm_num
  conv_lhs =>
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← (pairE k).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Pi.star_apply, bell_action, product_pair, star_mul]
  change (∑ i : Head k, ∑ b : Pair, (u i * (P.toEuclideanLin z) b) * (star (z b) * star (u i))) = _
  have h (i : Head k) (b : Pair) :
      (u i * (P.toEuclideanLin z) b) * (star (z b) * star (u i)) =
        (u i * star (u i)) * ((P.toEuclideanLin z) b * star (z b)) := by ring
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul]
  change ⟪u,u⟫_ℂ * ⟪z,P.toEuclideanLin z⟫_ℂ = _
  rw [hn, one_mul]

lemma bell_bound (ξ : ℕ → EuclideanSpace ℂ Bit) (hξ : ∀ j, ‖ξ j‖ = 1) (k : ℕ) :
    (⟪productVector ξ (k+2), (bellAt k).toEuclideanLin (productVector ξ (k+2))⟫_ℂ).re
      ≤ 1 / 2 := by
  rw [bell_exp ξ hξ]
  exact P_bound _ _ (hξ _) (hξ _)
-- The twisted Bell projection is the coordinate projection onto a zero pair.
def keep (m : ℕ) : H.{u} →L[ℂ] H.{u} :=
  raw (2*m+2) (tensor (pairE (2*m)) 1 Q)

lemma keep_norm (m : ℕ) : ‖keep m‖ ≤ 1 := by
  suffices h : IsStarProjection (tensor (pairE (2*m)) 1 Q) from
    (h.map (raw (2*m+2))).norm_le _
  rw [isStarProjection_iff']
  simp [tensor_mul, tensor_star, Q, single_star]

lemma keep_rep (m : ℕ) :
    rep.stage (2*m+2) (bellAt (2*m)) = keep m := by
  change repAt (2*(m+1)) (bellAt (2*m)) = _
  rw [repAt_even]
  change raw _ (twist (m+1) (bellAt (2*m))) = _
  rw [twist_bell]
  rfl

lemma keep_ket (m : ℕ) (x : Cfg.{u}) (hx : bound x ≤ 2*m) :
    keep m (ket x) = ket x := by
  have hp : ((pairE (2*m)).symm (hd (2*m+2) x)).2 = (0,0) := by
    change (x.1 (2*m), x.1 (2*m+1)) = _
    rw [bound_spec x _ hx, bound_spec x _ (by omega)]
  ext y
  change raw _ _ (ket x) y = ket x y
  rw [raw_ket, ket_apply]
  by_cases htail : tl (2*m+2) y = tl (2*m+2) x
  · rw [if_pos htail]
    rw [cfg_eq_iff (2*m+2) y x, and_iff_left htail]
    let e := pairE (2*m)
    set a := e.symm (hd (2*m+2) y) with ha
    set b := e.symm (hd (2*m+2) x) with hb
    have h₁ : e a = hd (2*m+2) y := e.apply_symm_apply _
    have h₂ : e b = hd (2*m+2) x := e.apply_symm_apply _
    have hp' : b.2 = (0,0) := hp
    rw [← h₁, ← h₂]
    change tensor e 1 Q (e a) (e b) = _
    simp only [tensor_apply, Q, Matrix.single_apply, Matrix.one_apply, e.injective.eq_iff,
      Prod.ext_iff, hp', and_true]
    by_cases h₁' : a.1 = b.1 <;> by_cases h₂' : a.2 = (0,0) <;> simp [h₁',h₂', eq_comm]
  · have hne : y ≠ x := fun h => htail (congrArg (tl (2*m+2)) h)
    simp [htail,hne]

lemma keep_close (v : H.{u}) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ‖v - keep m v‖ < ε := by
  obtain ⟨s, _, hs⟩ := approx_near v (by positivity : 0 < ε/2) ∅
  obtain ⟨m,hm⟩ := cut_finset s
  have hfix : keep m (approx v s) = approx v s := by
    simp only [approx, map_sum, map_smul]
    exact Finset.sum_congr rfl fun x hx => by rw [keep_ket m x (hm x hx)]
  refine ⟨m, ?_⟩
  have hbound := (keep m).le_opNorm (v - approx v s)
  have hle : ‖keep m (v - approx v s)‖ ≤ ‖v - approx v s‖ :=
    hbound.trans (mul_le_of_le_one_left (norm_nonneg _) (keep_norm m))
  calc
    ‖v - keep m v‖ = ‖(v - approx v s) - keep m (v - approx v s)‖ := by
      rw [map_sub,hfix]
      congr 1
      abel
    _ ≤ ‖v - approx v s‖ + ‖keep m (v - approx v s)‖ := norm_sub_le _ _
    _ < ε := by linarith

lemma bell_obstruction (v : H.{u}) (hv : ‖v‖ = 1)
    (ξ : ℕ → EuclideanSpace ℂ Bit) (hξ : ∀ j, ‖ξ j‖ = 1) :
    ∃ m : ℕ, (⟪productVector ξ (2*m+2),
      (bellAt (2*m)).toEuclideanLin (productVector ξ (2*m+2))⟫_ℂ).re ≤ 1/2 ∧
      1/2 < (⟪v, rep.stage (2*m+2) (bellAt (2*m)) v⟫_ℂ).re := by
  obtain ⟨m,hm⟩ := keep_close v (by norm_num : 0 < (1/2 : ℝ))
  refine ⟨m, bell_bound ξ hξ (2*m), ?_⟩
  rw [keep_rep]
  have hb : (⟪v,v⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    norm_num
  have h := (Complex.re_le_norm ⟪v, v - keep m v⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [inner_sub_right, Complex.sub_re, hb, hv, one_mul] at h
  linarith

end
end Mo452725Bell

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452725.main) := by
  intro h
  obtain ⟨ξ,v,hξ,hv,he⟩ := h 2 (by decide) Mo452725Bell.H Mo452725Bell.rep Mo452725Bell.rep_irreducible
  obtain ⟨m,hprod,hrep⟩ := Mo452725Bell.bell_obstruction v hv ξ hξ
  exact (ne_of_lt (hprod.trans_lt hrep)) (congrArg Complex.re (he (2*m+2) (Mo452725Bell.bellAt (2*m))).symm)
