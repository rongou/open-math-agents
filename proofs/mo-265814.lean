import OMAStatements.S_mo_265814

noncomputable section
namespace OMA.S_mo_265814

section
open Filter
open scoped Topology

/-- Repeated C*-squaring improves a uniform linear bound to a contractive bound. -/
theorem improve_bound {E : Type*} (L R : E → ℝ) (q : E → E)
    (hL : ∀ x, 0 ≤ L x) (hR : ∀ x, 0 ≤ R x)
    (lq : ∀ x, L (q x) = (L x)^2) (rq : ∀ x, R (q x) = (R x)^2)
    (C : ℝ) (hC : ∀ x, L x ≤ C * R x) (x : E) : L x ≤ R x := by
  by_contra! h
  have hl : 0 < L x := (hR x).trans_lt h
  have iter (S : E → ℝ) (hs : ∀ z, S (q z) = (S z)^2) (n : ℕ) :
      S (q^[n] x) = S x ^ (2^n : ℕ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',hs,ih,← pow_mul,pow_succ]
  have hr : R x / L x < 1 := (div_lt_one hl).mpr h
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hR x) hl.le) hr
  have lim' : Tendsto (fun n : ℕ => C * (R x / L x)^(2^n : ℕ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (lim.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))).const_mul C
  have small := lim'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨n,hn⟩ := small.exists
  have hb := hC (q^[n] x)
  rw [iter L lq, iter R rq] at hb
  change C * (R x / L x)^(2^n : ℕ) < 1 at hn
  rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos hl _)] at hn
  linarith
end

section
open TensorProduct
open scoped TensorProduct

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Extend the rule S ⊗ T ↦ ST to all endomorphisms of H ⊗ H using finite dimensionality. -/
def collapse :
    ((H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H)) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.toContinuousLinearMap : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →L[ℂ] H)).toLinearMap.comp <|
    (LinearMap.mul' ℂ (H →ₗ[ℂ] H)).comp <|
    (homTensorHomEquiv ℂ H H H H).symm.toLinearMap.comp
      (LinearMap.toContinuousLinearMap.symm.toLinearMap)

theorem collapse_simple (S T : H →L[ℂ] H) :
    collapse H (mapL S T) = S * T := by
  have he : (homTensorHomEquiv ℂ H H H H) (S.toLinearMap ⊗ₜ[ℂ] T.toLinearMap) =
      (mapL S T).toLinearMap := by simp [homTensorHomMap_apply]
  change LinearMap.toContinuousLinearMap ((LinearMap.mul' ℂ (H →ₗ[ℂ] H))
    ((homTensorHomEquiv ℂ H H H H).symm (mapL S T).toLinearMap)) = _
  rw [← he, LinearEquiv.symm_apply_apply]
  rfl
end

section
open TensorProduct
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

section
variable {A B : Type*} [Mul A] [Mul B] [Star A] [Star B]

def times (x y : List (A × B)) : List (A × B) :=
  x.flatMap (fun p => y.map (fun q => (p.1*q.1,p.2*q.2)))

def stars (x : List (A × B)) : List (A × B) := x.map (fun p => (star p.1,star p.2))

def sumWith {D : Type*} [AddMonoid D] (f : A → B → D) (x : List (A × B)) :=
  (x.map (fun p => f p.1 p.2)).sum

theorem sum_mul {D : Type*} [Ring D] (f : A → B → D)
    (hf : ∀ a b a' b', f (a*a') (b*b') = f a b * f a' b')
    (x y : List (A × B)) :
    sumWith f (times x y) = sumWith f x * sumWith f y := by
  induction x with
  | nil => simp [sumWith,times]
  | cons p xs ih =>
    change sumWith f ((y.map _) ++ times xs y) = (f p.1 p.2 + sumWith f xs) * _
    simp only [sumWith,List.map_append,List.sum_append,List.map_map,Function.comp_def] at *
    simp only [hf,List.sum_map_mul_left,add_mul,ih]

theorem sum_star {D : Type*} [Ring D] [StarRing D] (f : A → B → D)
    (hf : ∀ a b, f (star a) (star b) = star (f a b)) (x : List (A × B)) :
    sumWith f (stars x) = star (sumWith f x) := by
  induction x with
  | nil => simp [sumWith,stars]
  | cons p xs ih =>
    change f (star p.1) (star p.2) + sumWith f (stars xs) = star (f p.1 p.2 + sumWith f xs)
    rw [hf,ih,star_add]

theorem squared_sum_norm {D : Type*} [NormedRing D] [StarRing D] [CStarRing D] (f : A → B → D)
      (hm : ∀ i j i' j', f (i*i') (j*j') = f i j * f i' j')
      (hs : ∀ i j, f (star i) (star j) = star (f i j)) (w : List (A × B)) :
      ‖sumWith f (times (stars w) w)‖ = ‖sumWith f w‖ ^ 2 := by
  rw [sum_mul f hm,sum_star f hs,CStarRing.norm_star_mul_self,pow_two]

theorem joint_le_spatial (a : A → Op H) (b : B → Op H)
    (am : ∀ i j, a (i*j)=a i*a j) (bm : ∀ i j, b (i*j)=b i*b j)
    (as' : ∀ i, a (star i)=star (a i)) (bs : ∀ i, b (star i)=star (b i))
    (hc : ∀ i j, Commute (a i) (b j)) (x : List (A × B)) :
    ‖sumWith (fun i j => a i * b j) x‖ ≤ ‖sumWith (fun i j => mapL (a i) (b j)) x‖ := by
  let J := fun i j => a i*b j
  let S := fun i j => mapL (a i) (b j)
  have jm (i j i' j') : J (i*i') (j*j') = J i j * J i' j' := by
    dsimp [J]; rw [am,bm]
    calc
      _ = a i * (a i' * b j) * b j' := by simp [mul_assoc]
      _ = _ := by rw [(hc i' j).eq]; simp [mul_assoc]
  have js (i j) : J (star i) (star j) = star (J i j) := by
    dsimp [J]; rw [as',bs,star_mul,← as',← bs]; exact (hc _ _).eq
  have sm (i j i' j') : S (i*i') (j*j') = S i j * S i' j' := by
    dsimp [S]; rw [am,bm,mapL_mul]
  have ss (i j) : S (star i) (star j) = star (S i j) := by
    dsimp [S]; rw [as',bs]; exact (adjoint_mapL _ _).symm
  have bounded := (IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap (𝕜:=ℂ) (collapse H)).mp ⟨(collapse H).toLinearMap.isLinear, (collapse H).continuous⟩
  obtain ⟨C,_,bound⟩ := bounded.bound
  apply improve_bound (fun l => ‖sumWith J l‖) (fun l => ‖sumWith S l‖)
    (fun w => times (stars w) w) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (squared_sum_norm J jm js) (squared_sum_norm S sm ss) C _ x
  intro w
  have h : (collapse H) (sumWith S w) = sumWith J w := by
    induction w with
    | nil => exact (collapse H).map_zero
    | cons p t ih =>
      change (collapse H) (S p.1 p.2 + sumWith S t) = J p.1 p.2 + sumWith J t
      rw [map_add,ih,show collapse H (S p.1 p.2) = J p.1 p.2 from collapse_simple H _ _]
  rw [← h]; exact bound _

end
end

section
open scoped InnerProductSpace

variable {F H : Type*} [AddCommGroup F] [Module ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable (J : F →ₗ[ℂ] H)

/-- A linear choice of representatives of vectors in the essential space. -/
def sectionOf : LinearMap.range J →ₗ[ℂ] F :=
  (J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict).choose

theorem section_spec (x : LinearMap.range J) :
    J (sectionOf J x) = x.val := by
  have h := (J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (LinearMap.congr_fun h x)

/-- Project to the essential space, lift, apply the multiplier, then return to H. -/
def descend (T : F →ₗ[ℂ] F) : H →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    (J.comp (T.comp ((sectionOf J).comp J.range.orthogonalProjectionOnto.toLinearMap)))

theorem desc_formula (T : F →ₗ[ℂ] F) (x : H) :
    descend J T x = J (T (sectionOf J (J.range.orthogonalProjectionOnto x))) := rfl

theorem desc_on (T U : F →ₗ[ℂ] F)
    (hp : ∀ x y, inner ℂ (J (T x)) (J y) = inner ℂ (J x) (J (U y))) (x : F) :
    descend J T (J x) = J (T x) := by
  let r : J.range := J.rangeRestrict x
  rw [desc_formula,show J.range.orthogonalProjectionOnto (J x) = r from
    J.range.orthogonalProjectionOnto_mem_subspace_eq_self r]
  have hz : J (sectionOf J r - x) = 0 := by rw [map_sub,section_spec]; exact sub_self _
  have hk := hp (sectionOf J r - x) (T (sectionOf J r - x))
  rw [hz,inner_zero_left,inner_self_eq_zero] at hk
  simpa [map_sub, sub_eq_zero] using hk

theorem desc_adjoint (T U : F →ₗ[ℂ] F)
    (hp : ∀ x y, inner ℂ (J (T x)) (J y) = inner ℂ (J x) (J (U y))) :
    (descend J T).adjoint = descend J U := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_right ℂ; intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  let rx := sectionOf J (J.range.orthogonalProjectionOnto x)
  let ry := sectionOf J (J.range.orthogonalProjectionOnto y)
  have tx : J (T rx) ∈ J.range := LinearMap.mem_range_self _ _
  have uy : J (U ry) ∈ J.range := LinearMap.mem_range_self _ _
  have aux := congrArg (starRingEnd ℂ) (hp rx ry)
  simp only [inner_conj_symm] at aux
  change inner ℂ y (J (T rx)) = inner ℂ (J (U ry)) x
  rw [← J.range.inner_orthogonalProjectionOnto_eq_of_mem_right (⟨_,tx⟩ : J.range) y,
      ← J.range.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨_,uy⟩ : J.range) x]
  have hx := section_spec J (J.range.orthogonalProjectionOnto x)
  have hy := section_spec J (J.range.orthogonalProjectionOnto y)
  change inner ℂ (J.range.orthogonalProjectionOnto y : H) (J (T rx)) =
    inner ℂ (J (U ry)) (J.range.orthogonalProjectionOnto x : H)
  rw [← hx,← hy]
  exact aux
end

section
open scoped InnerProductSpace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable (v : I → H)

abbrev present := Finsupp.linearCombination ℂ v

def move (f : I → I) := Finsupp.lmapDomain ℂ ℂ f

def shiftOp (f : I → I) := descend (present v) (move f)

theorem generator_pair {f g : I → I}
    (hg : ∀ i j, inner ℂ (v (f i)) (v j) = inner ℂ (v i) (v (g j))) (x y : I →₀ ℂ) :
    inner ℂ (present v (move f x)) (present v y) = inner ℂ (present v x) (present v (move g y)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,inner_add_left,h,k]
  | single i c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp only [map_add,inner_add_right,h,k]
    | single j d => simp [present,move,hg]

theorem shift_generator {f g : I → I}
    (hg : ∀ i j, inner ℂ (v (f i)) (v j) = inner ℂ (v i) (v (g j))) (i : I) :
    shiftOp v f (v i) = v (f i) := by
  simpa [shiftOp,present,move] using desc_on (present v) (move f) (move g) (generator_pair v hg) (Finsupp.single i 1)

theorem shift_star {f g : I → I}
    (hg : ∀ i j, inner ℂ (v (f i)) (v j) = inner ℂ (v i) (v (g j))) :
    star (shiftOp v f) = shiftOp v g :=
  desc_adjoint (present v) _ _ (generator_pair v hg)

def supported (T : H →L[ℂ] H) := ∀ x : H, T x = T ((present v).range.starProjection x)

theorem shift_supported (f : I → I) : supported v (shiftOp v f) := by
  intro x
  simp only [shiftOp,desc_formula,Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem supported_ext {T U : H →L[ℂ] H} (hT : supported v T) (hU : supported v U)
    (h : ∀ i, T (v i)=U (v i)) : T=U := by
  apply ContinuousLinearMap.ext; intro x
  rw [hT,hU]
  obtain ⟨z,hz⟩ := (present v).range.starProjection_apply_mem x
  rw [← hz]
  clear hz
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | single i c => simp [present,h]
end

section

variable {H I C : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable [NonUnitalCStarAlgebra C] {v : I → H}

structure Action (C : Type*) [NonUnitalCStarAlgebra C] (v : I → H) where
  index : C → I → I
  pair : ∀ a i j, inner ℂ (v (index a i)) (v j) = inner ℂ (v i) (v (index (star a) j))
  zero : ∀ i, v (index 0 i) = 0
  add : ∀ a b i, v (index (a+b) i) = v (index a i) + v (index b i)
  scale : ∀ (r : ℂ) a i, v (index (r • a) i) = r • v (index a i)
  mul : ∀ a b i, v (index (a*b) i) = v (index a (index b i))

def Action.op (T : Action C v) (a : C) := shiftOp v (T.index a)

theorem Action.on_vec (T : Action C v) (a : C) (i : I) : T.op a (v i) = v (T.index a i) :=
  shift_generator v (T.pair a) i

theorem Action.support (T : Action C v) (a : C) : supported v (T.op a) :=
  shift_supported v _

def Action.rep (T : Action C v) : C →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun := T.op
  map_zero' := supported_ext v (T.support _) (fun _ => rfl) (fun i => (T.on_vec _ i).trans (T.zero i))
  map_add' a b := by
    apply supported_ext v (T.support _)
    · intro x; change T.op a x + T.op b x = _
      rw [T.support a x,T.support b x]; rfl
    · intro i; change _ = T.op a (v i)+T.op b (v i)
      rw [T.on_vec,T.on_vec,T.on_vec,T.add]
  map_smul' r a := by
    apply supported_ext v (T.support _)
    · intro x; change r • T.op a x = _; rw [T.support a x]; rfl
    · intro i; change _ = r • T.op a (v i); rw [T.on_vec,T.on_vec,T.scale]
  map_mul' a b := by
    apply supported_ext v (T.support _)
    · intro x; change T.op a (T.op b x) = _; rw [T.support b x]; rfl
    · intro i; change _ = T.op a (T.op b (v i))
      rw [T.on_vec,T.on_vec,T.on_vec,T.mul]
  map_star' a := (shift_star v (T.pair a)).symm
end

section
open scoped TensorProduct

variable {A B H : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- A complex linear *-representation of the algebraic tensor product, specified on elementary tensors. -/
structure Representation (A B H : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] where
  elem : A →ₗ[ℂ] B →ₗ[ℂ] Op H
  mul : ∀ a b c d, elem (a*c) (b*d) = elem a b * elem c d
  adj : ∀ a b, elem (star a) (star b) = star (elem a b)

variable (P : Representation A B H)

def vec (i : A × B × H) := P.elem i.1 i.2.1 i.2.2

theorem pair_product (a c : A) (b d : B) (x y : H) :
    inner ℂ (P.elem a b x) (P.elem c d y) = inner ℂ x (P.elem (star a*c) (star b*d) y) := by
  rw [P.mul,P.adj,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]

def leftAction : Action A (vec P) where
  index a i := (a*i.1,i.2.1,i.2.2)
  pair a i j := by
    dsimp [vec]; rw [pair_product,pair_product,star_mul,mul_assoc]
  zero i := by simp [vec]
  add a b i := by simp [vec,add_mul]
  scale r a i := by simp [vec,smul_mul_assoc]
  mul a b i := by simp [vec,mul_assoc]

def rightAction : Action B (vec P) where
  index b i := (i.1,b*i.2.1,i.2.2)
  pair b i j := by
    dsimp [vec]; rw [pair_product,pair_product,star_mul,mul_assoc]
  zero i := by simp [vec]
  add a b i := by simp [vec,add_mul]
  scale r a i := by simp [vec,smul_mul_assoc]
  mul a b i := by simp [vec,mul_assoc]

def leftRep := (leftAction P).rep
def rightRep := (rightAction P).rep

theorem left_vec (a : A) (c : A) (d : B) (x : H) :
    leftRep P a (P.elem c d x) = P.elem (a*c) d x :=
  (leftAction P).on_vec a (c,d,x)

theorem right_vec (b : B) (c : A) (d : B) (x : H) :
    rightRep P b (P.elem c d x) = P.elem c (b*d) x :=
  (rightAction P).on_vec b (c,d,x)

theorem left_support (a : A) : supported (vec P) (leftRep P a) := (leftAction P).support a
theorem right_support (b : B) : supported (vec P) (rightRep P b) := (rightAction P).support b

theorem commutes (a : A) (b : B) : Commute (leftRep P a) (rightRep P b) := by
  apply supported_ext (vec P)
  · intro x; change leftRep P a (rightRep P b x) = _; rw [right_support P b x]; rfl
  · intro x; change rightRep P b (leftRep P a x) = _; rw [left_support P a x]; rfl
  · rintro ⟨c,d,x⟩
    change leftRep P a (rightRep P b (P.elem c d x)) = rightRep P b (leftRep P a (P.elem c d x))
    rw [right_vec,left_vec,left_vec,right_vec]

theorem elem_support (a : A) (b : B) : supported (vec P) (P.elem a b) := by
  intro x
  apply ext_inner_right ℂ; intro y
  let J := present (vec P)
  have hm : (P.elem (star a) (star b) y) ∈ J.range := by
    refine ⟨Finsupp.single (star a,star b,y) 1,?_⟩
    simp [J,present,vec]
  have hz := J.range.starProjection_inner_eq_zero x _ hm
  rw [inner_sub_left,sub_eq_zero] at hz
  rw [P.adj,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right] at hz
  exact hz

theorem product_eq (a : A) (b : B) : leftRep P a * rightRep P b = P.elem a b := by
  refine supported_ext (vec P) ?_ (elem_support P a b) ?_
  · intro x; change leftRep P a (rightRep P b x) = _; rw [right_support P b x]; rfl
  · rintro ⟨c,d,x⟩
    change leftRep P a (rightRep P b (P.elem c d x)) = P.elem a b (P.elem c d x)
    rw [right_vec,left_vec,P.mul]; rfl
end

section
open TensorProduct
open scoped TensorProduct

variable {A B H : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem finite_terms (x : A ⊗[ℂ] B) :
    ∃ w : List (A × B), x = sumWith (fun a b => a ⊗ₜ[ℂ] b) w := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨[],rfl⟩
  | tmul a b => exact ⟨[(a,b)],by simp [sumWith]⟩
  | add x y hx hy =>
    obtain ⟨r,rfl⟩ := hx
    obtain ⟨s,rfl⟩ := hy
    exact ⟨r++s,by simp [sumWith]⟩

theorem tensor_sum {D : Type*} [AddCommGroup D] [Module ℂ D] (T : A ⊗[ℂ] B →ₗ[ℂ] D) (w : List (A × B)) :
    T (sumWith (fun a b => a ⊗ₜ[ℂ] b) w) = sumWith (fun a b => T (a ⊗ₜ[ℂ] b)) w := by
  induction w with
  | nil => exact T.map_zero
  | cons p w ih =>
    change T ((p.1 ⊗ₜ[ℂ] p.2) + sumWith (fun a b => a ⊗ₜ[ℂ] b) w) =
      T (p.1 ⊗ₜ[ℂ] p.2) + sumWith (fun a b => T (a ⊗ₜ[ℂ] b)) w
    rw [map_add,ih]

theorem dominates (P : Representation A B H) (x : A ⊗[ℂ] B) :
    ‖TensorProduct.lift P.elem x‖ ≤ ‖spatial (leftRep P) (rightRep P) x‖ := by
  obtain ⟨w,rfl⟩ := finite_terms x
  rw [tensor_sum,tensor_sum]
  change ‖sumWith (fun i j => P.elem i j) w‖ ≤ _
  simp_rw [← product_eq P]
  exact joint_le_spatial (leftRep P) (rightRep P) (map_mul _) (map_mul _)
    (map_star _) (map_star _) (commutes P) w

theorem result (P : Representation A B H) :
    ∃ (a : A →⋆ₙₐ[ℂ] Op H) (b : B →⋆ₙₐ[ℂ] Op H),
      (∀ i j c z, a i (P.elem j c z) = P.elem (i*j) c z) ∧
      (∀ i j c z, b i (P.elem j c z) = P.elem j (i*c) z) ∧
      (∀ i j, Commute (a i) (b j) ∧ a i*b j = P.elem i j) ∧
      (∀ x : A ⊗[ℂ] B, ‖TensorProduct.lift P.elem x‖ ≤ ‖spatial a b x‖) := by
  exact ⟨leftRep P, rightRep P, left_vec P, right_vec P,
    fun i j => ⟨commutes P i j,product_eq P i j⟩, dominates P⟩
end

section
open TensorProduct
open scoped TensorProduct InnerProductSpace

variable {A B H : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem kill_perp (P : Representation A B H) (z : H)
    (hz : ∀ i j (y : H), inner ℂ z (P.elem i j y) = 0) :
    (∀ i, leftRep P i z=0) ∧ (∀ j, rightRep P j z=0) := by
  let J := present (vec P)
  have hp : z ∈ J.rangeᗮ := by
    apply (J.range.mem_orthogonal' _).2
    rintro _ ⟨w,rfl⟩
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp [map_add,inner_add_right,h,k]
    | single i c => simp [J,present,vec,inner_smul_right,hz]
  have hzero : J.range.starProjection z = 0 := J.range.starProjection_apply_eq_zero_iff.mpr hp
  constructor
  · intro i; rw [left_support P i z,hzero,map_zero]
  · intro j; rw [right_support P j z,hzero,map_zero]

theorem full : ∀ (A B H : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (π : A ⊗[ℂ] B →ₗ[ℂ] Op H),
    (∀ a b c d, π ((a*c) ⊗ₜ[ℂ] (b*d)) = π (a ⊗ₜ[ℂ] b) * π (c ⊗ₜ[ℂ] d)) →
    (∀ a b, π (star a ⊗ₜ[ℂ] star b) = star (π (a ⊗ₜ[ℂ] b))) →
    ∃ (α : A →⋆ₙₐ[ℂ] Op H) (β : B →⋆ₙₐ[ℂ] Op H),
      (∀ a c d (z : H), α a (π (c ⊗ₜ[ℂ] d) z) = π ((a*c) ⊗ₜ[ℂ] d) z) ∧
      (∀ b c d (z : H), β b (π (c ⊗ₜ[ℂ] d) z) = π (c ⊗ₜ[ℂ] (b*d)) z) ∧
      (∀ (z : H), (∀ a b y, inner ℂ z (π (a ⊗ₜ[ℂ] b) y) = 0) →
        (∀ a, α a z=0) ∧ (∀ b, β b z=0)) ∧
      (∀ a b, Commute (α a) (β b) ∧ α a * β b = π (a ⊗ₜ[ℂ] b)) ∧
      (∀ x : A ⊗[ℂ] B, ‖π x‖ ≤ ‖spatial α β x‖) := by
  intro A B H _ _ _ _ _ π hm hs
  let P : Representation A B H := ⟨TensorProduct.curry π,hm,hs⟩
  refine ⟨leftRep P,rightRep P,left_vec P,right_vec P,kill_perp P,
    fun a b => ⟨commutes P a b,product_eq P a b⟩,?_⟩
  have h : TensorProduct.lift P.elem = π := by ext a b; rfl
  intro x; rw [← h]; exact dominates P x
end

end OMA.S_mo_265814

theorem OMA.solution : type_of% @OMA.S_mo_265814.main := by
  exact OMA.S_mo_265814.full
