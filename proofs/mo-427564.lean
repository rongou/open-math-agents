import OMAStatements.S_mo_427564
import Mathlib

-- Problem: mo-427564
-- Upstream: https://mathoverflow.net/questions/427564
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_427564
open OMA.S_mo_427564
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

lemma generators {A : Type*} (P : (A →₀ ℤ) → Prop)
    (z : P 0) (a : ∀ x y, P x → P y → P (x+y))
    (s : ∀ k : ℤ, ∀ x, P x → P (k • x))
    (u : ∀ x, P (Finsupp.single x 1)) (c) : P c := by
  refine Finsupp.induction_linear c z a ?_
  intro x k
  simpa [Finsupp.smul_single] using s k _ (u x)

lemma bd (σ : SingularCube X (n+1)) :
    cubicalBoundary (Finsupp.single σ 1) =
    ∑ i : Fin (n+1), ((-1 : ℤ) ^ i.val) •
      (Finsupp.single (faceCube i 0 σ) (1 : ℤ) - Finsupp.single (faceCube i 1 σ) 1) := by
  change Finsupp.sum (Finsupp.single σ (1 : ℤ)) (fun τ k => k • ∑ i : Fin (n+1), ((-1 : ℤ) ^ i.val) •
    (Finsupp.single (faceCube i 0 τ) (1 : ℤ) - Finsupp.single (faceCube i 1 τ) 1)) = _
  simp

lemma faces (σ : SingularCube X (n+2)) (i j : Fin (n+1)) (h : i ≤ j)
    (b d : unitInterval) :
    faceCube j d (faceCube i.castSucc b σ) = faceCube i b (faceCube j.succ d σ) := by
  apply Subtype.ext
  funext t
  change σ.val _ = σ.val _
  apply congrArg σ.val
  funext k
  simp only [insertCoord, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

def flipPair (p : Fin (n+2) × Fin (n+1)) : Fin (n+2) × Fin (n+1) :=
  if h : p.1.val ≤ p.2.val then (p.2.succ, ⟨p.1.val, by omega⟩)
  else (p.2.castSucc, ⟨p.1.val-1, by omega⟩)

lemma pairs {G : Type*} [AddCommGroup G] (f : Fin (n+2) → Fin (n+1) → G)
    (h : ∀ i j : Fin (n+1), i ≤ j → f i.castSucc j + f j.succ i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  rw [← Fintype.sum_prod_type' f]
  apply Finset.sum_involution (fun p _ => flipPair p)
  · rintro ⟨i,j⟩ _
    dsimp [flipPair]
    split
    · exact h ⟨i.val, by omega⟩ j (by omega)
    · rw [add_comm]
      convert h j ⟨i.val-1, by omega⟩ (by change j.val ≤ i.val - 1; omega) using 2
      congr 2
      apply Fin.ext
      simp
      omega
  · intro p _ _ e
    have := congrArg (fun q => q.1.val) e
    unfold flipPair at this
    split at this <;> simp at this <;> omega
  · simp
  · rintro ⟨i,j⟩ _
    simp only [flipPair]
    split <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> split <;>
      first | omega | ext <;> simp <;> omega

lemma square (c : CubicalChain X (n+2)) : cubicalBoundary (cubicalBoundary c) = 0 := by
  induction c using generators with
  | z => simp
  | a x y hx hy => simp [hx, hy]
  | s k x hx => simp [map_zsmul, hx]
  | u σ =>
    simp only [bd, map_sum, map_zsmul, map_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply pairs
    intro i j h
    simp only [faces σ i j h, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one]
    simp only [smul_sub, smul_smul, neg_mul]
    simp only [neg_smul, mul_comm]
    abel

def post (f : ContinuousMap X Y) (σ : SingularCube X n) : SingularCube Y n :=
  ⟨f ∘ σ.val, f.continuous.comp σ.property⟩

def prism (H : ContinuousMap (unitInterval × X) Y) (σ : SingularCube X n) :
    SingularCube Y (n+1) :=
  ⟨fun t => H (t 0, σ.val (t ∘ Fin.succ)),
    H.continuous.comp ((continuous_apply 0).prodMk
      (σ.property.comp (continuous_pi fun j => continuous_apply j.succ)))⟩

def lastC (σ : SingularCube X n) : SingularCube X (n+1) :=
  ⟨fun t => σ.val (t ∘ Fin.castSucc),
    σ.property.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩

lemma mp (f : ContinuousMap X Y) (σ : SingularCube X n) :
    cubicalMap f (Finsupp.single σ 1) = Finsupp.single (post f σ) 1 := by
  change Finsupp.mapDomain (post f) _ = _
  rw [Finsupp.mapDomain_single]

lemma pr (H : ContinuousMap (unitInterval × X) Y) (σ : SingularCube X n) :
    cubicalPrism H (Finsupp.single σ 1) = Finsupp.single (prism H σ) 1 := by
  change Finsupp.mapDomain (prism H) _ = _
  rw [Finsupp.mapDomain_single]

lemma ls (σ : SingularCube X n) :
    sLast (Finsupp.single σ 1) = Finsupp.single (lastC σ) 1 := by
  change Finsupp.mapDomain lastC _ = _
  rw [Finsupp.mapDomain_single]

def endpoint (H : ContinuousMap (unitInterval × X) Y) (b : unitInterval) : ContinuousMap X Y :=
  ⟨fun x => H (b,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma front (H : ContinuousMap (unitInterval × X) Y) (b : unitInterval) (σ : SingularCube X n) :
    faceCube 0 b (prism H σ) = post (endpoint H b) σ := by
  apply Subtype.ext
  funext t
  have e : insertCoord 0 b t ∘ Fin.succ = t := by
    funext j
    simp [insertCoord]
  change H (insertCoord 0 b t 0, σ.val (insertCoord 0 b t ∘ Fin.succ)) = H (b, σ.val t)
  rw [e]
  simp [insertCoord]

lemma side (H : ContinuousMap (unitInterval × X) Y) (b : unitInterval)
    (σ : SingularCube X (n+1)) (i : Fin (n+1)) :
    faceCube i.succ b (prism H σ) = prism H (faceCube i b σ) := by
  apply Subtype.ext
  funext t
  have e : insertCoord i.succ b t ∘ Fin.succ = insertCoord i b (t ∘ Fin.succ) := by
    funext j
    simp only [Function.comp_apply, insertCoord, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> first | rfl | omega | apply congrArg t; apply Fin.ext; simp; omega
  change H (insertCoord i.succ b t 0, σ.val (insertCoord i.succ b t ∘ Fin.succ)) =
    H (t 0, σ.val (insertCoord i b (t ∘ Fin.succ)))
  rw [e]
  have h : (0 : Fin (n+2)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
  simp [insertCoord, h]

lemma back (b : unitInterval) (σ : SingularCube X n) :
    faceCube (Fin.last n) b (lastC σ) = σ := by
  apply Subtype.ext
  funext t
  apply congrArg σ.val
  funext j
  simp [insertCoord, Fin.ext_iff, j.isLt, ne_of_lt j.isLt]

lemma other (b : unitInterval) (σ : SingularCube X (n+1)) (i : Fin (n+1)) :
    faceCube i.castSucc b (lastC σ) = lastC (faceCube i b σ) := by
  apply Subtype.ext
  funext t
  apply congrArg σ.val
  funext j
  simp only [Function.comp_apply, insertCoord, Fin.ext_iff, Fin.val_castSucc]
  split_ifs <;> rfl

lemma preserve (c : CubicalChain X (n+1)) (hc : c ∈ DegenerateSubgroup X (n+1)) :
    cubicalBoundary c ∈ DegenerateSubgroup X n := by
  induction hc using AddSubgroup.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx
  | mem x hx =>
    obtain ⟨σ, ⟨k,hk⟩, rfl⟩ := hx
    rw [bd]
    apply AddSubgroup.sum_mem
    intro i _
    apply AddSubgroup.zsmul_mem
    by_cases h : k = i
    · subst k
      have e : faceCube i 0 σ = faceCube i 1 σ := by
        apply Subtype.ext
        funext t
        apply hk
        intro j hj
        simp [insertCoord, hj]
      simp [e]
    have d (b : unitInterval) : Finsupp.single (faceCube i b σ) (1 : ℤ) ∈ DegenerateSubgroup X n := by
      apply AddSubgroup.subset_closure
      refine ⟨_, ?_, rfl⟩
      refine ⟨⟨if k.val < i.val then k.val else k.val-1, by split <;> omega⟩, ?_⟩
      intro t s he
      apply hk
      intro j hj
      simp only [insertCoord]
      split_ifs
      · rfl
      all_goals
        apply he
        simp only [Ne, Fin.ext_iff]
        split <;> omega
    exact AddSubgroup.sub_mem _ (d 0) (d 1)

lemma hom (H : ContinuousMap (unitInterval × X) Y) (c : CubicalChain X (n+1)) :
    cubicalBoundary (cubicalPrism H c) + cubicalPrism H (cubicalBoundary c) =
    cubicalMap (endpoint H 0) c - cubicalMap (endpoint H 1) c := by
  induction c using generators with
  | z => simp
  | a x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel
  | s k x hx => simp only [map_zsmul, ← smul_add, hx, smul_sub]
  | u σ =>
    simp only [pr, bd, map_sum, map_zsmul, map_sub, mp]
    rw [Fin.sum_univ_succ]
    simp only [front, side, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, Finset.sum_neg_distrib]
    abel

lemma inj (A : Set X) : Function.Injective
    (cubicalMap (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap A X) (n := n)) := by
  apply Finsupp.mapDomain_injective (f := post (n := n)
    (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap A X))
  intro σ τ h
  apply Subtype.ext
  funext t
  exact Subtype.ext (congrArg (fun x : SingularCube X n => x.val t) h)

end OMA.Aux_mo_427564
open OMA.S_mo_427564 OMA.Aux_mo_427564

theorem OMA.solution : type_of% @OMA.S_mo_427564.main := by
  refine ⟨fun _ _ _ => square, ?_, ⟨fun _ _ _ => preserve, ?_, ?_⟩,
    ⟨?_, ?_, fun _ _ A _ => inj A⟩, ?_, ?_, ?_⟩
  · intro n
    constructor
    · intro c
      induction c using generators with
      | z => simp
      | a x y hx hy => simp [hx, hy]
      | s k x hx => simp [map_zsmul, hx]
      | u σ =>
        rw [bd]
        apply Finset.sum_eq_zero
        intro i _
        rw [Subsingleton.elim (faceCube i 0 σ) (faceCube i 1 σ), sub_self, smul_zero]
    · let p : SingularCube PUnit n := ⟨fun _ => PUnit.unit, continuous_const⟩
      exact ⟨{ Finsupp.uniqueEquiv p with map_add' := fun _ _ => rfl }⟩
  · intro n
    apply top_unique
    intro c hc
    clear hc
    induction c using generators with
    | z => exact AddSubgroup.zero_mem _
    | a x y hx hy => exact AddSubgroup.add_mem _ hx hy
    | s k x hx => exact AddSubgroup.zsmul_mem _ hx k
    | u σ => exact AddSubgroup.subset_closure ⟨σ, ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩, rfl⟩
  · apply bot_unique
    rw [DegenerateSubgroup, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨i,_⟩, _⟩
    exact Fin.elim0 i
  · intro X Y _ _ f n c
    induction c using generators with
    | z => simp
    | a x y hx hy => simp [hx, hy]
    | s k x hx => simp [map_zsmul, hx]
    | u σ =>
      simp only [mp, bd, map_sum, map_zsmul, map_sub]
      rfl
  · intro X Y _ _ H
    refine ⟨?_, fun _ => hom H⟩
    intro c
    induction c using generators with
    | z => simp
    | a x y hx hy => simp only [map_add, hx, hy]; abel
    | s k x hx => simp only [map_zsmul, hx, smul_sub]
    | u σ =>
      rw [pr, bd, Fin.sum_univ_one, front, front, mp, mp, Fin.val_zero, pow_zero, one_smul]
      rfl
  · intro X _ c
    induction c using generators with
    | z => simp
    | a x y hx hy => simp [hx, hy]
    | s k x hx => simp [map_zsmul, hx]
    | u σ =>
      rw [ls, bd, Fin.sum_univ_one]
      change ((-1 : ℤ) ^ 0) • (Finsupp.single (faceCube (Fin.last 0) 0 (lastC σ)) (1 : ℤ) -
        Finsupp.single (faceCube (Fin.last 0) 1 (lastC σ)) 1) = 0
      rw [back, back, sub_self, smul_zero]
  · intro X _ n c
    induction c using generators with
    | z => simp
    | a x y hx hy => simp [hx, hy]
    | s k x hx => simp [map_zsmul, hx]
    | u σ =>
      simp only [ls, bd, map_sum, map_zsmul, map_sub]
      rw [Fin.sum_univ_castSucc]
      simp [back, other]
  · intro X _ n
    apply Finsupp.mapDomain_injective (f := lastC (X := X) (n := n))
    exact Function.LeftInverse.injective (g := faceCube (Fin.last n) 0) (back 0)
