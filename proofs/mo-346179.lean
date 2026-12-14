import OMAStatements.S_mo_346179
import Mathlib

-- Problem: mo-346179
-- Upstream: https://mathoverflow.net/questions/346179
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_346179
open OMA.S_mo_346179 MvPolynomial
open scoped TensorProduct

variable (R : Type*) [CommRing R] {I : Type*} (A : I → Type*)
  [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

noncomputable def inc (i : I) : A i →ₐ[R] algCoproduct R A := by
  let J := Ideal.span (algCoproductRelSet R A)
  let q := Ideal.Quotient.mk J
  let f := fun a : A i => q (X ⟨i, a⟩)
  have hc (r : R) : f (algebraMap R (A i) r) = algebraMap R (algCoproduct R A) r := by
    change q _ = q (C r)
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inr ⟨i,r,rfl⟩)))
  refine { toFun := f
           map_one' := by simpa using hc 1
           map_zero' := by simpa using hc 0
           commutes' := hc
           map_add' := ?_
           map_mul' := ?_ }
  swap
  · intro a b
    unfold f
    rw [← sub_eq_iff_eq_add', ← sub_eq_zero, ← map_sub, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i,a,b,rfl⟩))
  · intro a b
    unfold f
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Or.inl ⟨i,a,b,rfl⟩)))

theorem universal (B : Type*) [CommRing B] [Algebra R B] (f : ∀ i, A i →ₐ[R] B) :
    ∃! g : algCoproduct R A →ₐ[R] B, ∀ i, g.comp (inc R A i) = f i := by
  let J := Ideal.span (algCoproductRelSet R A)
  let e := aeval (R := R) (fun x : Σ i, A i => f x.1 x.2)
  have h : J ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro p (⟨i,a,b,rfl⟩ | ⟨i,a,b,rfl⟩ | ⟨i,r,rfl⟩) <;>
      simp [RingHom.mem_ker, e]
  refine ⟨Ideal.Quotient.liftₐ J e (fun x hx => h hx), ?_, ?_⟩
  · intro i
    apply AlgHom.ext
    intro a
    change e (X ⟨i,a⟩) = _
    simp [e]
  · intro g hg
    have he : g.comp (Ideal.Quotient.mkₐ R J) = e := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i,a⟩
      change (g.comp (inc R A i)) a = _
      rw [hg]
      simp [e]
    apply AlgHom.ext
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun he p

theorem transfer {S B : Type*} [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
    (g : S →ₐ[R] B) {M : Type*} [AddCommGroup M] [Module R M] {d : ℕ}
    (h : splitsModule R S M d) : splitsModule R B M d := by
  let : Algebra S B := g.toRingHom.toAlgebra
  let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  obtain ⟨e⟩ := h
  let b := ((Pi.basisFun S (Fin d)).map e.symm).baseChange B
  exact ⟨(b.map (TensorProduct.AlgebraTensorModule.cancelBaseChange R S B B M)).equivFun⟩

section
universe u v
variable (k : Type u) [Field k] (D : I → Type v)
  [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)] [∀ i, Nontrivial (D i)]

theorem finiteTarget (s : Finset I) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : Algebra k B), Nontrivial B ∧
      ∀ i ∈ s, Nonempty (D i →ₐ[k] B) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ULift.{v} k, inferInstance, inferInstance, inferInstance, by simp⟩
  | insert j s _ ih =>
    obtain ⟨B,_,_,_,h⟩ := ih
    refine ⟨B ⊗[k] D j, inferInstance, inferInstance, inferInstance, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨Algebra.TensorProduct.includeRight⟩
    · exact ⟨Algebra.TensorProduct.includeLeft.comp (h i hi).some⟩

omit [∀ i, Nontrivial (D i)] in
theorem finiteSupport (p : MvPolynomial (Σ i, D i) k)
    (hp : p ∈ Ideal.span (algCoproductRelSet k D)) :
    ∃ s : Finset I, ∀ (B : Type (max u v)) [CommRing B] [Algebra k B]
      (f : ∀ i, D i → B), (∀ i ∈ s, ∃ g : D i →ₐ[k] B, f i = ⇑g) →
        aeval (fun x : Σ i, D i => f x.1 x.2) p = 0 := by
  classical
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with (⟨i,a,b,rfl⟩ | ⟨i,a,b,rfl⟩ | ⟨i,r,rfl⟩) <;>
      refine ⟨{i}, ?_⟩ <;> intro B _ _ f hf <;>
      obtain ⟨g,hg⟩ := hf i (by simp) <;> simp [hg]
  | zero => exact ⟨∅, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t, ?_⟩
    intro B _ _ f hf
    rw [map_add, hs B f (fun i hi => hf i (Finset.mem_union_left _ hi)),
      ht B f (fun i hi => hf i (Finset.mem_union_right _ hi)), zero_add]
  | smul a x _ hx =>
    obtain ⟨s,hs⟩ := hx
    refine ⟨s, ?_⟩
    intro B _ _ f hf
    rw [smul_eq_mul, map_mul, hs B f hf, mul_zero]

theorem nonzero : Nontrivial (algCoproduct k D) := by
  classical
  apply nontrivial_of_ne 1 0
  intro h
  have hp : (1 : MvPolynomial (Σ i, D i) k) ∈ Ideal.span (algCoproductRelSet k D) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one]; exact h)
  obtain ⟨s,hs⟩ := finiteSupport k D 1 hp
  obtain ⟨B,_,_,_,hb⟩ := finiteTarget k D s
  let f : ∀ i, D i → B := fun i => if hi : i ∈ s then ⇑(hb i hi).some else 0
  have hz := hs B f (fun i hi => ⟨(hb i hi).some, dif_pos hi⟩)
  exact one_ne_zero ((map_one _).symm.trans hz)

end
end OMA.Aux_mo_346179

theorem OMA.solution : type_of% @OMA.S_mo_346179.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ I A _ _
    exact ⟨OMA.Aux_mo_346179.inc R A, fun _ _ => rfl, OMA.Aux_mo_346179.universal R A⟩
  · intro R _ I A _ _ X _ _ d h i
    exact OMA.Aux_mo_346179.transfer R (OMA.Aux_mo_346179.inc R A i) (h i)
  · intro k _ I A _ _ _
    let := OMA.Aux_mo_346179.nonzero k A
    exact ⟨this, (algebraMap k _).injective⟩
  · intro I _ A _ _
    rintro ⟨e,he⟩
    obtain ⟨i,hi⟩ := e.property.exists_notMem
    have hz : e.val i = 0 := by simpa using hi
    let x : ∀ j, A j := Pi.single i 1
    have hx : Set.Finite {j | x j ≠ 0} := by
      apply (Set.finite_singleton i).subset
      intro j hj
      by_contra hji
      exact hj (Pi.single_eq_of_ne hji _)
    have h := he ⟨x,hx⟩ i
    simp [hz,x] at h
  · intro R _ A B _ _ _ _ X _ _ d h
    exact ⟨OMA.Aux_mo_346179.transfer R (AlgHom.fst R A B) h,
      OMA.Aux_mo_346179.transfer R (AlgHom.snd R A B) h⟩
